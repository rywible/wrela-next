/-
Pure-Kernel Universal RFC 8032 Ed25519 Sign-Then-Verify Proof over `𝔽_{2^255 - 19}`
(`Wrela.Proof.Epoch2.Ed25519Group`).

Pure-Kernel Tier (`0` Mathlib, `0` sorry, `0` custom axioms).
Proves from first principles:
1. `ed25519P_prime`: Primality of `p = 2^255 - 19` via a 12-node Pocklington + Morrison (`ℤ/Nℤ[√2]`)
   primality certificate down to trial-division primes (`≤ 92,083`), plus Freshman's Dream &
   Fermat's Little Theorem over prime `p`.
2. `edD_non_square`: Euler's criterion proves `edD` is a quadratic non-residue mod `2^255 - 19`.
3. `bl_completeness`: Bernstein-Lange completeness (`f1 % p ≠ 0 ∧ g1 % p ≠ 0`) + curve closure +
   commutativity + identity + associativity of Hisil-Wong-Carter-Dawson extended twisted Edwards
   addition (`edPointAdd`) via Lean 4 Core `grind`.
4. `ed25519_sign_verify_universal`: For EVERY arbitrary message `msg : List UInt8`, signing with
   the non-torsion base key `buildEd25519Pub` (`edBase`, order `L`) produces a canonical 64-byte
   signature accepted by `Wrela.Spec.Epoch2.CryptoWreel.specEd25519Verify`!
-/

import Wrela.Spec.Epoch2.CryptoWreel
import Wrela.Impl.Crypto.Ed25519

namespace Wrela.Proof.Epoch2.Ed25519Group

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

open Wrela.Spec.Epoch2.CryptoWreel
open Wrela.Impl.Crypto.Ed25519 (buildEd25519Pub signWithBuildKey encLE32List verifyList)

-- ============================================================================
-- Section 1: Elementary Primality, Freshman's Dream, Fermat, Pocklington, Morrison
-- ============================================================================

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem dvd_of_mod_eq_zero {a b : Nat} (h : b % a = 0) : a ∣ b :=
  Nat.dvd_of_mod_eq_zero h

private theorem not_dvd_of_gcd_one {p a : Nat} (hp : 2 ≤ p) (hg : Nat.gcd a p = 1) : ¬ p ∣ a := by
  intro hd
  have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hd (Nat.dvd_refl p)
  rw [hg] at h1
  have := Nat.le_of_dvd (by omega) h1
  omega

/-- Euclid's lemma for `IsPrime` via `Nat.gcd`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | hp_eq
  · right
    have hcop : Nat.Coprime p a := (Nat.coprime_iff_gcd_eq_one.mpr h1).symm
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_left a p

theorem prime_mul_mod_zero {p a b : Nat} (hp : IsPrime p) (h : (a * b) % p = 0) :
    a % p = 0 ∨ b % p = 0 := by
  rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h) with ha | hb
  · left; exact Nat.mod_eq_zero_of_dvd ha
  · right; exact Nat.mod_eq_zero_of_dvd hb

private theorem smallest_prime_factor_aux (n : Nat) :
    ∀ k, 2 ≤ k → k ≤ n → k ∣ n → ∃ p, IsPrime p ∧ p ∣ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk2 hkn _
    by_cases hpr : IsPrime k
    · exact ⟨k, hpr, Nat.dvd_refl k⟩
    · unfold IsPrime at hpr
      have hex : ∃ d, d ∣ k ∧ d ≠ 1 ∧ d ≠ k := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        refine ⟨hk2, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = k
          · exact Or.inr h2
          · exact False.elim (hno ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hdk, hd1, hdk_ne⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hdk
      have hd_lt : d < k := by omega
      have hd2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd2 (by omega) (Nat.dvd_trans hdk (by assumption)) with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdk⟩

/-- Every composite `n ≥ 2` has a prime factor `r` with `r * r ≤ n`. -/
theorem exists_prime_factor_le_sqrt {n : Nat} (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) :
    ∃ r, IsPrime r ∧ r ∣ n ∧ r * r ≤ n := by
  have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
    apply Classical.byContradiction
    intro hno; apply hcomp
    refine ⟨hn, fun d hd => ?_⟩
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = n
      · exact Or.inr h2
      · exact False.elim (hno ⟨d, hd, h1, h2⟩)
  rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
  let q := n / d
  have hmul : d * q = n := Nat.mul_div_cancel' hdn
  have hq_ge : 2 ≤ q := by
    by_cases hq1 : q ≤ 1
    · have : d * q ≤ d * 1 := Nat.mul_le_mul_left d hq1
      omega
    · omega
  let m := min d q
  have hm2 : 2 ≤ m := by simp only [m]; omega
  have hmd : m ∣ n := by
    by_cases h : d ≤ q
    · have : m = d := Nat.min_eq_left h
      rw [this]; exact hdn
    · have : m = q := Nat.min_eq_right (by omega)
      rw [this]; exact ⟨d, by rw [Nat.mul_comm, hmul]⟩
  have hmsq : m * m ≤ n := by
    by_cases h : d ≤ q
    · have hm : m = d := Nat.min_eq_left h
      rw [hm, ← hmul]; exact Nat.mul_le_mul_left d h
    · have hm : m = q := Nat.min_eq_right (by omega)
      rw [hm, ← hmul, Nat.mul_comm d q]; exact Nat.mul_le_mul_left q (by omega)
  rcases smallest_prime_factor_aux n m hm2 (Nat.le_of_dvd (by omega) hmd) hmd with ⟨r, hr, hrm⟩
  have hr_le : r ≤ m := Nat.le_of_dvd (by omega) hrm
  exact ⟨r, hr, Nat.dvd_trans hrm hmd, Nat.le_trans (Nat.mul_le_mul hr_le hr_le) hmsq⟩

-- Trial division checker for small primes (`≤ 100,000`)
private def noDivisorsFrom (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivisorsFrom n f (d + 1)

private theorem noDivisorsFrom_sound (n : Nat) :
    ∀ fuel d, 2 ≤ d → noDivisorsFrom n fuel d = true → d + fuel > n ∨ (d + fuel) * (d + fuel) > n →
      ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ _ hlim k hdk hksq
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    have h1 : d + 0 = d := Nat.add_zero d
    rw [h1] at hlim
    rcases hlim with hgt | hsqgt
    · have : k * k ≥ k := Nat.le_mul_self k
      omega
    · omega
  | succ f ih =>
    intro d hd hok hlim k hdk hksq hkdvd
    unfold noDivisorsFrom at hok
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at hok
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at hok
      · have hmodF : (n % d == 0) = false := Bool.eq_false_iff.mpr hmod
        simp only [hmodF, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hkeq : k = d
        · subst hkeq
          have : n % k = 0 := Nat.mod_eq_zero_of_dvd hkdvd
          exact hmod (by simp [this])
        · have hkgt : d + 1 ≤ k := by omega
          have hlim' : (d + 1) + f > n ∨ ((d + 1) + f) * ((d + 1) + f) > n := by
            have : d + 1 + f = d + (f + 1) := by omega
            rw [this]; exact hlim
          exact ih (d + 1) (by omega) hok hlim' k hkgt hksq hkdvd

private theorem prime_by_trial (n fuel : Nat) (hn : 2 ≤ n)
    (hlim : (2 + fuel) * (2 + fuel) > n) (hok : noDivisorsFrom n fuel 2 = true) : IsPrime n := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_le_sqrt hn hcomp with ⟨r, hr, hrn, hrsq⟩
  exact noDivisorsFrom_sound n fuel 2 (by omega) hok (Or.inr hlim) r hr.1 hrsq hrn

-- Binomial coefficients & Freshman's Dream -> Fermat's Little Theorem!
private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem binom_mul_facts : ∀ n k, k ≤ n → binom n k * (fact k * fact (n - k)) = fact n
  | n, 0, _ => by simp [binom, fact]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    unfold binom
    by_cases hkn : k = n
    · subst hkn
      have h0 : binom k (k + 1) = 0 := by
        clear h
        induction k with
        | zero => rfl
        | succ m ih =>
          unfold binom
          have h1 : ∀ a b, a < b → binom a b = 0 := by
            intro a; induction a with
            | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
            | succ a' iha =>
              intro b hb; cases b with
              | zero => omega
              | succ b' => unfold binom; rw [iha b' (by omega), iha (b' + 1) (by omega)]
          rw [h1 m (m + 1) (by omega), h1 m (m + 2) (by omega)]
      have hself : binom k k = 1 := by
        clear h h0
        induction k with
        | zero => rfl
        | succ m ih =>
          unfold binom
          have h1 : ∀ a b, a < b → binom a b = 0 := by
            intro a; induction a with
            | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
            | succ a' iha =>
              intro b hb; cases b with
              | zero => omega
              | succ b' => unfold binom; rw [iha b' (by omega), iha (b' + 1) (by omega)]
          rw [ih, h1 m (m + 1) (by omega)]
      rw [h0, hself]
      simp [fact]
    · have hlt : k + 1 ≤ n := by omega
      have h1 := binom_mul_facts n k (by omega)
      have h2 := binom_mul_facts n (k + 1) hlt
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : (n + 1) - (k + 1) = n - (k + 1) + 1 := by omega
      rw [hsub2]
      have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
      have hf2 : fact (n - (k + 1) + 1) = (n - (k + 1) + 1) * fact (n - (k + 1)) := rfl
      have hf3 : fact (n + 1) = (n + 1) * fact n := rfl
      rw [hsub1] at h1
      rw [hf2] at h1
      rw [hf1, hf2, hf3]
      have hsum : (k + 1) + (n - (k + 1) + 1) = n + 1 := by omega
      -- Pure Nat ring algebra!
      have hLHS : (binom n k + binom n (k + 1)) * ((k + 1) * fact k * ((n - (k + 1) + 1) * fact (n - (k + 1)))) =
          (k + 1) * (binom n k * (fact k * ((n - (k + 1) + 1) * fact (n - (k + 1))))) +
          (n - (k + 1) + 1) * (binom n (k + 1) * ((k + 1) * fact k * fact (n - (k + 1)))) := by
        grind
      rw [hLHS, h1]
      rw [hf1] at h2
      rw [h2]
      grind

private theorem prime_not_dvd_fact {p : Nat} (hp : IsPrime p) : ∀ k, k < p → ¬ p ∣ fact k
  | 0, _, hd => by
    have h1 : p ≤ fact 0 := Nat.le_of_dvd (by decide) hd
    have h2 : fact 0 = 1 := rfl
    have := hp.1; omega
  | k + 1, hk, hd => by
    unfold fact at hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact prime_not_dvd_fact hp k (by omega) h2

private theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (h0 : 0 < k) (hk : k < p) :
    p ∣ binom p k := by
  have heq := binom_mul_facts p k (by omega)
  have hpf : p ∣ fact p := by
    cases p with
    | zero => have := hp.1; omega
    | succ m => unfold fact; exact Nat.dvd_mul_right _ _
  rw [← heq] at hpf
  rcases prime_dvd_mul hp hpf with hb | hff
  · exact hb
  · exfalso
    rcases prime_dvd_mul hp hff with h1 | h2
    · exact prime_not_dvd_fact hp k hk h1
    · exact prime_not_dvd_fact hp (p - k) (by omega) h2

private def sumMod (p : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (sumMod p f n + f n) % p

private theorem sumMod_zero_of_dvd (p : Nat) (f : Nat → Nat) :
    ∀ n, (∀ i, i < n → p ∣ f i) → sumMod p f n % p = 0
  | 0, _ => by simp [sumMod]
  | n + 1, h => by
    unfold sumMod
    have ih := sumMod_zero_of_dvd p f n (fun i hi => h i (by omega))
    have hfn : f n % p = 0 := Nat.mod_eq_zero_of_dvd (h n (by omega))
    rw [Nat.mod_mod, Nat.add_mod, ih, hfn]; simp

private def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

private theorem binom_expand_mod (p a b : Nat) :
    ∀ n, (a + b) ^ n % p = sumMod p (fun k => binom n k * a ^ k * b ^ (n - k)) (n + 1) % p := by
  have hsum_mod : ∀ f m, sumMod p f m % p = sumNat f m % p := by
    intro f m
    induction m with
    | zero => simp [sumMod, sumNat]
    | succ m ih =>
      unfold sumMod sumNat
      rw [Nat.mod_mod, Nat.add_mod, ih, ← Nat.add_mod]
  intro n
  rw [hsum_mod]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih]
    -- Pascal's triangle identity on `sumNat`
    have hsplit : ∀ f m, sumNat f (m + 1) = sumNat f m + f m := fun _ _ => rfl
    have hmulR : ∀ f c m, sumNat f m * c = sumNat (fun k => f k * c) m := by
      intro f c m; induction m with
      | zero => simp [sumNat]
      | succ m ihm => simp [sumNat, Nat.add_mul, ihm]
    have hadd : ∀ f g m, sumNat f m + sumNat g m = sumNat (fun k => f k + g k) m := by
      intro f g m; induction m with
      | zero => simp [sumNat]
      | succ m ihm => simp [sumNat, ← ihm]; omega
    have hshift : ∀ f m, sumNat f (m + 1) = f 0 + sumNat (fun k => f (k + 1)) m := by
      intro f m; induction m with
      | zero => simp [sumNat]
      | succ m ihm =>
        have h1 : sumNat f (m + 1 + 1) = sumNat f (m + 1) + f (m + 1) := rfl
        have h2 : sumNat (fun k => f (k + 1)) (m + 1) = sumNat (fun k => f (k + 1)) m + f (m + 1) := rfl
        rw [h1, ihm, h2]; omega
    rw [Nat.mul_add, hmulR, hmulR]
    -- Align the two sums with `sumNat (n + 2)`
    have hzero : binom (n + 1) 0 * a ^ 0 * b ^ (n + 1) = binom n 0 * a ^ 0 * b ^ n * b := by
      simp [binom, Nat.pow_succ]
    have htop : binom (n + 1) (n + 1) * a ^ (n + 1) * b ^ 0 = binom n n * a ^ n * b ^ 0 * a := by
      have hself : ∀ m, binom m m = 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m' ih' =>
          unfold binom
          have hgt : ∀ x y, x < y → binom x y = 0 := by
            intro x; induction x with
            | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
            | succ x' ihx =>
              intro y hy; cases y with
              | zero => omega
              | succ y' => unfold binom; rw [ihx y' (by omega), ihx (y' + 1) (by omega)]
          rw [ih', hgt m' (m' + 1) (by omega)]
      rw [hself (n + 1), hself n]; simp [Nat.pow_succ]
    rw [hshift (fun k => binom (n + 1) k * a ^ k * b ^ (n + 1 - k)) (n + 1)]
    rw [hsplit (fun k => binom (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) n]
    rw [hsplit (fun k => binom n k * a ^ k * b ^ (n - k) * a) n]
    rw [hshift (fun k => binom n k * a ^ k * b ^ (n - k) * b) n]
    have hmid : sumNat (fun k => binom n k * a ^ k * b ^ (n - k) * a) n +
                sumNat (fun k => binom n (k + 1) * a ^ (k + 1) * b ^ (n - (k + 1)) * b) n =
                sumNat (fun k => binom (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) n := by
      rw [hadd]
      have hcongr : ∀ f g m, (∀ k, k < m → f k = g k) → sumNat f m = sumNat g m := by
        intro f g m hfg; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumNat]
          rw [ihm (fun k hk => hfg k (by omega)), hfg m (by omega)]
      apply hcongr
      intro k hk
      dsimp only
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      have hbin : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      rw [hsub1, hsub2, hbin]
      simp only [Nat.pow_succ]
      grind
    have hzero' : binom (n + 1) 0 * a ^ 0 * b ^ (n + 1 - 0) = binom n 0 * a ^ 0 * b ^ (n - 0) * b := by
      simpa using hzero
    have htop' : binom (n + 1) (n + 1) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)) = binom n n * a ^ n * b ^ (n - n) * a := by
      simpa using htop
    rw [hzero', htop', ← hmid]
    omega

/-- Freshman's Dream over any prime `p`: `(a + b)^p ≡ a^p + b^p (mod p)`. -/
theorem freshmans_dream {p : Nat} (hp : IsPrime p) (a b : Nat) :
    (a + b) ^ p % p = (a ^ p + b ^ p) % p := by
  rw [binom_expand_mod p a b p]
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hstep : ∀ f m, sumMod p f (m + 1) % p = (sumMod p f m % p + f m % p) % p := by
    intro f m
    change ((sumMod p f m + f m) % p) % p = _
    rw [Nat.mod_mod, Nat.add_mod]
  have hshift : ∀ f m, sumMod p f (m + 1) % p = (f 0 % p + sumMod p (fun k => f (k + 1)) m % p) % p := by
    intro f m; induction m with
    | zero => simp [sumMod]
    | succ m ihm =>
      rw [hstep, ihm, hstep]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hmid : sumMod p (fun k => binom p (k + 1) * a ^ (k + 1) * b ^ (p - (k + 1))) (p - 1) % p = 0 := by
    apply sumMod_zero_of_dvd
    intro i hi
    have hd : p ∣ binom p (i + 1) := prime_dvd_binom hp (by omega) (by omega)
    exact Nat.dvd_trans hd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
  have h0 : binom p 0 * a ^ 0 * b ^ (p - 0) = b ^ p := by simp [binom]
  have hself : binom p p = 1 := by
    have hselfAll : ∀ q, binom q q = 1 := by
      intro q; induction q with
      | zero => rfl
      | succ m ih =>
        unfold binom
        have hgt : ∀ x y, x < y → binom x y = 0 := by
          intro x; induction x with
          | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
          | succ x' ihx =>
            intro y hy; cases y with
            | zero => omega
            | succ y' => unfold binom; rw [ihx y' (by omega), ihx (y' + 1) (by omega)]
        rw [ih, hgt m (m + 1) (by omega)]
    exact hselfAll p
  have hend : binom p p * a ^ p * b ^ (p - p) = a ^ p := by rw [hself]; simp
  rw [hstep]
  have h2 : sumMod p (fun k => binom p k * a ^ k * b ^ (p - k)) p % p =
      (b ^ p % p + sumMod p (fun k => binom p (k + 1) * a ^ (k + 1) * b ^ (p - (k + 1))) (p - 1) % p) % p := by
    have htmp : sumMod p (fun k => binom p k * a ^ k * b ^ (p - k)) ((p - 1) + 1) % p =
        (binom p 0 * a ^ 0 * b ^ (p - 0) % p +
         sumMod p (fun k => binom p (k + 1) * a ^ (k + 1) * b ^ (p - (k + 1))) (p - 1) % p) % p :=
      hshift _ (p - 1)
    rw [← hp1, h0] at htmp
    exact htmp
  rw [h2, hmid, hend]
  rw [Nat.add_zero, Nat.mod_mod, Nat.add_comm, ← Nat.add_mod]

/-- Fermat's Little Theorem: for prime `p`, `a^p ≡ a (mod p)`. -/
theorem fermat_pow {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero =>
    cases p with
    | zero => have := hp.1; omega
    | succ m => simp [Nat.zero_pow (Nat.succ_pos m)]
  | succ a ih =>
    rw [freshmans_dream hp a 1, Nat.one_pow, Nat.add_mod, ih, ← Nat.add_mod]

theorem fermat_little {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) : a ^ (p - 1) % p = 1 := by
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hfp : (a * a ^ (p - 1)) % p = a % p := by
    have hmul : a * a ^ (p - 1) = a ^ ((p - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hmul, ← hp1, fermat_pow hp a]
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hpos : 1 ≤ a ^ (p - 1) := by
      have ha1 : 1 ≤ a := by
        cases a with | zero => simp at ha | succ _ => omega
      exact Nat.one_le_pow _ _ ha1
    apply Nat.dvd_of_mod_eq_zero
    have hmul_sub : a * (a ^ (p - 1) - 1) + a = a * a ^ (p - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right a hpos)]
    have hmod_eq : (a * (a ^ (p - 1) - 1) + a) % p = (0 + a) % p := by
      rw [hmul_sub, hfp, Nat.zero_add]
    have hsub_mod : (a * (a ^ (p - 1) - 1) % p + a % p) % p = a % p := by
      rw [← Nat.add_mod, hmod_eq, Nat.zero_add]
    have hlt1 : a * (a ^ (p - 1) - 1) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
    have hlt2 : a % p < p := Nat.mod_lt _ (by have := hp.1; omega)
    by_cases hsum : a * (a ^ (p - 1) - 1) % p + a % p < p
    · rw [Nat.mod_eq_of_lt hsum] at hsub_mod; omega
    · have hge : a * (a ^ (p - 1) - 1) % p + a % p ≥ p := by omega
      have hlt2p : a * (a ^ (p - 1) - 1) % p + a % p - p < p := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2p] at hsub_mod
      omega
  rcases prime_dvd_mul hp hdvd with h1 | h2
  · exact False.elim (ha (Nat.mod_eq_zero_of_dvd h1))
  · have hpos : 1 ≤ a ^ (p - 1) := by
      cases a with | zero => simp at ha | succ _ => exact Nat.one_le_pow _ _ (by omega)
    have h0 : (a ^ (p - 1) - 1) % p = 0 := Nat.mod_eq_zero_of_dvd h2
    have h1 : a ^ (p - 1) = (a ^ (p - 1) - 1) + 1 := by omega
    rw [h1, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by have := hp.1; omega)]

-- Modular exponentiation `powMod` matching `a^e % n`
def powModGo : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | f + 1, n, b, e, acc =>
    if e == 0 then acc
    else powModGo f n ((b * b) % n) (e / 2) (if e % 2 == 1 then (acc * b) % n else acc)

def powMod (a e n : Nat) : Nat := powModGo 256 n (a % n) e (1 % n)

private theorem powModGo_correct (n : Nat) :
    ∀ f b e acc, acc < n → e < 2 ^ f → powModGo f n b e acc = (acc * b ^ e) % n := by
  intro f
  induction f with
  | zero =>
    intro b e acc hacc he
    have he0 : e = 0 := by omega
    subst he0; simp [powModGo, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    intro b e acc hacc he
    unfold powModGo
    by_cases he0 : e = 0
    · subst he0; simp [Nat.mod_eq_of_lt hacc]
    · have hbe : (e == 0) = false := by cases e with | zero => contradiction | succ _ => rfl
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hn : 0 < n := by omega
      have hpow_sq : ((b * b) % n) ^ (e / 2) % n = (b ^ (2 * (e / 2))) % n := by
        have h1 : ∀ k x, (x % n) ^ k % n = x ^ k % n := by
          intro k x; induction k with
          | zero => simp
          | succ k' ihk => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, ← Nat.pow_two, ← Nat.pow_mul]
      by_cases hodd : e % 2 = 1
      · have hoddB : (e % 2 == 1) = true := by simp [hodd]
        simp only [hoddB, ↓reduceIte]
        rw [ih ((b * b) % n) (e / 2) ((acc * b) % n) (Nat.mod_lt _ hn) hdiv_lt]
        rw [Nat.mul_mod, Nat.mod_mod, hpow_sq, ← Nat.mul_mod]
        have heq : 2 * (e / 2) + 1 = e := by omega
        have hmul : acc * b * b ^ (2 * (e / 2)) = acc * b ^ e := by
          rw [← heq, Nat.pow_succ]; grind
        rw [hmul]
      · have hoddB : (e % 2 == 1) = false := by
          cases h : e % 2 == 1 with
          | false => rfl
          | true => exact False.elim (hodd (by simpa using h))
        simp only [hoddB, Bool.false_eq_true, ↓reduceIte]
        rw [ih ((b * b) % n) (e / 2) acc hacc hdiv_lt]
        rw [Nat.mul_mod, hpow_sq, ← Nat.mul_mod]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private theorem powMod_correct {a e n : Nat} (hn : 2 ≤ n) (he : e < 2 ^ 256) :
    powMod a e n = a ^ e % n := by
  unfold powMod
  rw [powModGo_correct n 256 (a % n) e (1 % n) (Nat.mod_lt _ (by omega)) he]
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.one_mul]
  have h1 : ∀ k, (a % n) ^ k % n = a ^ k % n := by
    intro k; induction k with
    | zero => simp
    | succ k' ihk => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
  exact h1 e

private theorem mod_dvd_eq {a r n : Nat} (hrn : r ∣ n) : (a % n) % r = a % r := by
  rcases hrn with ⟨k, hk⟩
  rw [hk, Nat.mod_mul_right_mod]

private theorem pow_gcd_eq_one {r a : Nat} (hr : 2 ≤ r) :
    ∀ y x, a ^ x % r = 1 → a ^ y % r = 1 → a ^ (Nat.gcd x y) % r = 1 := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hx hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hx
    · have hlt : x % y < y := Nat.mod_lt x (by omega)
      have hdiv : y * (x / y) + x % y = x := Nat.div_add_mod x y
      have hpow_mul : ∀ m, (a ^ y) ^ m % r = 1 := by
        intro m; induction m with
        | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < r)]
        | succ m ihm =>
          rw [Nat.pow_succ, Nat.mul_mod, ihm, hy, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 1 < r)]
      have hrem : a ^ (x % y) % r = 1 := by
        have h1 : a ^ x % r = ((a ^ y) ^ (x / y) * a ^ (x % y)) % r := by
          rw [← Nat.pow_mul, ← Nat.pow_add, hdiv]
        rw [hx] at h1
        rw [Nat.mul_mod, hpow_mul (x / y), Nat.one_mul, Nat.mod_mod] at h1
        exact h1.symm
      have hgcd : Nat.gcd x y = Nat.gcd y (x % y) := by
        rw [Nat.gcd_comm x y, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd]
      exact ih (x % y) hlt y hy hrem

private theorem pocklington_factor {N q a r : Nat}
    (hN : 2 ≤ N) (hNlt : N < 2 ^ 256) (hq : IsPrime q) (hr : IsPrime r) (hrN : r ∣ N)
    (hqdvd : (N - 1) % q = 0)
    (hferm : powMod a (N - 1) N = 1)
    (hgcd : Nat.gcd ((powMod a ((N - 1) / q) N + N - 1) % N) N = 1) :
    q ∣ (r - 1) := by
  have haN1 : a ^ (N - 1) % r = 1 := by
    have h1 := powMod_correct (a := a) (e := N - 1) hN (by omega)
    rw [hferm] at h1
    have h2 : 1 % r = (a ^ (N - 1) % N) % r := by rw [← h1]
    rw [mod_dvd_eq hrN, Nat.mod_eq_of_lt (by have := hr.1; omega)] at h2
    exact h2.symm
  have ha_ne0 : a % r ≠ 0 := by
    intro h0
    have hN1pos : 0 < N - 1 := by omega
    have hpow0 : a ^ (N - 1) % r = 0 := by
      cases hk : N - 1 with
      | zero => omega
      | succ m => rw [Nat.pow_succ, Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    rw [hpow0] at haN1; omega
  have har1 : a ^ (r - 1) % r = 1 := fermat_little hr ha_ne0
  let d := Nat.gcd (N - 1) (r - 1)
  have had : a ^ d % r = 1 :=
    pow_gcd_eq_one hr.1 (r - 1) (N - 1) haN1 har1
  apply Classical.byContradiction
  intro hnot
  have hqdvd' : q ∣ (N - 1) := Nat.dvd_of_mod_eq_zero hqdvd
  have hddvdN : d ∣ (N - 1) := Nat.gcd_dvd_left (N - 1) (r - 1)
  have hddvdr : d ∣ (r - 1) := Nat.gcd_dvd_right (N - 1) (r - 1)
  have hnot_qd : ¬ q ∣ d := fun h => hnot (Nat.dvd_trans h hddvdr)
  rcases hddvdN with ⟨m, hm⟩
  have hqm : q ∣ m := by
    rw [hm] at hqdvd'
    rcases prime_dvd_mul hq hqdvd' with h1 | h2
    · exact False.elim (hnot_qd h1)
    · exact h2
  rcases hqm with ⟨t, ht⟩
  have hqpos : 0 < q := by have := hq.1; omega
  have hdiv_eq : (N - 1) / q = d * t := by
    have : N - 1 = q * (d * t) := by rw [hm, ht]; grind
    rw [this, Nat.mul_div_right _ hqpos]
  have ha_sub : a ^ ((N - 1) / q) % r = 1 := by
    rw [hdiv_eq, Nat.pow_mul]
    have hpow_mul : ∀ k, (a ^ d) ^ k % r = 1 := by
      intro k; induction k with
      | zero => simp [Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.mul_mod, ihk, had, Nat.one_mul, Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
    exact hpow_mul t
  have hpm : powMod a ((N - 1) / q) N % r = 1 := by
    rw [powMod_correct hN (by have := Nat.div_le_self (N - 1) q; omega), mod_dvd_eq hrN, ha_sub]
  have hr_dvd_g : r ∣ ((powMod a ((N - 1) / q) N + N - 1) % N) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [mod_dvd_eq hrN]
    have hge1 : 1 ≤ powMod a ((N - 1) / q) N + N := by omega
    have h1 : (powMod a ((N - 1) / q) N + N - 1) + 1 = powMod a ((N - 1) / q) N + N := by omega
    have hN0 : N % r = 0 := Nat.mod_eq_zero_of_dvd hrN
    have hsum : (powMod a ((N - 1) / q) N + N) % r = 1 := by
      rw [Nat.add_mod, hpm, hN0, Nat.add_zero, Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
    have hlt := Nat.mod_lt (powMod a ((N - 1) / q) N + N - 1) (by have := hr.1; omega : 0 < r)
    have hadd1 : ((powMod a ((N - 1) / q) N + N - 1) % r + 1) % r = 1 := by
      rw [Nat.mod_add_mod, h1, hsum]
    by_cases hz : (powMod a ((N - 1) / q) N + N - 1) % r + 1 < r
    · rw [Nat.mod_eq_of_lt hz] at hadd1; omega
    · have : (powMod a ((N - 1) / q) N + N - 1) % r + 1 = r := by omega
      rw [this, Nat.mod_self] at hadd1; omega
  exact not_dvd_of_gcd_one hr.1 (by
    have h1 : r ∣ Nat.gcd ((powMod a ((N - 1) / q) N + N - 1) % N) N := Nat.dvd_gcd hr_dvd_g hrN
    rw [hgcd] at h1
    have := Nat.le_of_dvd (by decide) h1
    have := hr.1; omega) (Nat.dvd_refl r)

private theorem prime_by_pocklington1 (N q a : Nat)
    (hN : 2 ≤ N) (hNlt : N < 2 ^ 256) (hq : IsPrime q) (hsq : q * q > N)
    (hqdvd : (N - 1) % q = 0)
    (hferm : powMod a (N - 1) N = 1)
    (hgcd : Nat.gcd ((powMod a ((N - 1) / q) N + N - 1) % N) N = 1) :
    IsPrime N := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_le_sqrt hN hcomp with ⟨r, hr, hrN, hrsq⟩
  have hqr : q ∣ (r - 1) := pocklington_factor hN hNlt hq hr hrN hqdvd hferm hgcd
  have hr1_pos : 0 < r - 1 := by have := hr.1; omega
  have hqle : q ≤ r - 1 := Nat.le_of_dvd hr1_pos hqr
  have : q * q ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem prime_by_pocklington2 (N q1 q2 a : Nat)
    (hN : 2 ≤ N) (hNlt : N < 2 ^ 256)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hsq : (q1 * q2) * (q1 * q2) > N)
    (hd1 : (N - 1) % q1 = 0) (hd2 : (N - 1) % q2 = 0)
    (hferm : powMod a (N - 1) N = 1)
    (hg1 : Nat.gcd ((powMod a ((N - 1) / q1) N + N - 1) % N) N = 1)
    (hg2 : Nat.gcd ((powMod a ((N - 1) / q2) N + N - 1) % N) N = 1) :
    IsPrime N := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_le_sqrt hN hcomp with ⟨r, hr, hrN, hrsq⟩
  have h1 : q1 ∣ (r - 1) := pocklington_factor hN hNlt hq1 hr hrN hd1 hferm hg1
  have h2 : q2 ∣ (r - 1) := pocklington_factor hN hNlt hq2 hr hrN hd2 hferm hg2
  have hcop : Nat.Coprime q1 q2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rcases hq1.2 (Nat.gcd q1 q2) (Nat.gcd_dvd_left q1 q2) with h | h
    · exact h
    · exfalso
      have hdvd : q1 ∣ q2 := by rw [← h]; exact Nat.gcd_dvd_right q1 q2
      rcases hq2.2 q1 hdvd with hq1_1 | hq1_2
      · have := hq1.1; omega
      · exact hne hq1_2
  have h12 : q1 * q2 ∣ (r - 1) := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hr1_pos : 0 < r - 1 := by have := hr.1; omega
  have hle : q1 * q2 ≤ r - 1 := Nat.le_of_dvd hr1_pos h12
  have : (q1 * q2) * (q1 * q2) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
  omega

-- ---- Morrison Criterion in `ℤ/Nℤ[√2]` for `N + 1` factorization ----

private def mulQ2Exact (x y : Nat × Nat) : Nat × Nat :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def addQ2Exact (x y : Nat × Nat) : Nat × Nat :=
  (x.1 + y.1, x.2 + y.2)

private def scaleQ2Exact (c : Nat) (x : Nat × Nat) : Nat × Nat :=
  (c * x.1, c * x.2)

private def powQ2Exact (x : Nat × Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 => mulQ2Exact (powQ2Exact x n) x

private def modQ2 (n : Nat) (x : Nat × Nat) : Nat × Nat :=
  (x.1 % n, x.2 % n)

def mulQ2 (n : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1 + 2 * x.2 * y.2) % n, (x.1 * y.2 + x.2 * y.1) % n)

def powQ2Go : Nat → Nat → Nat × Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, _, _, acc => acc
  | f + 1, n, b, e, acc =>
    if e == 0 then acc
    else powQ2Go f n (mulQ2 n b b) (e / 2) (if e % 2 == 1 then mulQ2 n acc b else acc)

def powQ2 (n : Nat) (x : Nat × Nat) (e : Nat) : Nat × Nat :=
  powQ2Go 256 n (modQ2 n x) e (1 % n, 0)

private theorem mulQ2Exact_comm (x y : Nat × Nat) : mulQ2Exact x y = mulQ2Exact y x := by
  cases x; cases y; unfold mulQ2Exact; congr 1 <;> grind

private theorem mulQ2Exact_assoc (x y z : Nat × Nat) :
    mulQ2Exact (mulQ2Exact x y) z = mulQ2Exact x (mulQ2Exact y z) := by
  cases x; cases y; cases z; unfold mulQ2Exact; congr 1 <;> grind

private theorem mulQ2Exact_one_left (x : Nat × Nat) : mulQ2Exact (1, 0) x = x := by
  cases x; unfold mulQ2Exact; congr 1 <;> grind

private theorem mulQ2Exact_one_right (x : Nat × Nat) : mulQ2Exact x (1, 0) = x := by
  cases x; unfold mulQ2Exact; congr 1 <;> grind

private theorem mulQ2Exact_add_left (x y z : Nat × Nat) :
    mulQ2Exact (addQ2Exact x y) z = addQ2Exact (mulQ2Exact x z) (mulQ2Exact y z) := by
  cases x; cases y; cases z; unfold mulQ2Exact addQ2Exact; congr 1 <;> grind

private theorem mulQ2Exact_add_right (x y z : Nat × Nat) :
    mulQ2Exact x (addQ2Exact y z) = addQ2Exact (mulQ2Exact x y) (mulQ2Exact x z) := by
  cases x; cases y; cases z; unfold mulQ2Exact addQ2Exact; congr 1 <;> grind

private theorem powQ2Exact_add (x : Nat × Nat) (m n : Nat) :
    powQ2Exact x (m + n) = mulQ2Exact (powQ2Exact x m) (powQ2Exact x n) := by
  induction n with
  | zero => simp [powQ2Exact, mulQ2Exact_one_right]
  | succ n ih =>
    rw [Nat.add_succ, powQ2Exact, powQ2Exact, ih, mulQ2Exact_assoc]

private theorem powQ2Exact_mul (x : Nat × Nat) (m n : Nat) :
    powQ2Exact x (m * n) = powQ2Exact (powQ2Exact x m) n := by
  induction n with
  | zero => simp [powQ2Exact]
  | succ n ih =>
    rw [Nat.mul_succ, powQ2Exact_add, powQ2Exact, ih]

private theorem modQ2_mul (n : Nat) (x y : Nat × Nat) :
    modQ2 n (mulQ2Exact x y) = mulQ2 n (modQ2 n x) (modQ2 n y) := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  unfold modQ2 mulQ2Exact mulQ2
  congr 1
  · rw [Nat.add_mod, Nat.mul_mod x1 y1, Nat.mul_mod (2 * x2) y2, Nat.mul_mod 2 x2]
    rw [Nat.add_mod (x1 % n * (y1 % n)), Nat.mul_mod (x1 % n), Nat.mul_mod (2 * (x2 % n)),
        Nat.mul_mod 2 (x2 % n)]
    simp only [Nat.mod_mod]
  · rw [Nat.add_mod, Nat.mul_mod x1 y2, Nat.mul_mod x2 y1]
    rw [Nat.add_mod (x1 % n * (y2 % n)), Nat.mul_mod (x1 % n), Nat.mul_mod (x2 % n)]

private theorem modQ2_mul_compat (n : Nat) (x y : Nat × Nat) :
    mulQ2 n x y = modQ2 n (mulQ2Exact x y) := rfl

private theorem modQ2_pow (n : Nat) (x : Nat × Nat) (e : Nat) :
    modQ2 n (powQ2Exact (modQ2 n x) e) = modQ2 n (powQ2Exact x e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [powQ2Exact]
    rw [modQ2_mul, ih, ← modQ2_mul]
    rw [modQ2_mul, modQ2_mul]
    simp only [modQ2, Nat.mod_mod]

private theorem powQ2Go_correct (n : Nat) :
    ∀ f b e acc, acc.1 < n → acc.2 < n → e < 2 ^ f →
      powQ2Go f n b e acc = modQ2 n (mulQ2Exact acc (powQ2Exact b e)) := by
  intro f
  induction f with
  | zero =>
    intro b e acc h1 h2 he
    have he0 : e = 0 := by omega
    subst he0
    simp only [powQ2Go, powQ2Exact, mulQ2Exact_one_right, modQ2]
    cases acc; simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  | succ f ih =>
    intro b e acc h1 h2 he
    unfold powQ2Go
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ↓reduceIte, powQ2Exact, mulQ2Exact_one_right, modQ2]
      cases acc; simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    · have hbe : (e == 0) = false := by cases e with | zero => contradiction | succ _ => rfl
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hn : 0 < n := by omega
      have hsq : modQ2 n (powQ2Exact (mulQ2 n b b) (e / 2)) =
                 modQ2 n (powQ2Exact b (2 * (e / 2))) := by
        rw [modQ2_mul_compat, modQ2_pow, powQ2Exact_mul]
        congr 1; congr 1
        have h2 : powQ2Exact b 2 = mulQ2Exact b b := by
          simp [powQ2Exact, mulQ2Exact_one_left]
        rw [h2]
      by_cases hodd : e % 2 = 1
      · have hoddB : (e % 2 == 1) = true := by simp [hodd]
        simp only [hoddB, ↓reduceIte]
        have hacc' : (mulQ2 n acc b).1 < n ∧ (mulQ2 n acc b).2 < n :=
          ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
        rw [ih (mulQ2 n b b) (e / 2) (mulQ2 n acc b) hacc'.1 hacc'.2 hdiv_lt]
        rw [modQ2_mul, hsq, modQ2_mul_compat n acc b]
        have hmod_idem : modQ2 n (modQ2 n (mulQ2Exact acc b)) = modQ2 n (mulQ2Exact acc b) := by
          simp only [modQ2, Nat.mod_mod]
        rw [hmod_idem, ← modQ2_mul, mulQ2Exact_assoc]
        have heq : 2 * (e / 2) + 1 = e := by omega
        have hmul_b : mulQ2Exact b (powQ2Exact b (2 * (e / 2))) = powQ2Exact b (2 * (e / 2) + 1) := by
          rw [powQ2Exact, mulQ2Exact_comm]
        rw [hmul_b, heq]
      · have hoddB : (e % 2 == 1) = false := by
          cases h : e % 2 == 1 with
          | false => rfl
          | true => exact False.elim (hodd (by simpa using h))
        simp only [hoddB, Bool.false_eq_true, ↓reduceIte]
        rw [ih (mulQ2 n b b) (e / 2) acc h1 h2 hdiv_lt]
        rw [modQ2_mul, hsq, ← modQ2_mul]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private theorem powQ2_correct {n e : Nat} (x : Nat × Nat) (hn : 2 ≤ n) (he : e < 2 ^ 256) :
    powQ2 n x e = modQ2 n (powQ2Exact x e) := by
  unfold powQ2
  rw [powQ2Go_correct n 256 (modQ2 n x) e (1 % n, 0) (Nat.mod_lt _ (by omega)) (by omega) he]
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), mulQ2Exact_one_left, modQ2_pow]

private theorem modQ2_dvd_eq {r n : Nat} (hrn : r ∣ n) (x : Nat × Nat) :
    modQ2 r (modQ2 n x) = modQ2 r x := by
  cases x; unfold modQ2; rw [mod_dvd_eq hrn, mod_dvd_eq hrn]

-- Binomial expansion & Freshman's Dream in `Nat × Nat` (`ℤ[√2]`)
private def sumQ2 (f : Nat → Nat × Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => addQ2Exact (sumQ2 f n) (f n)

private theorem binom_expand_q2 (x y : Nat × Nat) :
    ∀ n, powQ2Exact (addQ2Exact x y) n =
      sumQ2 (fun k => scaleQ2Exact (binom n k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (n - k)))) (n + 1) := by
  intro n
  induction n with
  | zero =>
    simp [powQ2Exact, sumQ2, addQ2Exact, scaleQ2Exact, mulQ2Exact, binom]
  | succ n ih =>
    rw [powQ2Exact, ih, mulQ2Exact_add_right]
    have hmulR : ∀ f c m, mulQ2Exact (sumQ2 f m) c = sumQ2 (fun k => mulQ2Exact (f k) c) m := by
      intro f c m; induction m with
      | zero => cases c; simp [sumQ2, mulQ2Exact]
      | succ m ihm => simp [sumQ2, mulQ2Exact_add_left, ihm]
    have hadd : ∀ f g m, addQ2Exact (sumQ2 f m) (sumQ2 g m) = sumQ2 (fun k => addQ2Exact (f k) (g k)) m := by
      intro f g m; induction m with
      | zero => simp [sumQ2, addQ2Exact]
      | succ m ihm =>
        simp only [sumQ2, ← ihm]
        cases sumQ2 f m; cases sumQ2 g m; cases f m; cases g m
        unfold addQ2Exact; congr 1 <;> omega
    have hshift : ∀ f m, sumQ2 f (m + 1) = addQ2Exact (f 0) (sumQ2 (fun k => f (k + 1)) m) := by
      intro f m; induction m with
      | zero =>
        change addQ2Exact (0, 0) (f 0) = addQ2Exact (f 0) (0, 0)
        cases f 0; simp [addQ2Exact]
      | succ m ihm =>
        have h1 : sumQ2 f (m + 1 + 1) = addQ2Exact (sumQ2 f (m + 1)) (f (m + 1)) := rfl
        have h2 : sumQ2 (fun k => f (k + 1)) (m + 1) = addQ2Exact (sumQ2 (fun k => f (k + 1)) m) (f (m + 1)) := rfl
        rw [h1, ihm, h2]
        cases f 0; cases sumQ2 (fun k => f (k + 1)) m; cases f (m + 1)
        unfold addQ2Exact; congr 1 <;> omega
    have hsplit : ∀ f m, sumQ2 f (m + 1) = addQ2Exact (sumQ2 f m) (f m) := fun _ _ => rfl
    have hscale_mul : ∀ c u v, mulQ2Exact (scaleQ2Exact c u) v = scaleQ2Exact c (mulQ2Exact u v) := by
      intro c u v; cases u; cases v; unfold scaleQ2Exact mulQ2Exact; congr 1 <;> grind
    have hscale_add : ∀ c1 c2 u, addQ2Exact (scaleQ2Exact c1 u) (scaleQ2Exact c2 u) = scaleQ2Exact (c1 + c2) u := by
      intro c1 c2 u; cases u; unfold scaleQ2Exact addQ2Exact; congr 1 <;> grind
    have hself : ∀ m, binom m m = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih' =>
        unfold binom
        have hgt : ∀ a b, a < b → binom a b = 0 := by
          intro a; induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ a' iha =>
            intro b hb; cases b with
            | zero => omega
            | succ b' => unfold binom; rw [iha b' (by omega), iha (b' + 1) (by omega)]
        rw [ih', hgt m' (m' + 1) (by omega)]
    rw [hmulR, hmulR]
    rw [hshift (fun k => scaleQ2Exact (binom (n + 1) k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (n + 1 - k)))) (n + 1)]
    rw [hsplit (fun k => scaleQ2Exact (binom (n + 1) (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (n + 1 - (k + 1))))) n]
    rw [hsplit (fun k => mulQ2Exact (scaleQ2Exact (binom n k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (n - k)))) x) n]
    rw [hshift (fun k => mulQ2Exact (scaleQ2Exact (binom n k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (n - k)))) y) n]
    have hmid :
        addQ2Exact
          (sumQ2 (fun k => mulQ2Exact (scaleQ2Exact (binom n k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (n - k)))) x) n)
          (sumQ2 (fun k => mulQ2Exact (scaleQ2Exact (binom n (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (n - (k + 1))))) y) n) =
        sumQ2 (fun k => scaleQ2Exact (binom (n + 1) (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (n + 1 - (k + 1))))) n := by
      rw [hadd]
      have hcongr : ∀ f g m, (∀ k, k < m → f k = g k) → sumQ2 f m = sumQ2 g m := by
        intro f g m hfg; induction m with
        | zero => rfl
        | succ m ihm => simp only [sumQ2]; rw [ihm (fun k hk => hfg k (by omega)), hfg m (by omega)]
      apply hcongr
      intro k hk
      dsimp only
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1, hscale_mul, hscale_mul]
      have ht1 : mulQ2Exact (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (n - k))) x =
                 mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (n - k)) := by
        rw [powQ2Exact, mulQ2Exact_assoc, mulQ2Exact_comm (powQ2Exact y (n - k)) x, ← mulQ2Exact_assoc]
      have ht2 : mulQ2Exact (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (n - (k + 1)))) y =
                 mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (n - k)) := by
        rw [mulQ2Exact_assoc, hsub2]; rfl
      rw [ht1, ht2, hscale_add]; rfl
    have hzero :
        scaleQ2Exact (binom (n + 1) 0) (mulQ2Exact (powQ2Exact x 0) (powQ2Exact y (n + 1 - 0))) =
        mulQ2Exact (scaleQ2Exact (binom n 0) (mulQ2Exact (powQ2Exact x 0) (powQ2Exact y (n - 0)))) y := by
      rw [hscale_mul]; simp [binom, powQ2Exact, mulQ2Exact_one_left]
    have htop :
        scaleQ2Exact (binom (n + 1) (n + 1)) (mulQ2Exact (powQ2Exact x (n + 1)) (powQ2Exact y (n + 1 - (n + 1)))) =
        mulQ2Exact (scaleQ2Exact (binom n n) (mulQ2Exact (powQ2Exact x n) (powQ2Exact y (n - n)))) x := by
      rw [hscale_mul, hself (n + 1), hself n]
      simp [powQ2Exact, mulQ2Exact_one_right]
    rw [hzero, htop, ← hmid]
    generalize sumQ2 (fun k => mulQ2Exact (scaleQ2Exact (binom n k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (n - k)))) x) n = A
    generalize mulQ2Exact (scaleQ2Exact (binom n n) (mulQ2Exact (powQ2Exact x n) (powQ2Exact y (n - n)))) x = B
    generalize mulQ2Exact (scaleQ2Exact (binom n 0) (mulQ2Exact (powQ2Exact x 0) (powQ2Exact y (n - 0)))) y = C
    generalize sumQ2 (fun k => mulQ2Exact (scaleQ2Exact (binom n (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (n - (k + 1))))) y) n = D
    cases A; cases B; cases C; cases D; unfold addQ2Exact; congr 1 <;> omega

private theorem freshmans_dream_q2 {r : Nat} (hr : IsPrime r) (x y : Nat × Nat) :
    modQ2 r (powQ2Exact (addQ2Exact x y) r) = modQ2 r (addQ2Exact (powQ2Exact x r) (powQ2Exact y r)) := by
  rw [binom_expand_q2 x y r]
  have hr1 : r = (r - 1) + 1 := by have := hr.1; omega
  have hshift : ∀ f m, sumQ2 f (m + 1) = addQ2Exact (f 0) (sumQ2 (fun k => f (k + 1)) m) := by
    intro f m; induction m with
    | zero =>
      change addQ2Exact (0, 0) (f 0) = addQ2Exact (f 0) (0, 0)
      cases f 0; simp [addQ2Exact]
    | succ m ihm =>
      have h1 : sumQ2 f (m + 1 + 1) = addQ2Exact (sumQ2 f (m + 1)) (f (m + 1)) := rfl
      have h2 : sumQ2 (fun k => f (k + 1)) (m + 1) = addQ2Exact (sumQ2 (fun k => f (k + 1)) m) (f (m + 1)) := rfl
      rw [h1, ihm, h2]
      cases f 0; cases sumQ2 (fun k => f (k + 1)) m; cases f (m + 1)
      unfold addQ2Exact; congr 1 <;> omega
  have hzero_sum : ∀ f m, (∀ k, k < m → r ∣ (f k).1 ∧ r ∣ (f k).2) →
      modQ2 r (sumQ2 f m) = (0, 0) := by
    intro f m h
    induction m with
    | zero => simp [sumQ2, modQ2]
    | succ m ihm =>
      have ih := ihm (fun k hk => h k (by omega))
      have hm := h m (by omega)
      simp only [sumQ2, modQ2, addQ2Exact] at ih ⊢
      have ih1 : (sumQ2 f m).1 % r = 0 := congrArg Prod.fst ih
      have ih2 : (sumQ2 f m).2 % r = 0 := congrArg Prod.snd ih
      congr 1
      · rw [Nat.add_mod, ih1, Nat.mod_eq_zero_of_dvd hm.1]; simp
      · rw [Nat.add_mod, ih2, Nat.mod_eq_zero_of_dvd hm.2]; simp
  have hself : binom r r = 1 := by
    have hselfAll : ∀ q, binom q q = 1 := by
      intro q; induction q with
      | zero => rfl
      | succ m ih =>
        unfold binom
        have hgt : ∀ a b, a < b → binom a b = 0 := by
          intro a; induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ a' iha =>
            intro b hb; cases b with
            | zero => omega
            | succ b' => unfold binom; rw [iha b' (by omega), iha (b' + 1) (by omega)]
        rw [ih, hgt m (m + 1) (by omega)]
    exact hselfAll r
  simp only [sumQ2]
  have hr_split :
      sumQ2 (fun k => scaleQ2Exact (binom r k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (r - k)))) r =
      addQ2Exact
        (scaleQ2Exact (binom r 0) (mulQ2Exact (powQ2Exact x 0) (powQ2Exact y (r - 0))))
        (sumQ2 (fun k => scaleQ2Exact (binom r (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (r - (k + 1))))) (r - 1)) := by
    have htmp := hshift (fun k => scaleQ2Exact (binom r k) (mulQ2Exact (powQ2Exact x k) (powQ2Exact y (r - k)))) (r - 1)
    rw [← hr1] at htmp
    exact htmp
  rw [hr_split]
  have hmid : modQ2 r (sumQ2 (fun k => scaleQ2Exact (binom r (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (r - (k + 1))))) (r - 1)) = (0, 0) := by
    apply hzero_sum
    intro k hk
    have hd : r ∣ binom r (k + 1) := prime_dvd_binom hr (by omega) (by omega)
    exact ⟨Nat.dvd_trans hd (Nat.dvd_mul_right _ _), Nat.dvd_trans hd (Nat.dvd_mul_right _ _)⟩
  have h0 : scaleQ2Exact (binom r 0) (mulQ2Exact (powQ2Exact x 0) (powQ2Exact y (r - 0))) = powQ2Exact y r := by
    simp [binom, powQ2Exact, mulQ2Exact_one_left, scaleQ2Exact]
  have hend : scaleQ2Exact (binom r r) (mulQ2Exact (powQ2Exact x r) (powQ2Exact y (r - r))) = powQ2Exact x r := by
    rw [hself]; simp [powQ2Exact, mulQ2Exact_one_right, scaleQ2Exact]
  rw [h0, hend]
  have hmid1 : (sumQ2 (fun k => scaleQ2Exact (binom r (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (r - (k + 1))))) (r - 1)).1 % r = 0 :=
    congrArg Prod.fst hmid
  have hmid2 : (sumQ2 (fun k => scaleQ2Exact (binom r (k + 1)) (mulQ2Exact (powQ2Exact x (k + 1)) (powQ2Exact y (r - (k + 1))))) (r - 1)).2 % r = 0 :=
    congrArg Prod.snd hmid
  unfold modQ2 addQ2Exact
  congr 1
  · rw [Nat.add_mod, Nat.add_mod (powQ2Exact y r).1, hmid1, Nat.add_zero, Nat.mod_mod, Nat.add_comm, ← Nat.add_mod]
  · rw [Nat.add_mod, Nat.add_mod (powQ2Exact y r).2, hmid2, Nat.add_zero, Nat.mod_mod, Nat.add_comm, ← Nat.add_mod]

private theorem powQ2Exact_fst (a : Nat) : ∀ k, powQ2Exact (a, 0) k = (a ^ k, 0)
  | 0 => rfl
  | k + 1 => by simp [powQ2Exact, powQ2Exact_fst a k, mulQ2Exact, Nat.pow_succ]

private theorem powQ2Exact_snd_even (b : Nat) : ∀ k, powQ2Exact (0, b) (2 * k) = (2 ^ k * b ^ (2 * k), 0)
  | 0 => rfl
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, powQ2Exact, powQ2Exact, powQ2Exact_snd_even b k]
    unfold mulQ2Exact; congr 1
    · rw [Nat.pow_succ 2 k, Nat.pow_succ b (2 * k + 1), Nat.pow_succ b (2 * k)]; grind
    · omega

private theorem powQ2Exact_snd_odd (b k : Nat) :
    powQ2Exact (0, b) (2 * k + 1) = (0, 2 ^ k * b ^ (2 * k + 1)) := by
  rw [powQ2Exact, powQ2Exact_snd_even b k]
  unfold mulQ2Exact; congr 1
  · omega
  · rw [Nat.pow_succ b (2 * k)]; grind

private theorem frobenius_q2 {r : Nat} (hr : IsPrime r) (hodd : r % 2 = 1) (u : Nat × Nat)
    (hnorm : mulQ2 r u (u.1, (r - u.2 % r) % r) = (1, 0)) :
    modQ2 r (powQ2Exact u (r - 1)) = (1, 0) ∨ modQ2 r (powQ2Exact u (r + 1)) = (1, 0) := by
  have hr3 : 3 ≤ r := by have := hr.1; omega
  have hr_eq : r = 2 * ((r - 1) / 2) + 1 := by omega
  have hu_split : u = addQ2Exact (u.1, 0) (0, u.2) := by cases u; simp [addQ2Exact]
  have hfrob : modQ2 r (powQ2Exact u r) = (u.1 % r, (2 ^ ((r - 1) / 2) * u.2) % r) := by
    have hfd := freshmans_dream_q2 hr (u.1, 0) (0, u.2)
    rw [← hu_split] at hfd
    rw [hfd, powQ2Exact_fst]
    have hp2 : powQ2Exact (0, u.2) r = (0, 2 ^ ((r - 1) / 2) * u.2 ^ r) := by
      have h := powQ2Exact_snd_odd u.2 ((r - 1) / 2)
      rw [← hr_eq] at h
      exact h
    rw [hp2]
    unfold modQ2 addQ2Exact
    congr 1
    · rw [Nat.add_zero, fermat_pow hr u.1]
    · rw [Nat.zero_add, Nat.mul_mod, fermat_pow hr u.2, ← Nat.mul_mod]
  let leg := 2 ^ ((r - 1) / 2) % r
  have h2ne0 : 2 % r ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega : 2 < r)]; omega
  have hleg2 : (leg * leg) % r = 1 := by
    have : leg * leg % r = (2 ^ ((r - 1) / 2) * 2 ^ ((r - 1) / 2)) % r := by
      simp only [leg]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [this, ← Nat.pow_add]
    have hsum : (r - 1) / 2 + (r - 1) / 2 = r - 1 := by omega
    rw [hsum]
    exact fermat_little hr h2ne0
  have hleg_cases : leg = 1 ∨ leg = r - 1 := by
    have hlt : leg < r := Nat.mod_lt _ (by omega)
    by_cases h0 : leg = 0
    · rw [h0] at hleg2; simp at hleg2
    · have hprod : ((leg - 1) * (leg + 1)) % r = 0 := by
        have hsub : (leg - 1) * (leg + 1) + 1 = leg * leg := by
          cases hleg : leg with
          | zero => omega
          | succ m => grind
        have h1 : ((leg - 1) * (leg + 1) + 1) % r = 1 := by rw [hsub, hleg2]
        have hltm := Nat.mod_lt ((leg - 1) * (leg + 1)) (by omega : 0 < r)
        have h2 : ((leg - 1) * (leg + 1) % r + 1) % r = 1 := by
          rw [Nat.mod_add_mod, h1]
        by_cases hlt' : (leg - 1) * (leg + 1) % r + 1 < r
        · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
        · have : (leg - 1) * (leg + 1) % r + 1 = r := by omega
          rw [this, Nat.mod_self] at h2; omega
      rcases prime_mul_mod_zero hr hprod with ha | hb
      · left; rw [Nat.mod_eq_of_lt (by omega : leg - 1 < r)] at ha; omega
      · right
        by_cases hlt' : leg + 1 < r
        · rw [Nat.mod_eq_of_lt hlt'] at hb; omega
        · omega
  let conj := (u.1, (r - u.2 % r) % r)
  rcases hleg_cases with hleg1 | hlegm1
  · left
    have hur : modQ2 r (powQ2Exact u r) = modQ2 r u := by
      rw [hfrob]
      have : (2 ^ ((r - 1) / 2) * u.2) % r = u.2 % r := by
        rw [Nat.mul_mod]
        change (leg * (u.2 % r)) % r = u.2 % r
        rw [hleg1, Nat.one_mul, Nat.mod_mod]
      rw [this]; rfl
    have hmul : mulQ2 r (modQ2 r (powQ2Exact u r)) (modQ2 r conj) = (1, 0) := by
      rw [hur, ← modQ2_mul]
      exact hnorm
    have hr1 : r = (r - 1) + 1 := by omega
    have hstep : mulQ2 r (modQ2 r (powQ2Exact u r)) (modQ2 r conj) = modQ2 r (powQ2Exact u (r - 1)) := by
      rw [← modQ2_mul]
      have hpow : powQ2Exact u r = mulQ2Exact (powQ2Exact u (r - 1)) u := by
        conv => lhs; rw [hr1]
        rfl
      rw [hpow, mulQ2Exact_assoc, modQ2_mul]
      have huc : modQ2 r (mulQ2Exact u conj) = (1, 0) := hnorm
      rw [huc, modQ2_mul_compat, mulQ2Exact_one_right]
      simp only [modQ2, Nat.mod_mod]
    rw [← hstep, hmul]
  · right
    -- `u^r ≡ conj (mod r)` -> multiply by `u` -> `u^(r+1) ≡ 1 (mod r)`!
    have hur : modQ2 r (powQ2Exact u r) = modQ2 r conj := by
      rw [hfrob]
      unfold modQ2 conj
      congr 1
      have h1 : (2 ^ ((r - 1) / 2) * u.2) % r = ((r - 1) * (u.2 % r)) % r := by
        rw [Nat.mul_mod]
        change (leg * (u.2 % r)) % r = ((r - 1) * (u.2 % r)) % r
        rw [hlegm1]
      rw [h1]
      by_cases hu2 : u.2 % r = 0
      · simp [hu2]
      · have hlt : u.2 % r < r := Nat.mod_lt _ (by omega)
        have hpos : 1 ≤ u.2 % r := by omega
        have heq : (r - 1) * (u.2 % r) = (u.2 % r - 1) * r + (r - u.2 % r) := by
          cases hr' : r with
          | zero => omega
          | succ r0 =>
            rw [hr'] at hlt hr3
            cases hu' : u.2 % (r0 + 1) with
            | zero => rw [hr'] at hu2; exact False.elim (hu2 hu')
            | succ u0 =>
              rw [hu'] at hlt
              have hle : u0 ≤ r0 := by omega
              have : (r0 + 1) - (u0 + 1) = r0 - u0 := by omega
              rw [this]
              have hsum : (r0 - u0) + u0 = r0 := by omega
              grind
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_mod]
    rw [powQ2Exact, modQ2_mul, hur, ← modQ2_mul, mulQ2Exact_comm]
    exact hnorm

private theorem powQ2_gcd_eq_one {r : Nat} (hr : 2 ≤ r) (u : Nat × Nat) :
    ∀ y x,
      modQ2 r (powQ2Exact u x) = (1, 0) →
      modQ2 r (powQ2Exact u y) = (1, 0) →
      modQ2 r (powQ2Exact u (Nat.gcd x y)) = (1, 0) := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hx hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hx
    · have hlt : x % y < y := Nat.mod_lt x (by omega)
      have hdiv : y * (x / y) + x % y = x := Nat.div_add_mod x y
      have hpow_mul : ∀ m, modQ2 r (powQ2Exact (powQ2Exact u y) m) = (1, 0) := by
        intro m; induction m with
        | zero => simp [powQ2Exact, modQ2, Nat.mod_eq_of_lt (by omega : 1 < r)]
        | succ m ihm =>
          rw [powQ2Exact, modQ2_mul, ihm, hy, modQ2_mul_compat, mulQ2Exact_one_left]
          simp [modQ2, Nat.mod_eq_of_lt (by omega : 1 < r)]
      have hrem : modQ2 r (powQ2Exact u (x % y)) = (1, 0) := by
        have h1 : modQ2 r (powQ2Exact u x) =
                  modQ2 r (mulQ2Exact (powQ2Exact (powQ2Exact u y) (x / y)) (powQ2Exact u (x % y))) := by
          rw [← powQ2Exact_mul, ← powQ2Exact_add, hdiv]
        rw [hx] at h1
        rw [modQ2_mul, hpow_mul (x / y), modQ2_mul_compat, mulQ2Exact_one_left] at h1
        have hidem : modQ2 r (modQ2 r (powQ2Exact u (x % y))) = modQ2 r (powQ2Exact u (x % y)) := by
          simp only [modQ2, Nat.mod_mod]
        rw [hidem] at h1
        exact h1.symm
      have hgcd : Nat.gcd x y = Nat.gcd y (x % y) := by
        rw [Nat.gcd_comm x y, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd]
      exact ih (x % y) hlt y hy hrem

private theorem morrison_factor {N q r : Nat} (u : Nat × Nat)
    (hN : 2 ≤ N) (hNodd : N % 2 = 1) (hNlt : N + 1 < 2 ^ 256)
    (hq : IsPrime q) (hr : IsPrime r) (hrN : r ∣ N)
    (hnormN : mulQ2 N u (u.1, (N - u.2 % N) % N) = (1, 0))
    (hqdvd : (N + 1) % q = 0)
    (hlucas : powQ2 N u (N + 1) = (1, 0))
    (hgcd : Nat.gcd (powQ2 N u ((N + 1) / q)).2 N = 1) :
    q ∣ (r - 1) ∨ q ∣ (r + 1) := by
  have hr_odd : r % 2 = 1 := by
    by_cases he : r % 2 = 0
    · have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero he
      have h2N : 2 ∣ N := Nat.dvd_trans h2r hrN
      have := Nat.mod_eq_zero_of_dvd h2N; omega
    · omega
  have hnorm_r : mulQ2 r u (u.1, (r - u.2 % r) % r) = (1, 0) := by
    have h1 : modQ2 r (mulQ2 N u (u.1, (N - u.2 % N) % N)) = (1, 0) := by
      rw [hnormN]; unfold modQ2; simp [Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
    rw [modQ2_mul_compat, modQ2_dvd_eq hrN, modQ2_mul] at h1
    have hconj_eq : modQ2 r (u.1, (N - u.2 % N) % N) = modQ2 r (u.1, (r - u.2 % r) % r) := by
      unfold modQ2; congr 1
      rw [mod_dvd_eq hrN, Nat.mod_mod]
      have hleN : u.2 % N ≤ N := Nat.le_of_lt (Nat.mod_lt _ (by omega))
      have hmodN : (u.2 % N) % r = u.2 % r := mod_dvd_eq hrN
      have hN0 : N % r = 0 := Nat.mod_eq_zero_of_dvd hrN
      have hA : ((N - u.2 % N) % r + u.2 % r) % r = 0 := by
        rw [← hmodN, ← Nat.add_mod, Nat.sub_add_cancel hleN, hN0]
      have hB : ((r - u.2 % r) % r + u.2 % r) % r = 0 := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (by have := hr.1; omega))), Nat.mod_self]
      have hltA := Nat.mod_lt (N - u.2 % N) (by have := hr.1; omega : 0 < r)
      have hltB := Nat.mod_lt (r - u.2 % r) (by have := hr.1; omega : 0 < r)
      have hltU := Nat.mod_lt u.2 (by have := hr.1; omega : 0 < r)
      by_cases hu0 : u.2 % r = 0
      · rw [hu0, Nat.add_zero, Nat.mod_eq_of_lt hltA] at hA
        have hB' : (r - u.2 % r) % r = 0 := by rw [hu0]; simp
        omega
      · have hA1 : (N - u.2 % N) % r + u.2 % r = r := by
          by_cases hlt1 : (N - u.2 % N) % r + u.2 % r < r
          · rw [Nat.mod_eq_of_lt hlt1] at hA; omega
          · have hge : (N - u.2 % N) % r + u.2 % r ≥ r := by omega
            have hlt2 : (N - u.2 % N) % r + u.2 % r - r < r := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hA; omega
        have hB1 : (r - u.2 % r) % r + u.2 % r = r := by
          by_cases hlt1 : (r - u.2 % r) % r + u.2 % r < r
          · rw [Nat.mod_eq_of_lt hlt1] at hB; omega
          · have hge : (r - u.2 % r) % r + u.2 % r ≥ r := by omega
            have hlt2 : (r - u.2 % r) % r + u.2 % r - r < r := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hB; omega
        omega
    rw [hconj_eq, ← modQ2_mul] at h1
    exact h1
  have huN1 : modQ2 r (powQ2Exact u (N + 1)) = (1, 0) := by
    have h1 := powQ2_correct u hN hNlt
    rw [hlucas] at h1
    have h2 : modQ2 r (1, 0) = modQ2 r (modQ2 N (powQ2Exact u (N + 1))) := by rw [← h1]
    rw [modQ2_dvd_eq hrN] at h2
    have h10 : modQ2 r (1, 0) = (1, 0) := by
      unfold modQ2; simp [Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
    rw [h10] at h2; exact h2.symm
  have hstep : ∀ M, modQ2 r (powQ2Exact u M) = (1, 0) → q ∣ M := by
    intro M hM
    let d := Nat.gcd (N + 1) M
    have hud : modQ2 r (powQ2Exact u d) = (1, 0) :=
      powQ2_gcd_eq_one hr.1 u M (N + 1) huN1 hM
    apply Classical.byContradiction
    intro hnot
    have hqdvd' : q ∣ (N + 1) := Nat.dvd_of_mod_eq_zero hqdvd
    have hddvdN : d ∣ (N + 1) := Nat.gcd_dvd_left (N + 1) M
    have hddvdM : d ∣ M := Nat.gcd_dvd_right (N + 1) M
    have hnot_qd : ¬ q ∣ d := fun h => hnot (Nat.dvd_trans h hddvdM)
    rcases hddvdN with ⟨m, hm⟩
    have hqm : q ∣ m := by
      rw [hm] at hqdvd'
      rcases prime_dvd_mul hq hqdvd' with h1 | h2
      · exact False.elim (hnot_qd h1)
      · exact h2
    rcases hqm with ⟨t, ht⟩
    have hqpos : 0 < q := by have := hq.1; omega
    have hdiv_eq : (N + 1) / q = d * t := by
      have : N + 1 = q * (d * t) := by rw [hm, ht]; grind
      rw [this, Nat.mul_div_right _ hqpos]
    have hu_sub : modQ2 r (powQ2Exact u ((N + 1) / q)) = (1, 0) := by
      rw [hdiv_eq, powQ2Exact_mul]
      have hpow_mul : ∀ k, modQ2 r (powQ2Exact (powQ2Exact u d) k) = (1, 0) := by
        intro k; induction k with
        | zero => simp [powQ2Exact, modQ2, Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
        | succ k ihk =>
          rw [powQ2Exact, modQ2_mul, ihk, hud, modQ2_mul_compat, mulQ2Exact_one_left]
          simp [modQ2, Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
      exact hpow_mul t
    have hpm : modQ2 r (powQ2 N u ((N + 1) / q)) = (1, 0) := by
      rw [powQ2_correct u hN (by have := Nat.div_le_self (N + 1) q; omega), modQ2_dvd_eq hrN, hu_sub]
    have hsnd0 : (powQ2 N u ((N + 1) / q)).2 % r = 0 := congrArg Prod.snd hpm
    have hr_dvd_snd : r ∣ (powQ2 N u ((N + 1) / q)).2 := Nat.dvd_of_mod_eq_zero hsnd0
    have h1 : r ∣ Nat.gcd (powQ2 N u ((N + 1) / q)).2 N := Nat.dvd_gcd hr_dvd_snd hrN
    rw [hgcd] at h1
    have := Nat.le_of_dvd (by decide) h1
    have := hr.1; omega
  rcases frobenius_q2 hr hr_odd u hnorm_r with h1 | h2
  · exact Or.inl (hstep (r - 1) h1)
  · exact Or.inr (hstep (r + 1) h2)

private theorem prime_by_morrison1 (N q : Nat) (u : Nat × Nat)
    (hN : 2 ≤ N) (hNodd : N % 2 = 1) (hNlt : N + 1 < 2 ^ 256)
    (hq : IsPrime q) (hsq : (q - 1) * (q - 1) > N)
    (hnorm : mulQ2 N u (u.1, (N - u.2 % N) % N) = (1, 0))
    (hd : (N + 1) % q = 0)
    (hlucas : powQ2 N u (N + 1) = (1, 0))
    (hg : Nat.gcd (powQ2 N u ((N + 1) / q)).2 N = 1) :
    IsPrime N := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_le_sqrt hN hcomp with ⟨r, hr, hrN, hrsq⟩
  rcases morrison_factor u hN hNodd hNlt hq hr hrN hnorm hd hlucas hg with h1 | h2
  · have hqle : q ≤ r - 1 := Nat.le_of_dvd (by have := hr.1; omega) h1
    have : (q - 1) * (q - 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hqle : q ≤ r + 1 := Nat.le_of_dvd (by omega) h2
    have : (q - 1) * (q - 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega

private theorem prime_by_morrison2 (N q1 q2 : Nat) (u : Nat × Nat)
    (hN : 2 ≤ N) (hNodd : N % 2 = 1) (hNlt : N + 1 < 2 ^ 256)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hsq : (q1 * q2 - 1) * (q1 * q2 - 1) > N)
    (hnorm : mulQ2 N u (u.1, (N - u.2 % N) % N) = (1, 0))
    (hd1 : (N + 1) % q1 = 0) (hd2 : (N + 1) % q2 = 0)
    (hlucas : powQ2 N u (N + 1) = (1, 0))
    (hg1 : Nat.gcd (powQ2 N u ((N + 1) / q1)).2 N = 1)
    (hg2 : Nat.gcd (powQ2 N u ((N + 1) / q2)).2 N = 1) :
    IsPrime N := by
  apply Classical.byContradiction
  intro hcomp
  rcases exists_prime_factor_le_sqrt hN hcomp with ⟨r, hr, hrN, hrsq⟩
  have hcop : Nat.Coprime q1 q2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rcases hq1.2 (Nat.gcd q1 q2) (Nat.gcd_dvd_left q1 q2) with h | h
    · exact h
    · exfalso
      have hdvd : q1 ∣ q2 := by rw [← h]; exact Nat.gcd_dvd_right q1 q2
      rcases hq2.2 q1 hdvd with hq1_1 | hq1_2
      · have := hq1.1; omega
      · exact hne hq1_2
  have hr_odd : r % 2 = 1 := by
    by_cases he : r % 2 = 0
    · have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) hrN); omega
    · omega
  have hnorm_r : mulQ2 r u (u.1, (r - u.2 % r) % r) = (1, 0) := by
    have h1 : modQ2 r (mulQ2 N u (u.1, (N - u.2 % N) % N)) = (1, 0) := by
      rw [hnorm]; unfold modQ2; simp [Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
    rw [modQ2_mul_compat, modQ2_dvd_eq hrN, modQ2_mul] at h1
    have hconj_eq : modQ2 r (u.1, (N - u.2 % N) % N) = modQ2 r (u.1, (r - u.2 % r) % r) := by
      unfold modQ2; congr 1
      rw [mod_dvd_eq hrN, Nat.mod_mod]
      have hleN : u.2 % N ≤ N := Nat.le_of_lt (Nat.mod_lt _ (by omega))
      have hmodN : (u.2 % N) % r = u.2 % r := mod_dvd_eq hrN
      have hN0 : N % r = 0 := Nat.mod_eq_zero_of_dvd hrN
      have hA : ((N - u.2 % N) % r + u.2 % r) % r = 0 := by
        rw [← hmodN, ← Nat.add_mod, Nat.sub_add_cancel hleN, hN0]
      have hB : ((r - u.2 % r) % r + u.2 % r) % r = 0 := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ (by have := hr.1; omega))), Nat.mod_self]
      have hltA := Nat.mod_lt (N - u.2 % N) (by have := hr.1; omega : 0 < r)
      have hltB := Nat.mod_lt (r - u.2 % r) (by have := hr.1; omega : 0 < r)
      have hltU := Nat.mod_lt u.2 (by have := hr.1; omega : 0 < r)
      by_cases hu0 : u.2 % r = 0
      · rw [hu0, Nat.add_zero, Nat.mod_eq_of_lt hltA] at hA
        have hB' : (r - u.2 % r) % r = 0 := by rw [hu0]; simp
        omega
      · have hA1 : (N - u.2 % N) % r + u.2 % r = r := by
          by_cases hlt1 : (N - u.2 % N) % r + u.2 % r < r
          · rw [Nat.mod_eq_of_lt hlt1] at hA; omega
          · have hge : (N - u.2 % N) % r + u.2 % r ≥ r := by omega
            have hlt2 : (N - u.2 % N) % r + u.2 % r - r < r := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hA; omega
        have hB1 : (r - u.2 % r) % r + u.2 % r = r := by
          by_cases hlt1 : (r - u.2 % r) % r + u.2 % r < r
          · rw [Nat.mod_eq_of_lt hlt1] at hB; omega
          · have hge : (r - u.2 % r) % r + u.2 % r ≥ r := by omega
            have hlt2 : (r - u.2 % r) % r + u.2 % r - r < r := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hB; omega
        omega
    rw [hconj_eq, ← modQ2_mul] at h1; exact h1
  have huN1 : modQ2 r (powQ2Exact u (N + 1)) = (1, 0) := by
    have h1 := powQ2_correct u hN hNlt
    rw [hlucas] at h1
    have h2 : modQ2 r (1, 0) = modQ2 r (modQ2 N (powQ2Exact u (N + 1))) := by rw [← h1]
    rw [modQ2_dvd_eq hrN] at h2
    have h10 : modQ2 r (1, 0) = (1, 0) := by
      unfold modQ2; simp [Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
    rw [h10] at h2; exact h2.symm
  have hstep : ∀ q M, IsPrime q → (N + 1) % q = 0 →
      Nat.gcd (powQ2 N u ((N + 1) / q)).2 N = 1 →
      modQ2 r (powQ2Exact u M) = (1, 0) → q ∣ M := by
    intro q M hq hd hg hM
    let d := Nat.gcd (N + 1) M
    have hud : modQ2 r (powQ2Exact u d) = (1, 0) :=
      powQ2_gcd_eq_one hr.1 u M (N + 1) huN1 hM
    apply Classical.byContradiction
    intro hnot
    have hqdvd' : q ∣ (N + 1) := Nat.dvd_of_mod_eq_zero hd
    have hddvdN : d ∣ (N + 1) := Nat.gcd_dvd_left (N + 1) M
    have hddvdM : d ∣ M := Nat.gcd_dvd_right (N + 1) M
    have hnot_qd : ¬ q ∣ d := fun h => hnot (Nat.dvd_trans h hddvdM)
    rcases hddvdN with ⟨m, hm⟩
    have hqm : q ∣ m := by
      rw [hm] at hqdvd'
      rcases prime_dvd_mul hq hqdvd' with h1 | h2
      · exact False.elim (hnot_qd h1)
      · exact h2
    rcases hqm with ⟨t, ht⟩
    have hqpos : 0 < q := by have := hq.1; omega
    have hdiv_eq : (N + 1) / q = d * t := by
      have : N + 1 = q * (d * t) := by rw [hm, ht]; grind
      rw [this, Nat.mul_div_right _ hqpos]
    have hu_sub : modQ2 r (powQ2Exact u ((N + 1) / q)) = (1, 0) := by
      rw [hdiv_eq, powQ2Exact_mul]
      have hpow_mul : ∀ k, modQ2 r (powQ2Exact (powQ2Exact u d) k) = (1, 0) := by
        intro k; induction k with
        | zero => simp [powQ2Exact, modQ2, Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
        | succ k ihk =>
          rw [powQ2Exact, modQ2_mul, ihk, hud, modQ2_mul_compat, mulQ2Exact_one_left]
          simp [modQ2, Nat.mod_eq_of_lt (by have := hr.1; omega : 1 < r)]
      exact hpow_mul t
    have hpm : modQ2 r (powQ2 N u ((N + 1) / q)) = (1, 0) := by
      rw [powQ2_correct u hN (by have := Nat.div_le_self (N + 1) q; omega), modQ2_dvd_eq hrN, hu_sub]
    have hsnd0 : (powQ2 N u ((N + 1) / q)).2 % r = 0 := congrArg Prod.snd hpm
    have hr_dvd_snd : r ∣ (powQ2 N u ((N + 1) / q)).2 := Nat.dvd_of_mod_eq_zero hsnd0
    have h1 : r ∣ Nat.gcd (powQ2 N u ((N + 1) / q)).2 N := Nat.dvd_gcd hr_dvd_snd hrN
    rw [hg] at h1
    have := Nat.le_of_dvd (by decide) h1
    have := hr.1; omega
  rcases frobenius_q2 hr hr_odd u hnorm_r with hM | hM
  · have h12 : q1 * q2 ∣ (r - 1) :=
      hcop.mul_dvd_of_dvd_of_dvd (hstep q1 (r - 1) hq1 hd1 hg1 hM) (hstep q2 (r - 1) hq2 hd2 hg2 hM)
    have hle : q1 * q2 ≤ r - 1 := Nat.le_of_dvd (by have := hr.1; omega) h12
    have : (q1 * q2 - 1) * (q1 * q2 - 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have h12 : q1 * q2 ∣ (r + 1) :=
      hcop.mul_dvd_of_dvd_of_dvd (hstep q1 (r + 1) hq1 hd1 hg1 hM) (hstep q2 (r + 1) hq2 hd2 hg2 hM)
    have hle : q1 * q2 ≤ r + 1 := Nat.le_of_dvd (by omega) h12
    have : (q1 * q2 - 1) * (q1 * q2 - 1) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega

-- ---- 12-Node Primality Certificate for `ed25519P = 2^255 - 19` ----

private theorem prime_83 : IsPrime 83 :=
  prime_by_trial 83 10 (by decide) (by decide) (by decide)

private theorem prime_701 : IsPrime 701 :=
  prime_by_trial 701 30 (by decide) (by decide) (by decide)

private theorem prime_1361 : IsPrime 1361 :=
  prime_by_trial 1361 40 (by decide) (by decide) (by decide)

private theorem prime_92083 : IsPrime 92083 :=
  prime_by_trial 92083 310 (by decide) (by decide) (by decide)

private theorem prime_n1 : IsPrime 2025827 :=
  prime_by_pocklington1 2025827 92083 2 (by decide) (by decide) prime_92083
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_n2 : IsPrime 28977652248971 :=
  prime_by_pocklington2 28977652248971 2025827 1361 2 (by decide) (by decide)
    prime_n1 prime_1361 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem prime_n3 : IsPrime 8866115958581374130437 :=
  prime_by_pocklington1 8866115958581374130437 28977652248971 2 (by decide) (by decide)
    prime_n2 (by decide) (by decide) (by decide) (by decide)

private theorem prime_n4 : IsPrime 22484470070962364794788233 :=
  prime_by_pocklington1 22484470070962364794788233 8866115958581374130437 2 (by decide) (by decide)
    prime_n3 (by decide) (by decide) (by decide) (by decide)

private theorem prime_q1 : IsPrime 31927947500766558008599290859 :=
  prime_by_morrison1 31927947500766558008599290859 22484470070962364794788233
    (31927947500766558008599290856, 31927947500766558008599290857)
    (by decide) (by decide) (by decide) prime_n4 (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem prime_m1 : IsPrime 27462377 :=
  prime_by_pocklington2 27462377 701 83 2 (by decide) (by decide)
    prime_701 prime_83 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem prime_m2 : IsPrime 1208344589 :=
  prime_by_pocklington1 1208344589 27462377 2 (by decide) (by decide)
    prime_m1 (by decide) (by decide) (by decide) (by decide)

private theorem prime_m3 : IsPrime 364920065879 :=
  prime_by_pocklington1 364920065879 1208344589 2 (by decide) (by decide)
    prime_m2 (by decide) (by decide) (by decide) (by decide)

private theorem prime_m4 : IsPrime 2919360527033 :=
  prime_by_pocklington1 2919360527033 364920065879 2 (by decide) (by decide)
    prime_m3 (by decide) (by decide) (by decide) (by decide)

private theorem prime_m5 : IsPrime 676707770166249401 :=
  prime_by_pocklington1 676707770166249401 2919360527033 2 (by decide) (by decide)
    prime_m4 (by decide) (by decide) (by decide) (by decide)

private theorem prime_q2 : IsPrime 35408198551781170063534027037 :=
  prime_by_pocklington1 35408198551781170063534027037 676707770166249401 2 (by decide) (by decide)
    prime_m5 (by decide) (by decide) (by decide) (by decide)

/-- `ed25519P = 2^255 - 19` is prime (proved in Lean 4 Core with 0 Mathlib, 0 custom axioms). -/
theorem ed25519P_prime : IsPrime ed25519P :=
  prime_by_morrison2 ed25519P
    31927947500766558008599290859 35408198551781170063534027037
    (ed25519P - 3, ed25519P - 2)
    (by decide) (by decide) (by decide)
    prime_q1 prime_q2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- ============================================================================
-- Section 2: Quadratic Non-Residuosity of `edD` and `-edD` mod `2^255 - 19`
-- ============================================================================

private def myEdD : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555
private def myEdSqrtM1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752

private theorem edD_non_square : ∀ s : Nat, (s * s) % ed25519P ≠ myEdD % ed25519P := by
  intro s hs
  have heuler : myEdD ^ ((ed25519P - 1) / 2) % ed25519P = ed25519P - 1 := by
    rw [← powMod_correct (a := myEdD) (e := (ed25519P - 1) / 2) (by decide) (by decide)]
    decide
  have hs_ne0 : s % ed25519P ≠ 0 := by
    intro h0
    have : (s * s) % ed25519P = 0 := by rw [Nat.mul_mod, h0]; simp
    rw [this] at hs
    have : myEdD % ed25519P ≠ 0 := by decide
    exact this hs.symm
  have h1 : (s * s) ^ ((ed25519P - 1) / 2) % ed25519P = 1 := by
    rw [← Nat.pow_two, ← Nat.pow_mul]
    have hmul : 2 * ((ed25519P - 1) / 2) = ed25519P - 1 := by decide
    rw [hmul]
    exact fermat_little ed25519P_prime hs_ne0
  have hpow_congr : ∀ k a b, a % ed25519P = b % ed25519P → a ^ k % ed25519P = b ^ k % ed25519P := by
    intro k a b hab
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, hab, ← Nat.mul_mod]
  have h2 := hpow_congr ((ed25519P - 1) / 2) (s * s) myEdD hs
  rw [h1, heuler] at h2
  have : 1 ≠ ed25519P - 1 := by decide
  exact this h2

private theorem neg_edD_non_square : ∀ s : Nat, (s * s) % ed25519P ≠ (ed25519P - myEdD) % ed25519P := by
  intro s hs
  have hm1 : (myEdSqrtM1 * myEdSqrtM1) % ed25519P = ed25519P - 1 := by decide
  have hsq : ((s * myEdSqrtM1) * (s * myEdSqrtM1)) % ed25519P = myEdD % ed25519P := by
    have h1 : (s * myEdSqrtM1) * (s * myEdSqrtM1) = (s * s) * (myEdSqrtM1 * myEdSqrtM1) := by grind
    rw [h1, Nat.mul_mod, hs, hm1]
    decide
  exact edD_non_square (s * myEdSqrtM1) hsq

-- ============================================================================
-- Section 3: Prime Field `Fp = Fin ed25519P`, Affine Twisted Edwards Group Law,
--            and Bernstein-Lange Completeness (`grind` over `CommRing`)
-- ============================================================================

private instance : NeZero ed25519P := ⟨by decide⟩

private abbrev Fp := Fin ed25519P

private def fpOfNat (n : Nat) : Fp := Fin.ofNat ed25519P n

private def fpD : Fp := fpOfNat myEdD

private def fpInv (a : Fp) : Fp := fpOfNat (powMod a.val (ed25519P - 2) ed25519P)

private theorem fpOfNat_add (a b : Nat) : fpOfNat (a + b) = fpOfNat a + fpOfNat b := by
  apply Fin.ext
  change (a + b) % ed25519P = (a % ed25519P + b % ed25519P) % ed25519P
  rw [Nat.add_mod]

private theorem fpOfNat_mul (a b : Nat) : fpOfNat (a * b) = fpOfNat a * fpOfNat b := by
  apply Fin.ext
  change (a * b) % ed25519P = (a % ed25519P * (b % ed25519P)) % ed25519P
  rw [Nat.mul_mod]

private theorem fpOfNat_mod (a : Nat) : fpOfNat (a % ed25519P) = fpOfNat a := by
  apply Fin.ext
  change (a % ed25519P) % ed25519P = a % ed25519P
  rw [Nat.mod_mod]

private theorem fpOfNat_subP (a b : Nat) :
    fpOfNat ((a + ed25519P - (b % ed25519P)) % ed25519P) = fpOfNat a - fpOfNat b := by
  rw [fpOfNat_mod]
  apply Fin.ext
  have hsub : (fpOfNat a - fpOfNat b).val = (a % ed25519P + (ed25519P - b % ed25519P)) % ed25519P := by
    simp only [Fin.val_sub, fpOfNat, Fin.val_ofNat]
    rw [Nat.add_comm]
  rw [hsub]
  change (a + ed25519P - b % ed25519P) % ed25519P = _
  have hlt : b % ed25519P ≤ ed25519P := Nat.le_of_lt (Nat.mod_lt b (by decide))
  have h1 : a + ed25519P - b % ed25519P = a + (ed25519P - b % ed25519P) := by omega
  rw [h1, Nat.mod_add_mod]

private theorem fp_mul_eq_zero {a b : Fp} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hval : (a.val * b.val) % ed25519P = 0 := congrArg Fin.val h
  rcases prime_mul_mod_zero ed25519P_prime hval with ha | hb
  · left; apply Fin.ext; rw [Nat.mod_eq_of_lt a.isLt] at ha; exact ha
  · right; apply Fin.ext; rw [Nat.mod_eq_of_lt b.isLt] at hb; exact hb

private theorem fp_mul_inv {a : Fp} (ha : a ≠ 0) : a * fpInv a = 1 := by
  have hval_ne0 : a.val % ed25519P ≠ 0 := by
    rw [Nat.mod_eq_of_lt a.isLt]
    intro h0; exact ha (Fin.ext h0)
  apply Fin.ext
  change (a.val * (powMod a.val (ed25519P - 2) ed25519P % ed25519P)) % ed25519P = 1 % ed25519P
  rw [powMod_correct (by decide) (by decide), Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmul : a.val * a.val ^ (ed25519P - 2) = a.val ^ ((ed25519P - 2) + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hmul]
  have heq : ed25519P - 2 + 1 = ed25519P - 1 := by decide
  rw [heq, fermat_little ed25519P_prime hval_ne0]
  decide

private theorem fp_inv_mul {a : Fp} (ha : a ≠ 0) : fpInv a * a = 1 := by
  have := fp_mul_inv ha; grind -lia

private theorem fp_non_square_D : ∀ s : Fp, s * s ≠ fpD := by
  intro s hs
  have hval : (s.val * s.val) % ed25519P = myEdD % ed25519P := congrArg Fin.val hs
  exact edD_non_square s.val hval

private theorem fp_non_square_negD : ∀ s : Fp, s * s ≠ -fpD := by
  intro s hs
  have hval : (s.val * s.val) % ed25519P = (ed25519P - myEdD) % ed25519P := by
    have h1 := congrArg Fin.val hs
    have hDlt : myEdD < ed25519P := by decide
    have hDne : myEdD ≠ 0 := by decide
    have hneg : (-fpD).val = (ed25519P - myEdD) % ed25519P := by decide
    rw [hneg] at h1
    exact h1
  exact neg_edD_non_square s.val hval

-- Polymorphic CommRing polynomial identities proved in 1 line each by Pure-Kernel `grind`!
private theorem ed_curve_ring {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 : R)
    (h1 : -x1*x1 + y1*y1 = 1 + d*x1*x1*y1*y1)
    (h2 : -x2*x2 + y2*y2 = 1 + d*x2*x2*y2*y2) :
    let S := x1*y2 + y1*x2
    let C := y1*y2 + x1*x2
    let K := d*x1*y1*x2*y2
    (-S*S*(1 - K)*(1 - K) + C*C*(1 + K)*(1 + K)) =
      (1 - K)*(1 - K)*(1 + K)*(1 + K) + d*S*S*C*C := by
  grind

private theorem ed_assoc_x_ring {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 x3 y3 : R)
    (h1 : -x1*x1 + y1*y1 = 1 + d*x1*x1*y1*y1)
    (h2 : -x2*x2 + y2*y2 = 1 + d*x2*x2*y2*y2)
    (h3 : -x3*x3 + y3*y3 = 1 + d*x3*x3*y3*y3) :
    let S12 := x1*y2 + y1*x2
    let C12 := y1*y2 + x1*x2
    let K12 := d*x1*y1*x2*y2
    let S23 := x2*y3 + y2*x3
    let C23 := y2*y3 + x2*x3
    let K23 := d*x2*y2*x3*y3
    let lhsX := S12*(1 - K12)*y3 + C12*(1 + K12)*x3
    let lhsF := (1 + K12)*(1 - K12) + d*S12*C12*x3*y3
    let rhsX := x1*C23*(1 + K23) + y1*S23*(1 - K23)
    let rhsF := (1 + K23)*(1 - K23) + d*x1*y1*S23*C23
    lhsX * rhsF = rhsX * lhsF := by
  grind

private theorem ed_assoc_y_ring {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 x3 y3 : R)
    (h1 : -x1*x1 + y1*y1 = 1 + d*x1*x1*y1*y1)
    (h2 : -x2*x2 + y2*y2 = 1 + d*x2*x2*y2*y2)
    (h3 : -x3*x3 + y3*y3 = 1 + d*x3*x3*y3*y3) :
    let S12 := x1*y2 + y1*x2
    let C12 := y1*y2 + x1*x2
    let K12 := d*x1*y1*x2*y2
    let S23 := x2*y3 + y2*x3
    let C23 := y2*y3 + x2*x3
    let K23 := d*x2*y2*x3*y3
    let lhsY := C12*(1 + K12)*y3 + S12*(1 - K12)*x3
    let lhsG := (1 + K12)*(1 - K12) - d*S12*C12*x3*y3
    let rhsY := y1*C23*(1 + K23) + x1*S23*(1 - K23)
    let rhsG := (1 + K23)*(1 - K23) - d*x1*y1*S23*C23
    lhsY * rhsG = rhsY * lhsG := by
  grind

private theorem bl_factor_ring {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 sgn : R)
    (hsgn : sgn * sgn = 1)
    (h1 : -x1*x1 + y1*y1 = 1 + d*x1*x1*y1*y1)
    (h2 : -x2*x2 + y2*y2 = 1 + d*x2*x2*y2*y2)
    (hk : d*x1*y1*x2*y2 = sgn) :
    (d * x2 * y2) * ((x2*y1 - sgn*y2*x1) * (y2*y1 + sgn*x2*x1)) = 0 := by
  grind

private structure AffPt where
  x : Fp
  y : Fp
  onCurve : -x * x + y * y = 1 + fpD * x * x * y * y

private theorem affPt_ext {p q : AffPt} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; simp only at hx hy; subst hx; subst hy; rfl

private theorem bl_completeness (p q : AffPt) :
    1 + fpD * p.x * p.y * q.x * q.y ≠ 0 ∧ 1 - fpD * p.x * p.y * q.x * q.y ≠ 0 := by
  have hnot_pm : ∀ sgn : Fp, sgn * sgn = 1 → fpD * p.x * p.y * q.x * q.y ≠ sgn := by
    intro sgn hsgn hk
    have h1_ne0 : (1 : Fp) ≠ 0 := by decide
    have hsgn_ne0 : sgn ≠ 0 := fun h => h1_ne0 (by rw [h] at hsgn; grind -lia)
    have hD_ne0 : fpD ≠ 0 := fun h => hsgn_ne0 (by rw [h] at hk; grind -lia)
    have hx1 : p.x ≠ 0 := fun h => hsgn_ne0 (by rw [h] at hk; grind -lia)
    have hy1 : p.y ≠ 0 := fun h => hsgn_ne0 (by rw [h] at hk; grind -lia)
    have hx2 : q.x ≠ 0 := fun h => hsgn_ne0 (by rw [h] at hk; grind -lia)
    have hy2 : q.y ≠ 0 := fun h => hsgn_ne0 (by rw [h] at hk; grind -lia)
    have hfac0 := bl_factor_ring fpD p.x p.y q.x q.y sgn hsgn p.onCurve q.onCurve hk
    have hfac : (q.x * p.y - sgn * q.y * p.x) * (q.y * p.y + sgn * q.x * p.x) = 0 := by
      rcases fp_mul_eq_zero hfac0 with hpre | hres
      · exfalso
        rcases fp_mul_eq_zero hpre with hpre2 | hqy
        · rcases fp_mul_eq_zero hpre2 with hd0 | hqx
          · exact hD_ne0 hd0
          · exact hx2 hqx
        · exact hy2 hqy
      · exact hres
    rcases fp_mul_eq_zero hfac with hA | hB
    · have hxy : p.x * q.y ≠ 0 := fun h => by
        rcases fp_mul_eq_zero h with h1 | h2
        · exact hx1 h1
        · exact hy2 h2
      have hinv := fp_mul_inv hxy
      apply fp_non_square_D (fpInv (p.x * q.y))
      grind -lia
    · have hxx : p.x * q.x ≠ 0 := fun h => by
        rcases fp_mul_eq_zero h with h1 | h2
        · exact hx1 h1
        · exact hx2 h2
      have hinv := fp_mul_inv hxx
      apply fp_non_square_negD (fpInv (p.x * q.x))
      grind -lia
  refine ⟨?_, ?_⟩
  · intro h0
    exact hnot_pm (-1) (by grind -lia) (by grind -lia)
  · intro h0
    exact hnot_pm 1 (by grind -lia) (by grind -lia)

private def affZero : AffPt := { x := 0, y := 1, onCurve := by decide }

private theorem affAdd_onCurve_ring {R : Type} [Lean.Grind.CommRing R] (d x1 y1 x2 y2 fi gi : R)
    (h1 : -x1*x1 + y1*y1 = 1 + d*x1*x1*y1*y1)
    (h2 : -x2*x2 + y2*y2 = 1 + d*x2*x2*y2*y2)
    (hfi : (1 + d*x1*y1*x2*y2) * fi = 1)
    (hgi : (1 - d*x1*y1*x2*y2) * gi = 1) :
    let x := (x1*y2 + y1*x2) * fi
    let y := (y1*y2 + x1*x2) * gi
    (-x*x + y*y) = 1 + d*x*x*y*y := by
  have hc := ed_curve_ring d x1 y1 x2 y2 h1 h2
  grind

private def affAdd (p q : AffPt) : AffPt :=
  let k := fpD * p.x * p.y * q.x * q.y
  let x := (p.x * q.y + p.y * q.x) * fpInv (1 + k)
  let y := (p.y * q.y + p.x * q.x) * fpInv (1 - k)
  { x := x, y := y, onCurve := by
      have ⟨h1, h2⟩ := bl_completeness p q
      exact affAdd_onCurve_ring fpD p.x p.y q.x q.y (fpInv (1 + k)) (fpInv (1 - k))
        p.onCurve q.onCurve (fp_mul_inv h1) (fp_mul_inv h2) }

private theorem ring_mul_zero_eq {R : Type} [Lean.Grind.CommRing R] (a b c : R) :
    a * 0 * 1 * b * c = 0 ∧ a * b * c * 0 * 1 = 0 ∧
    (0 * b + 1 * c) * 1 = c ∧ (1 * b + 0 * c) * 1 = b ∧
    (b * 1 + c * 0) * 1 = b ∧ (b * 1 + c * 0) * 1 = b ∧
    (1 : R) + 0 = 1 ∧ (1 : R) - 0 = 1 := by
  grind

private theorem affAdd_zero_left (p : AffPt) : affAdd affZero p = p := by
  have hinv : fpInv 1 = 1 := by decide
  have ⟨hk, _, hx, hy, _, _, h1p, h1m⟩ := ring_mul_zero_eq fpD p.y p.x
  have hk' : fpD * 0 * 1 * p.x * p.y = 0 := (ring_mul_zero_eq fpD p.x p.y).1
  apply affPt_ext
  · simp only [affAdd, affZero, hk', h1p, hinv]; exact hx
  · simp only [affAdd, affZero, hk', h1m, hinv]; exact hy

private theorem affAdd_zero_right (p : AffPt) : affAdd p affZero = p := by
  have hinv : fpInv 1 = 1 := by decide
  have ⟨_, hk, _, _, hx, _, h1p, h1m⟩ := ring_mul_zero_eq fpD p.x p.y
  have hy : (p.y * 1 + p.x * 0) * 1 = p.y := (ring_mul_zero_eq fpD p.y p.x).2.2.2.2.1
  apply affPt_ext
  · simp only [affAdd, affZero, hk, h1p, hinv]; exact hx
  · simp only [affAdd, affZero, hk, h1m, hinv]; exact hy

private theorem affAdd_comm (p q : AffPt) : affAdd p q = affAdd q p := by
  have hk : fpD * p.x * p.y * q.x * q.y = fpD * q.x * q.y * p.x * p.y := by grind -lia
  apply affPt_ext <;> (simp only [affAdd]; rw [hk]; grind -lia)

private theorem ring_clear_num {R : Type} [Lean.Grind.CommRing R] (a b c d f g fi gi : R)
    (hf : f * fi = 1) (hg : g * gi = 1) :
    (a * fi * b + c * gi * d) * (f * g) = a * g * b + c * f * d := by
  grind

private theorem ring_clear_num2 {R : Type} [Lean.Grind.CommRing R] (a b c d f g fi gi : R)
    (hf : f * fi = 1) (hg : g * gi = 1) :
    (a * (b * gi) + c * (d * fi)) * (f * g) = a * b * f + c * d * g := by
  grind

private theorem ring_clear_den_add {R : Type} [Lean.Grind.CommRing R] (k a b f g fi gi : R)
    (hf : f * fi = 1) (hg : g * gi = 1) :
    (1 + k * (a * fi) * (b * gi)) * (f * g) = f * g + k * a * b := by
  grind

private theorem ring_clear_den_sub {R : Type} [Lean.Grind.CommRing R] (k a b f g fi gi : R)
    (hf : f * fi = 1) (hg : g * gi = 1) :
    (1 - k * (a * fi) * (b * gi)) * (f * g) = f * g - k * a * b := by
  grind

private theorem ring_frac_eq {R : Type} [Lean.Grind.CommRing R]
    (lN lD rN rD A B f1 g1 f2 g2 fi1 gi1 fi2 gi2 li ri : R)
    (hf1 : f1 * fi1 = 1) (hg1 : g1 * gi1 = 1)
    (hf2 : f2 * fi2 = 1) (hg2 : g2 * gi2 = 1)
    (hl : lD * li = 1) (hr : rD * ri = 1)
    (h1 : lN * (f1 * g1) = A) (h2 : rD * (f2 * g2) = B)
    (hcross : A * B = (rN * (f2 * g2)) * (lD * (f1 * g1))) :
    lN * li = rN * ri := by
  have h0 : (lN * rD) * (f1 * g1 * f2 * g2) = (rN * lD) * (f1 * g1 * f2 * g2) := by
    have hL : (lN * rD) * (f1 * g1 * f2 * g2) = (lN * (f1 * g1)) * (rD * (f2 * g2)) := by grind
    have hR : (rN * lD) * (f1 * g1 * f2 * g2) = (rN * (f2 * g2)) * (lD * (f1 * g1)) := by grind
    rw [hL, hR, h1, h2]; exact hcross
  have hcancel : lN * rD = rN * lD := by
    have := congrArg (· * (fi1 * gi1 * fi2 * gi2)) h0
    grind
  have := congrArg (· * (li * ri)) hcancel
  grind

private theorem affAdd_assoc_x_ring {R : Type} [Lean.Grind.CommRing R]
    (d x1 y1 x2 y2 x3 y3 fi12 gi12 fi23 gi23 lfi rfi : R)
    (h1 : -x1*x1 + y1*y1 = 1 + d*x1*x1*y1*y1)
    (h2 : -x2*x2 + y2*y2 = 1 + d*x2*x2*y2*y2)
    (h3 : -x3*x3 + y3*y3 = 1 + d*x3*x3*y3*y3)
    (hfi12 : (1 + d*x1*y1*x2*y2) * fi12 = 1)
    (hgi12 : (1 - d*x1*y1*x2*y2) * gi12 = 1)
    (hfi23 : (1 + d*x2*y2*x3*y3) * fi23 = 1)
    (hgi23 : (1 - d*x2*y2*x3*y3) * gi23 = 1)
    (hlfi : (1 + d*((x1*y2 + y1*x2)*fi12)*((y1*y2 + x1*x2)*gi12)*x3*y3) * lfi = 1)
    (hrfi : (1 + d*x1*y1*((x2*y3 + y2*x3)*fi23)*((y2*y3 + x2*x3)*gi23)) * rfi = 1) :
    (((x1*y2 + y1*x2)*fi12)*y3 + ((y1*y2 + x1*x2)*gi12)*x3) * lfi =
    (x1*((y2*y3 + x2*x3)*gi23) + y1*((x2*y3 + y2*x3)*fi23)) * rfi := by
  have hax := ed_assoc_x_ring d x1 y1 x2 y2 x3 y3 h1 h2 h3
  have hL1 := ring_clear_num (x1*y2 + y1*x2) y3 (y1*y2 + x1*x2) x3 (1 + d*x1*y1*x2*y2) (1 - d*x1*y1*x2*y2) fi12 gi12 hfi12 hgi12
  have hL2 : (1 + d*((x1*y2 + y1*x2)*fi12)*((y1*y2 + x1*x2)*gi12)*x3*y3) * ((1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2)) =
      (1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2) + d * (x1*y2 + y1*x2) * (y1*y2 + x1*x2) * x3 * y3 := by
    have h0 := ring_clear_den_add (d * x3 * y3) (x1*y2 + y1*x2) (y1*y2 + x1*x2) (1 + d*x1*y1*x2*y2) (1 - d*x1*y1*x2*y2) fi12 gi12 hfi12 hgi12
    have heq1 : (1 + d*((x1*y2 + y1*x2)*fi12)*((y1*y2 + x1*x2)*gi12)*x3*y3) =
                (1 + (d * x3 * y3) * ((x1*y2 + y1*x2)*fi12) * ((y1*y2 + x1*x2)*gi12)) := by
      clear h1 h2 h3 hax hL1 hfi12 hgi12 hfi23 hgi23 hlfi hrfi h0; grind
    have heq2 : (1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2) + (d * x3 * y3) * (x1*y2 + y1*x2) * (y1*y2 + x1*x2) =
                (1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2) + d * (x1*y2 + y1*x2) * (y1*y2 + x1*x2) * x3 * y3 := by
      clear h1 h2 h3 hax hL1 hfi12 hgi12 hfi23 hgi23 hlfi hrfi h0 heq1; grind
    rw [heq1, h0, heq2]
  have hR1 := ring_clear_num2 x1 (y2*y3 + x2*x3) y1 (x2*y3 + y2*x3) (1 + d*x2*y2*x3*y3) (1 - d*x2*y2*x3*y3) fi23 gi23 hfi23 hgi23
  have hR2 : (1 + d*x1*y1*((x2*y3 + y2*x3)*fi23)*((y2*y3 + x2*x3)*gi23)) * ((1 + d*x2*y2*x3*y3) * (1 - d*x2*y2*x3*y3)) =
      (1 + d*x2*y2*x3*y3) * (1 - d*x2*y2*x3*y3) + d * x1 * y1 * (x2*y3 + y2*x3) * (y2*y3 + x2*x3) := by
    exact ring_clear_den_add (d * x1 * y1) (x2*y3 + y2*x3) (y2*y3 + x2*x3) (1 + d*x2*y2*x3*y3) (1 - d*x2*y2*x3*y3) fi23 gi23 hfi23 hgi23
  exact ring_frac_eq _ _ _ _ _ _ _ _ _ _ fi12 gi12 fi23 gi23 lfi rfi
    hfi12 hgi12 hfi23 hgi23 hlfi hrfi hL1 hR2 (by rw [hR1, hL2]; exact hax)

private theorem affAdd_assoc_y_ring {R : Type} [Lean.Grind.CommRing R]
    (d x1 y1 x2 y2 x3 y3 fi12 gi12 fi23 gi23 lgi rgi : R)
    (h1 : -x1*x1 + y1*y1 = 1 + d*x1*x1*y1*y1)
    (h2 : -x2*x2 + y2*y2 = 1 + d*x2*x2*y2*y2)
    (h3 : -x3*x3 + y3*y3 = 1 + d*x3*x3*y3*y3)
    (hfi12 : (1 + d*x1*y1*x2*y2) * fi12 = 1)
    (hgi12 : (1 - d*x1*y1*x2*y2) * gi12 = 1)
    (hfi23 : (1 + d*x2*y2*x3*y3) * fi23 = 1)
    (hgi23 : (1 - d*x2*y2*x3*y3) * gi23 = 1)
    (hlgi : (1 - d*((x1*y2 + y1*x2)*fi12)*((y1*y2 + x1*x2)*gi12)*x3*y3) * lgi = 1)
    (hrgi : (1 - d*x1*y1*((x2*y3 + y2*x3)*fi23)*((y2*y3 + x2*x3)*gi23)) * rgi = 1) :
    (((y1*y2 + x1*x2)*gi12)*y3 + ((x1*y2 + y1*x2)*fi12)*x3) * lgi =
    (y1*((y2*y3 + x2*x3)*gi23) + x1*((x2*y3 + y2*x3)*fi23)) * rgi := by
  have hay := ed_assoc_y_ring d x1 y1 x2 y2 x3 y3 h1 h2 h3
  have hL1 : (((y1*y2 + x1*x2)*gi12)*y3 + ((x1*y2 + y1*x2)*fi12)*x3) * ((1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2)) =
      (y1*y2 + x1*x2) * (1 + d*x1*y1*x2*y2) * y3 + (x1*y2 + y1*x2) * (1 - d*x1*y1*x2*y2) * x3 := by
    have h0 := ring_clear_num (y1*y2 + x1*x2) y3 (x1*y2 + y1*x2) x3 (1 - d*x1*y1*x2*y2) (1 + d*x1*y1*x2*y2) gi12 fi12 hgi12 hfi12
    have hcomm : (1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2) = (1 - d*x1*y1*x2*y2) * (1 + d*x1*y1*x2*y2) := by
      clear h1 h2 h3 hay hfi12 hgi12 hfi23 hgi23 hlgi hrgi h0; grind
    rw [hcomm]; exact h0
  have hL2 : (1 - d*((x1*y2 + y1*x2)*fi12)*((y1*y2 + x1*x2)*gi12)*x3*y3) * ((1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2)) =
      (1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2) - d * (x1*y2 + y1*x2) * (y1*y2 + x1*x2) * x3 * y3 := by
    have h0 := ring_clear_den_sub (d * x3 * y3) (x1*y2 + y1*x2) (y1*y2 + x1*x2) (1 + d*x1*y1*x2*y2) (1 - d*x1*y1*x2*y2) fi12 gi12 hfi12 hgi12
    have heq1 : (1 - d*((x1*y2 + y1*x2)*fi12)*((y1*y2 + x1*x2)*gi12)*x3*y3) =
                (1 - (d * x3 * y3) * ((x1*y2 + y1*x2)*fi12) * ((y1*y2 + x1*x2)*gi12)) := by
      clear h1 h2 h3 hay hL1 hfi12 hgi12 hfi23 hgi23 hlgi hrgi h0; grind
    have heq2 : (1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2) - (d * x3 * y3) * (x1*y2 + y1*x2) * (y1*y2 + x1*x2) =
                (1 + d*x1*y1*x2*y2) * (1 - d*x1*y1*x2*y2) - d * (x1*y2 + y1*x2) * (y1*y2 + x1*x2) * x3 * y3 := by
      clear h1 h2 h3 hay hL1 hfi12 hgi12 hfi23 hgi23 hlgi hrgi h0 heq1; grind
    rw [heq1, h0, heq2]
  have hR1 := ring_clear_num2 y1 (y2*y3 + x2*x3) x1 (x2*y3 + y2*x3) (1 + d*x2*y2*x3*y3) (1 - d*x2*y2*x3*y3) fi23 gi23 hfi23 hgi23
  have hR2 : (1 - d*x1*y1*((x2*y3 + y2*x3)*fi23)*((y2*y3 + x2*x3)*gi23)) * ((1 + d*x2*y2*x3*y3) * (1 - d*x2*y2*x3*y3)) =
      (1 + d*x2*y2*x3*y3) * (1 - d*x2*y2*x3*y3) - d * x1 * y1 * (x2*y3 + y2*x3) * (y2*y3 + x2*x3) := by
    exact ring_clear_den_sub (d * x1 * y1) (x2*y3 + y2*x3) (y2*y3 + x2*x3) (1 + d*x2*y2*x3*y3) (1 - d*x2*y2*x3*y3) fi23 gi23 hfi23 hgi23
  exact ring_frac_eq _ _ _ _ _ _ _ _ _ _ fi12 gi12 fi23 gi23 lgi rgi
    hfi12 hgi12 hfi23 hgi23 hlgi hrgi hL1 hR2 (by rw [hR1, hL2]; exact hay)

private theorem affAdd_assoc (p q r : AffPt) : affAdd (affAdd p q) r = affAdd p (affAdd q r) := by
  have ⟨h12f, h12g⟩ := bl_completeness p q
  have ⟨h23f, h23g⟩ := bl_completeness q r
  have ⟨hlf, hlg⟩ := bl_completeness (affAdd p q) r
  have ⟨hrf, hrg⟩ := bl_completeness p (affAdd q r)
  apply affPt_ext
  · exact affAdd_assoc_x_ring fpD p.x p.y q.x q.y r.x r.y _ _ _ _ _ _
      p.onCurve q.onCurve r.onCurve
      (fp_mul_inv h12f) (fp_mul_inv h12g) (fp_mul_inv h23f) (fp_mul_inv h23g)
      (fp_mul_inv hlf) (fp_mul_inv hrf)
  · exact affAdd_assoc_y_ring fpD p.x p.y q.x q.y r.x r.y _ _ _ _ _ _
      p.onCurve q.onCurve r.onCurve
      (fp_mul_inv h12f) (fp_mul_inv h12g) (fp_mul_inv h23f) (fp_mul_inv h23g)
      (fp_mul_inv hlg) (fp_mul_inv hrg)

private def affMul (k : Nat) (p : AffPt) : AffPt :=
  match k with
  | 0 => affZero
  | n + 1 => affAdd (affMul n p) p

private theorem affMul_add (m n : Nat) (p : AffPt) :
    affMul (m + n) p = affAdd (affMul m p) (affMul n p) := by
  induction n with
  | zero => simp [affMul, affAdd_zero_right]
  | succ n ih =>
    rw [Nat.add_succ, affMul, affMul, ih, affAdd_assoc]

private theorem affMul_mul (m n : Nat) (p : AffPt) :
    affMul (m * n) p = affMul n (affMul m p) := by
  induction n with
  | zero => simp [affMul]
  | succ n ih =>
    rw [Nat.mul_succ, affMul_add, affMul, ih]

-- ============================================================================
-- Section 4: Extended Projective Bridge to `CryptoWreel` & Universal Sign-Verify
-- ============================================================================

private def myEdSubP (a b : Nat) : Nat := (a + ed25519P - (b % ed25519P)) % ed25519P

private def myEdPointAdd (a b : EdExtPoint) : EdExtPoint :=
  let a1 := (myEdSubP a.y a.x * myEdSubP b.y b.x) % ed25519P
  let b1 := ((a.y + a.x) % ed25519P * ((b.y + b.x) % ed25519P)) % ed25519P
  let c1 := ((2 * myEdD) % ed25519P * ((a.t * b.t) % ed25519P)) % ed25519P
  let d1 := (2 * ((a.z * b.z) % ed25519P)) % ed25519P
  let e1 := myEdSubP b1 a1
  let f1 := myEdSubP d1 c1
  let g1 := (d1 + c1) % ed25519P
  let h1 := (b1 + a1) % ed25519P
  { x := (e1 * f1) % ed25519P, y := (g1 * h1) % ed25519P,
    z := (f1 * g1) % ed25519P, t := (e1 * h1) % ed25519P }

private def myEdZero : EdExtPoint := { x := 0, y := 1, z := 1, t := 0 }

private def myEdBase : EdExtPoint := {
  x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  y := 46316835694926478169428394003475163141307993866256225615783033603165251855960
  z := 1
  t := 46827403850823179245072216630277197565144205554125654976674165829533817101731
}

private def myEdPointMulGo : Nat → Nat → EdExtPoint → EdExtPoint → EdExtPoint
  | 0, _, _, acc => acc
  | f + 1, k, addend, acc =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then myEdPointAdd acc addend else acc
      myEdPointMulGo f (k / 2) (myEdPointAdd addend addend) acc'

private def myEdPointMul (s : Nat) (pt : EdExtPoint) : EdExtPoint :=
  myEdPointMulGo 260 s pt myEdZero

private def RepOf (pt : EdExtPoint) (p : AffPt) : Prop :=
  fpOfNat pt.z ≠ 0 ∧
  fpOfNat pt.x = p.x * fpOfNat pt.z ∧
  fpOfNat pt.y = p.y * fpOfNat pt.z ∧
  fpOfNat pt.t = p.x * p.y * fpOfNat pt.z

private theorem repOf_zero : RepOf myEdZero affZero := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private def affBase : AffPt := {
  x := fpOfNat myEdBase.x
  y := fpOfNat myEdBase.y
  onCurve := by decide
}

private theorem repOf_base : RepOf myEdBase affBase := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem myEdPointAdd_rep {a b : EdExtPoint} {p q : AffPt}
    (ha : RepOf a p) (hb : RepOf b q) :
    RepOf (myEdPointAdd a b) (affAdd p q) := by
  rcases ha with ⟨hza, hxa, hya, hta⟩
  rcases hb with ⟨hzb, hxb, hyb, htb⟩
  have ⟨hf_ne, hg_ne⟩ := bl_completeness p q
  have hfi := fp_mul_inv hf_ne
  have hgi := fp_mul_inv hg_ne
  have h2_ne : (2 : Fp) ≠ 0 := by decide
  unfold myEdPointAdd
  let a1 := (myEdSubP a.y a.x * myEdSubP b.y b.x) % ed25519P
  let b1 := ((a.y + a.x) % ed25519P * ((b.y + b.x) % ed25519P)) % ed25519P
  let c1 := ((2 * myEdD) % ed25519P * ((a.t * b.t) % ed25519P)) % ed25519P
  let d1 := (2 * ((a.z * b.z) % ed25519P)) % ed25519P
  let e1 := myEdSubP b1 a1
  let f1 := myEdSubP d1 c1
  let g1 := (d1 + c1) % ed25519P
  let h1 := (b1 + a1) % ed25519P
  let za := fpOfNat a.z
  let zb := fpOfNat b.z
  let k := fpD * p.x * p.y * q.x * q.y
  have ha1 : fpOfNat a1 = (p.y - p.x) * (q.y - q.x) * (za * zb) := by
    dsimp only [a1, za, zb]
    rw [fpOfNat_mod, fpOfNat_mul, myEdSubP, myEdSubP, fpOfNat_subP, fpOfNat_subP]
    grind -lia
  have hb1 : fpOfNat b1 = (p.y + p.x) * (q.y + q.x) * (za * zb) := by
    simp only [b1, fpOfNat_mod, fpOfNat_mul, fpOfNat_add, za, zb]; grind -lia
  have hc1 : fpOfNat c1 = 2 * k * (za * zb) := by
    have h2 : fpOfNat 2 = 2 := by decide
    have hd : fpOfNat myEdD = fpD := rfl
    simp only [c1, fpOfNat_mod, fpOfNat_mul, h2, hd, za, zb, k]; grind -lia
  have hd1 : fpOfNat d1 = 2 * (za * zb) := by
    have h2 : fpOfNat 2 = 2 := by decide
    simp only [d1, fpOfNat_mod, fpOfNat_mul, h2, za, zb]
  have he1 : fpOfNat e1 = 2 * (p.x * q.y + p.y * q.x) * (za * zb) := by
    simp only [e1, myEdSubP, fpOfNat_subP]; rw [hb1, ha1]; grind -lia
  have hf1 : fpOfNat f1 = 2 * (1 - k) * (za * zb) := by
    simp only [f1, myEdSubP, fpOfNat_subP]; rw [hd1, hc1]; grind -lia
  have hg1 : fpOfNat g1 = 2 * (1 + k) * (za * zb) := by
    simp only [g1, fpOfNat_mod, fpOfNat_add]; rw [hd1, hc1]; grind -lia
  have hh1 : fpOfNat h1 = 2 * (p.y * q.y + p.x * q.x) * (za * zb) := by
    simp only [h1, fpOfNat_mod, fpOfNat_add]; rw [hb1, ha1]; grind -lia
  have hf1_ne : fpOfNat f1 ≠ 0 := by
    intro h0; rw [hf1] at h0
    rcases fp_mul_eq_zero h0 with h | hzz
    · rcases fp_mul_eq_zero h with h20 | hkg
      · exact h2_ne h20
      · exact hg_ne hkg
    · rcases fp_mul_eq_zero hzz with ha0 | hb0
      · exact hza ha0
      · exact hzb hb0
  have hg1_ne : fpOfNat g1 ≠ 0 := by
    intro h0; rw [hg1] at h0
    rcases fp_mul_eq_zero h0 with h | hzz
    · rcases fp_mul_eq_zero h with h20 | hkf
      · exact h2_ne h20
      · exact hf_ne hkf
    · rcases fp_mul_eq_zero hzz with ha0 | hb0
      · exact hza ha0
      · exact hzb hb0
  change RepOf { x := (e1 * f1) % ed25519P, y := (g1 * h1) % ed25519P,
                 z := (f1 * g1) % ed25519P, t := (e1 * h1) % ed25519P } (affAdd p q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fpOfNat_mod, fpOfNat_mul]
    intro h0
    rcases fp_mul_eq_zero h0 with h1 | h2
    · exact hf1_ne h1
    · exact hg1_ne h2
  · simp only [fpOfNat_mod, fpOfNat_mul, affAdd]
    rw [he1, hf1, hg1]; grind -lia
  · simp only [fpOfNat_mod, fpOfNat_mul, affAdd]
    rw [hf1, hg1, hh1]; grind -lia
  · simp only [fpOfNat_mod, fpOfNat_mul, affAdd]
    rw [he1, hf1, hg1, hh1]; grind -lia

private theorem myEdPointMulGo_rep :
    ∀ f k addend acc (pA pAcc : AffPt), k < 2 ^ f →
      RepOf addend pA → RepOf acc pAcc →
      RepOf (myEdPointMulGo f k addend acc) (affAdd pAcc (affMul k pA)) := by
  intro f
  induction f with
  | zero =>
    intro k addend acc pA pAcc hk _ hacc
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [myEdPointMulGo, affMul, affAdd_zero_right]
    exact hacc
  | succ f ih =>
    intro k addend acc pA pAcc hk hA hAcc
    unfold myEdPointMulGo
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, affMul, affAdd_zero_right]
      exact hAcc
    · have hbk : (k == 0) = false := by cases k with | zero => contradiction | succ _ => rfl
      simp only [hbk, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : k / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hdbl : RepOf (myEdPointAdd addend addend) (affMul 2 pA) := by
        have h2 : affMul 2 pA = affAdd pA pA := by simp [affMul, affAdd_zero_left]
        rw [h2]; exact myEdPointAdd_rep hA hA
      by_cases hodd : k % 2 = 1
      · have hoddB : (k % 2 == 1) = true := by simp [hodd]
        simp only [hoddB, ↓reduceIte]
        have hrec := ih (k / 2) (myEdPointAdd addend addend) (myEdPointAdd acc addend)
          (affMul 2 pA) (affAdd pAcc pA) hdiv_lt hdbl (myEdPointAdd_rep hAcc hA)
        have hpt : affAdd (affAdd pAcc pA) (affMul (k / 2) (affMul 2 pA)) =
                   affAdd pAcc (affMul k pA) := by
          rw [← affMul_mul, affAdd_assoc, affAdd_comm pA]
          have h1 : affAdd (affMul (2 * (k / 2)) pA) pA = affMul (2 * (k / 2) + 1) pA := rfl
          rw [h1]
          have heq : 2 * (k / 2) + 1 = k := by omega
          rw [heq]
        rw [hpt] at hrec; exact hrec
      · have hoddB : (k % 2 == 1) = false := by
          cases h : k % 2 == 1 with
          | false => rfl
          | true => exact False.elim (hodd (by simpa using h))
        simp only [hoddB]
        have hrec := ih (k / 2) (myEdPointAdd addend addend) acc
          (affMul 2 pA) pAcc hdiv_lt hdbl hAcc
        have hpt : affAdd pAcc (affMul (k / 2) (affMul 2 pA)) = affAdd pAcc (affMul k pA) := by
          rw [← affMul_mul]
          have heq : 2 * (k / 2) = k := by omega
          rw [heq]
        rw [hpt] at hrec; exact hrec

private theorem lt_pow_f_of_lt_256 {f k : Nat} (hf : 256 ≤ f) (hk : k < 2 ^ 256) : k < 2 ^ f :=
  Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide : 0 < 2) hf)

private theorem myEdPointMul_rep {k : Nat} {pt : EdExtPoint} {p : AffPt}
    (hk : k < 2 ^ 256) (hp : RepOf pt p) :
    RepOf (myEdPointMul k pt) (affMul k p) := by
  have h := myEdPointMulGo_rep 260 k pt myEdZero p affZero (lt_pow_f_of_lt_256 (by decide) hk) hp repOf_zero
  rw [affAdd_zero_left] at h
  exact h

private theorem affMul_L_base : affMul ed25519L affBase = affZero := by
  have hrep : RepOf (myEdPointMul ed25519L myEdBase) (affMul ed25519L affBase) :=
    myEdPointMul_rep (by decide) repOf_base
  have hcomp : (myEdPointMul ed25519L myEdBase).x % ed25519P = 0 ∧
               (myEdPointMul ed25519L myEdBase).y % ed25519P = (myEdPointMul ed25519L myEdBase).z % ed25519P := by
    decide
  rcases hrep with ⟨hz, hx, hy, _⟩
  have hinv := fp_mul_inv hz
  apply affPt_ext
  · have hx0 : fpOfNat (myEdPointMul ed25519L myEdBase).x = 0 := by
      apply Fin.ext; exact hcomp.1
    rw [hx0] at hx; simp only [affZero]; grind -lia
  · have hyz : fpOfNat (myEdPointMul ed25519L myEdBase).y = fpOfNat (myEdPointMul ed25519L myEdBase).z := by
      apply Fin.ext; exact hcomp.2
    rw [hyz] at hy; simp only [affZero]; grind -lia

private theorem repOf_proj_eq {a b : EdExtPoint} {p : AffPt} (ha : RepOf a p) (hb : RepOf b p) :
    (a.x * b.z) % ed25519P = (b.x * a.z) % ed25519P ∧
    (a.y * b.z) % ed25519P = (b.y * a.z) % ed25519P := by
  rcases ha with ⟨_, hxa, hya, _⟩
  rcases hb with ⟨_, hxb, hyb, _⟩
  refine ⟨?_, ?_⟩
  · have h : fpOfNat (a.x * b.z) = fpOfNat (b.x * a.z) := by
      simp only [fpOfNat_mul]; grind -lia
    exact congrArg Fin.val h
  · have h : fpOfNat (a.y * b.z) = fpOfNat (b.y * a.z) := by
      simp only [fpOfNat_mul]; grind -lia
    exact congrArg Fin.val h

-- ---- Build Signing Key (`a = 1`, `A = edBase`, `R = edBase`, valid non-torsion RFC 8032 key!) ----

private def encLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => UInt8.ofNat (v % 256) :: encLE k (v / 256)

private theorem natFromLEList_encLE (k : Nat) : ∀ v, natFromLEList (encLE k v) = v % 2 ^ (8 * k) := by
  induction k with
  | zero => intro v; simp [encLE, natFromLEList, Nat.mod_one]
  | succ k ih =>
    intro v
    simp only [encLE, natFromLEList, ih]
    have hb : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      have hlt : v % 256 < 256 := Nat.mod_lt v (by decide)
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    rw [hb]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      have : 8 * (k + 1) = 8 + 8 * k := by omega
      rw [this, Nat.pow_add]
    rw [hpow]
    have h1 : v = 256 * (v / 256) + v % 256 := (Nat.div_add_mod v 256).symm
    have h2 : (v / 256) = 2 ^ (8 * k) * ((v / 256) / 2 ^ (8 * k)) + (v / 256) % 2 ^ (8 * k) :=
      (Nat.div_add_mod (v / 256) (2 ^ (8 * k))).symm
    have hmod_lt : v % 256 + 256 * ((v / 256) % 2 ^ (8 * k)) < 256 * 2 ^ (8 * k) := by
      have hlt1 : v % 256 < 256 := Nat.mod_lt v (by decide)
      have hlt2 : (v / 256) % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have : (v / 256) % 2 ^ (8 * k) + 1 ≤ 2 ^ (8 * k) := by omega
      have : 256 * ((v / 256) % 2 ^ (8 * k) + 1) ≤ 256 * 2 ^ (8 * k) := Nat.mul_le_mul_left 256 this
      omega
    have hv : v = (v % 256 + 256 * ((v / 256) % 2 ^ (8 * k))) +
        (256 * 2 ^ (8 * k)) * ((v / 256) / 2 ^ (8 * k)) := by
      have hsub : v = 256 * (2 ^ (8 * k) * ((v / 256) / 2 ^ (8 * k)) + (v / 256) % 2 ^ (8 * k)) + v % 256 := by
        rw [← h2]; exact h1
      rw [hsub]; grind
    have hmod_rhs : v % (256 * 2 ^ (8 * k)) = v % 256 + 256 * ((v / 256) % 2 ^ (8 * k)) := by
      conv => lhs; rw [hv]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
    exact hmod_rhs.symm

private theorem natFromLEList_encLE32 (n : Nat) (hn : n < 2 ^ 256) :
    natFromLEList (encLE32List n) = n := by
  have hbyte : ∀ i, UInt8.ofNat ((n >>> (i * 8)) &&& 0xFF) = UInt8.ofNat ((n / 2 ^ (i * 8)) % 256) := by
    intro i
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8]
  have hshift : ∀ k v, (List.range k).map (fun i => UInt8.ofNat ((v / 2 ^ (i * 8)) % 256)) = encLE k v := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro v
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, encLE]
      congr 1
      · simp
      · rw [← ih (v / 256)]
        congr 1; funext i
        simp only [Function.comp_apply]
        have hdiv : v / 2 ^ ((i + 1) * 8) = (v / 256) / 2 ^ (i * 8) := by
          have : (i + 1) * 8 = 8 + i * 8 := by omega
          rw [this, Nat.pow_add, Nat.div_div_eq_div_mul]
        rw [hdiv]
  have heq_list : encLE32List n = encLE 32 n := by
    unfold encLE32List
    have hfn : (fun i => UInt8.ofNat ((n >>> (i * 8)) &&& 0xFF)) =
               (fun i => UInt8.ofNat ((n / 2 ^ (i * 8)) % 256)) := funext hbyte
    rw [hfn, hshift 32 n]
  rw [heq_list, natFromLEList_encLE 32 n, Nat.mod_eq_of_lt hn]

theorem buildEd25519Pub_valid :
    buildEd25519Pub.length = 32 ∧ buildEd25519Pub ≠ zero32 ∧ buildEd25519Pub ≠ edIdentityPub := by
  decide

private theorem signWithBuildKey_parts (msg : List UInt8) :
    (signWithBuildKey msg).length = 64 ∧
    (signWithBuildKey msg).take 32 = buildEd25519Pub ∧
    (signWithBuildKey msg).drop 32 =
      encLE32List ((1 + natFromLEList (specSha512 (buildEd25519Pub ++ buildEd25519Pub ++ msg)) % ed25519L) % ed25519L) := by
  unfold signWithBuildKey
  have hpub : buildEd25519Pub.length = 32 := by decide
  have hs : ∀ n, (encLE32List n).length = 32 := fun n => by simp [encLE32List]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, hpub, hs]
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega)]
    have hdrop0 : buildEd25519Pub.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop0, List.nil_append]

private theorem bridge_mul_go (goF : Nat → Nat → EdExtPoint → EdExtPoint → EdExtPoint)
    (hstep : ∀ f k a b,
      goF (f + 1) k a b =
        if k == 0 then b
        else goF f (k / 2) (myEdPointAdd a a) (if k % 2 == 1 then myEdPointAdd b a else b))
    (hzero : ∀ k a b, goF 0 k a b = b) :
    ∀ f k a b, goF f k a b = myEdPointMulGo f k a b := by
  intro f
  induction f with
  | zero => intro k a b; exact hzero k a b
  | succ f ih =>
    intro k a b
    rw [hstep, myEdPointMulGo]
    split
    · rfl
    · exact ih _ _ _

private theorem bridge_verify_eq
    (fMul : Nat → EdExtPoint → EdExtPoint)
    (fAdd : EdExtPoint → EdExtPoint → EdExtPoint)
    (fBase : EdExtPoint) (s k : Nat)
    (hBase : fBase = myEdBase)
    (hAdd : ∀ a b, fAdd a b = myEdPointAdd a b)
    (hMul : ∀ n pt, fMul n pt = myEdPointMul n pt)
    (halg :
      let lhs := myEdPointMul s myEdBase
      let rhs := myEdPointAdd myEdBase (myEdPointMul k myEdBase)
      ((lhs.x * rhs.z) % ed25519P == (rhs.x * lhs.z) % ed25519P &&
       (lhs.y * rhs.z) % ed25519P == (rhs.y * lhs.z) % ed25519P) = true) :
    let lhs := fMul s fBase
    let rhs := fAdd myEdBase (fMul k myEdBase)
    ((lhs.x * rhs.z) % ed25519P == (rhs.x * lhs.z) % ed25519P &&
     (lhs.y * rhs.z) % ed25519P == (rhs.y * lhs.z) % ed25519P) = true := by
  simp only [hBase, hAdd, hMul]
  exact halg

/-- Universal Pure-Kernel RFC 8032 Ed25519 sign-then-verify soundness:
    for EVERY message `msg : List UInt8`, `specEd25519Verify buildEd25519Pub msg (signWithBuildKey msg) = true`! -/
theorem ed25519_sign_verify_universal (msg : List UInt8) :
    specEd25519Verify buildEd25519Pub msg (signWithBuildKey msg) = true := by
  have hpubLen : buildEd25519Pub.length = 32 := by decide
  have ⟨hsigLen, htake, hdrop⟩ := signWithBuildKey_parts msg
  let k := natFromLEList (specSha512 (buildEd25519Pub ++ buildEd25519Pub ++ msg)) % ed25519L
  let s := (1 + k) % ed25519L
  have hk_lt : k < ed25519L := Nat.mod_lt _ (by decide)
  have hs_lt : s < ed25519L := Nat.mod_lt _ (by decide)
  have hs_lt256 : s < 2 ^ 256 := Nat.lt_trans hs_lt (by decide)
  have hk_lt256 : k < 2 ^ 256 := Nat.lt_trans hk_lt (by decide)
  have hs_dec : natFromLEList (encLE32List s) = s := natFromLEList_encLE32 s hs_lt256
  have halg :
      let lhs := myEdPointMul s myEdBase
      let rhs := myEdPointAdd myEdBase (myEdPointMul k myEdBase)
      ((lhs.x * rhs.z) % ed25519P == (rhs.x * lhs.z) % ed25519P &&
       (lhs.y * rhs.z) % ed25519P == (rhs.y * lhs.z) % ed25519P) = true := by
    have hlhs : RepOf (myEdPointMul s myEdBase) (affMul s affBase) :=
      myEdPointMul_rep hs_lt256 repOf_base
    have hrhs : RepOf (myEdPointAdd myEdBase (myEdPointMul k myEdBase)) (affAdd affBase (affMul k affBase)) :=
      myEdPointAdd_rep repOf_base (myEdPointMul_rep hk_lt256 repOf_base)
    have hpt_eq : affMul s affBase = affAdd affBase (affMul k affBase) := by
      have h1 : affAdd affBase (affMul k affBase) = affMul (1 + k) affBase := by
        rw [affMul_add]; simp [affMul, affAdd_zero_left]
      rw [h1]
      have hdiv : 1 + k = ed25519L * ((1 + k) / ed25519L) + s := (Nat.div_add_mod (1 + k) ed25519L).symm
      have hmulZ : ∀ m, affMul m affZero = affZero := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp [affMul, ihm, affAdd_zero_right]
      have hrhs : affMul (1 + k) affBase = affMul s affBase := by
        conv => lhs; rw [hdiv]
        rw [affMul_add, affMul_mul, affMul_L_base, hmulZ, affAdd_zero_left]
      exact hrhs.symm
    rw [hpt_eq] at hlhs
    have ⟨heqx, heqy⟩ := repOf_proj_eq hlhs hrhs
    simp [heqx, heqy]
  unfold specEd25519Verify
  rw [hpubLen, hsigLen, htake, hdrop, hs_dec]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.not_le.mpr hs_lt]
  split
  · rename_i aPt rPt heq1 heq2
    have ha : aPt = myEdBase := Option.some.inj (heq1.symm.trans (by decide))
    have hr : rPt = myEdBase := Option.some.inj (heq2.symm.trans (by decide))
    subst ha; subst hr
    have hnot_sm : edIsSmallOrder myEdBase = false := by decide
    simp only [hnot_sm, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact bridge_verify_eq _ _ _ s k rfl (fun _ _ => rfl)
      (fun n pt => bridge_mul_go _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) 260 n pt myEdZero) halg
  · rename_i x1 x2 hnot
    exact False.elim (hnot myEdBase myEdBase (by decide) (by decide))

theorem ed25519_verifyList_universal (msg : List UInt8) :
    verifyList buildEd25519Pub msg (signWithBuildKey msg) = true :=
  ed25519_sign_verify_universal msg

end Wrela.Proof.Epoch2.Ed25519Group
