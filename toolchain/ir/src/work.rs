//! Work (GPU, language.md §18.11): the most work one call of a function can do, counted from its
//! code before the shader compiler's own optimizations, in units of about one 32-bit operation
//! on one invocation. A count is the same on every machine, so a build can check it
//! (`@budget(work: n)`); it is an upper bound to compare code by, not a time.
//!
//! The count walks the code as it would run, knowing only what the code makes constant: its
//! constants, `const` parameters folded into a pipeline, and the values computed from them. So
//! a branch on a constant counts the side it takes; a branch on anything else counts the costlier
//! side; and a loop counts each pass it makes until an exit it's sure of (a `for` over a constant
//! range, a `while` whose counter reaches a constant). A loop with no such exit within
//! [`MOST_PASSES`] passes is unbounded, and so is the work of what holds it.
//!
//! A `break` or `continue` on a condition the count doesn't know is a way out it follows too
//! ([`Exits`]): what's known after a loop is what every `break` of every pass agrees on (of an
//! integer, the most any leaves it), and on the next pass what the pass's end and each
//! `continue` agree on. A bound may be loose; it must never be low, since the host's step guard
//! trusts it. (Keeping only the side that went on once took the opening's cloud march, whose
//! inner loop may leave early, as leaving its outer loop on the first pass: 2,498 work for
//! 957,188.)
//!
//! Of a 32-bit integer it doesn't know, the count may still know the most it can be: a clamp
//! (`min(n, 64)`, `clamp(n, 0, 64)`), a mask (`n & 63`), a remainder by a constant (`n % 64`),
//! or what's made of those by addition, multiplication, division and shifts that can't wrap.
//! So a loop over a count read at run time is bounded by the clamp an author puts on it: `for i
//! in 0..min(count, 64)` makes at most 64 passes, as the count knows when `i` reaches 64.
//!
//! What each operation counts is [`cost`]'s table: arithmetic one a component, a division or a
//! transcendental four, a read of a storage buffer eight, a texture sample sixteen.

use crate::*;
use std::collections::HashMap;
use wrela_diag::Span;

/// The most passes a loop is followed for: past it, the loop's work is unbounded.
pub const MOST_PASSES: u32 = 1 << 12;

/// The most statements the count follows for one entry point (a guard on the count's own time):
/// past it, the work is unbounded.
pub const MOST_STEPS: u64 = 1 << 25;

/// Work units: arithmetic on one component.
pub const OP: u64 = 1;
/// A division or remainder, a square root or a transcendental, on one component.
pub const SLOW_OP: u64 = 4;
/// A read or a write of a storage buffer.
pub const MEMORY: u64 = 8;
/// A read or a write of workgroup memory.
pub const SHARED: u64 = 2;
/// A texture sample or gather.
pub const SAMPLE: u64 = 16;
/// A texel load or a storage texture's write.
pub const TEXEL: u64 = 8;
/// An atomic operation.
pub const ATOMIC: u64 = 16;

/// A function over its budget: where its `@budget` is, the budget, its work (`None`:
/// unbounded, at `unbounded`'s loop), and the calls that do the most of it.
#[derive(Clone, Debug, PartialEq)]
pub struct Breach {
    pub function: String,
    pub at: Span,
    pub budget: u64,
    pub work: Option<u64>,
    pub unbounded: Option<Span>,
    /// The functions it calls itself, by name, with their work, most first (at most three).
    pub biggest: Vec<(String, u64)>,
}

/// An entry point's work: `None` when unbounded, with the loop that's unbounded if one is.
#[derive(Clone, Debug, PartialEq)]
pub struct EntryWork {
    pub work: Option<u64>,
    pub unbounded: Option<Span>,
    /// Each function over its `@budget` in this module, once each (the largest call of it).
    pub breaches: Vec<Breach>,
}

/// The work of each entry point of module `m`, in its order, and the functions over their
/// budgets (once each). One count serves the module, so a function two entry points call is
/// followed once for each set of known arguments.
pub fn module_work(m: &Module) -> (Vec<EntryWork>, Vec<Breach>) {
    let (each, breaches, _) = count_entries(Counter::new(m, true));
    (each, breaches)
}

/// [`module_work`]'s entry points, and from the same count each loop's most work, all its passes
/// together, by its body's address (`as_ptr`): `None` for a loop with no bound on some way the
/// count followed. A loop the count never reached (behind a constant branch) isn't there, and
/// none is once the count gave up on an entry point (what it found after isn't the code's).
/// What fuel (`crate::fuel`) leaves uncounted.
pub fn work_and_loop_totals(m: &Module) -> (Vec<EntryWork>, HashMap<usize, Option<u64>>) {
    let mut c = Counter::new(m, true);
    c.totals = Some(HashMap::new());
    let (each, _, totals) = count_entries(c);
    (each, totals.unwrap_or_default())
}

/// Counts each entry point of `c`'s module in its order, starting each afresh: their work, the
/// functions over their budgets, and the loop totals if asked (none once any gave up).
fn count_entries(
    mut c: Counter<'_>,
) -> (Vec<EntryWork>, Vec<Breach>, Option<HashMap<usize, Option<u64>>>) {
    let mut out = Vec::new();
    let mut gave_up = false;
    let m = c.m;
    for e in &m.entry_points {
        (c.steps, c.gave_up) = (0, false);
        let r = c.call(e.function, &[]);
        gave_up |= c.gave_up;
        let work = if r.unbounded || c.gave_up { None } else { Some(r.work) };
        out.push(EntryWork { work, unbounded: r.loop_at, breaches: Vec::new() });
    }
    let totals = c.totals.filter(|_| !gave_up);
    (out, c.breaches, totals)
}

/// The work of entry point `f` of module `m`, and the functions over their budgets.
pub fn entry_work(m: &Module, f: FuncId) -> EntryWork {
    let mut c = Counter::new(m, true);
    let r = c.call(f, &[]);
    let work = if r.unbounded || c.gave_up { None } else { Some(r.work) };
    EntryWork { work, unbounded: r.loop_at, breaches: c.breaches }
}

/// The work of single expressions of a module's functions, knowing nothing of their values (a
/// call's is its function's, given nothing of its arguments). One count serves each call, so
/// a function called many times is followed once.
pub struct ExprWork<'a> {
    c: Counter<'a>,
}

impl<'a> ExprWork<'a> {
    pub fn new(m: &'a Module) -> ExprWork<'a> {
        ExprWork { c: Counter::new(m, false) }
    }

    /// The most work `e`, in `f`, can do: `None` when unbounded. It knows `f`'s constants (each
    /// value a `let` of a constant gives), as the count of a call does where it meets them, so an
    /// element read at a constant index is priced alike both ways.
    pub fn of(&mut self, f: &Function, e: &Expr) -> Option<u64> {
        let mut fr = Frame::new(f, Vec::new());
        visit::walk(&f.body, &mut |s| {
            if let Stmt::Let(v, Expr::Const(c)) = s {
                fr.vals.insert(*v, c.clone());
            }
        });
        (self.c.steps, self.c.gave_up) = (0, false);
        self.c.expr(&mut fr, &mut State::default(), e);
        (!fr.unbounded && !self.c.gave_up).then_some(fr.work)
    }
}

/// The most passes each loop of function `f` makes, by its body's address (`as_ptr`), knowing
/// nothing of `f`'s parameters: a loop missing ends after a number of passes the count can't
/// bound.
pub fn loop_passes(m: &Module, f: FuncId) -> HashMap<usize, u32> {
    let mut c = Counter::new(m, false);
    let args = vec![None; m.functions[f.0 as usize].params.len()];
    c.call(f, &args);
    if c.gave_up { HashMap::new() } else { c.passes }
}

/// What the work count proves of the run-time checks a shader is written with (language.md
/// §11.3), so a writer can leave out the ones it makes unneeded. Each holds on every way the
/// count follows, and the count follows every way the code can run (a bound may be loose, never
/// low), with what it knows of the most an integer can be ([`entry_work`]'s count, which the
/// host's step guard trusts). What a loop it can't bound computes is not proved, nor anything
/// once the count gives up.
#[derive(Clone, Debug, Default)]
pub struct Proofs {
    /// The loops, by their bodies' addresses, that end within [`MOST_PASSES`] passes every time
    /// they run: a loop the GPU's compiler can see ends needs no counter to make it.
    pub loops: std::collections::HashSet<usize>,
    /// The most each `u32` value used as an index can be, by its function's address and the
    /// value.
    pub index_most: HashMap<(usize, ValueId), u64>,
    /// The integer divisors, by their function's address and the value, that are a constant
    /// every time they're used, never 0, nor -1 of a signed division.
    pub divisors: std::collections::HashSet<(usize, ValueId)>,
}

impl Proofs {
    /// Whether index `i` in function `f` is always less than `len`.
    pub fn in_range(&self, f: &Function, i: ValueId, len: u32) -> bool {
        let key = (f as *const Function as usize, i);
        self.index_most.get(&key).is_some_and(|m| *m < u64::from(len))
    }

    /// Whether divisor `d` in function `f` is never 0 (nor -1 of a signed division).
    pub fn safe_divisor(&self, f: &Function, d: ValueId) -> bool {
        self.divisors.contains(&(f as *const Function as usize, d))
    }

    /// Whether the loop with body `body` always ends within [`MOST_PASSES`] passes.
    pub fn ends(&self, body: &[Stmt]) -> bool {
        self.loops.contains(&(body.as_ptr() as usize))
    }
}

/// [`Proofs`] of module `m`, followed from each entry point knowing nothing of its inputs.
///
/// If one entry point exceeds [`MOST_STEPS`], only that entry point and functions statically
/// reachable from it are excluded from proofs; independent entry points in a merged module
/// retain their sound loop, index, and divisor proofs.
pub fn proofs(m: &Module) -> Proofs {
    proofs_with_limit(m, MOST_STEPS)
}

fn proofs_with_limit(m: &Module, max_steps: u64) -> Proofs {
    let mut c = Counter::new(m, true);
    c.max_steps = max_steps;
    c.proof = Some(ProofLog::default());
    let mut gave_up_entries: Vec<FuncId> = Vec::new();
    for e in &m.entry_points {
        c.steps = 0;
        c.gave_up = false;
        if let Some(p) = c.proof.as_mut() {
            p.log.clear();
        }
        c.call(e.function, &[]);
        if c.gave_up {
            gave_up_entries.push(e.function);
        }
    }
    let log = c.proof.take().expect("the proof log");
    let mut tainted_fns: std::collections::HashSet<usize> = std::collections::HashSet::new();
    let mut tainted_loops: std::collections::HashSet<usize> = std::collections::HashSet::new();
    for entry in gave_up_entries {
        for f in visit::reachable(m, entry, &[]) {
            let func = &m.functions[f.index()];
            let f_ptr = func as *const Function as usize;
            if tainted_fns.insert(f_ptr) {
                visit::walk(&func.body, &mut |s| {
                    if let Stmt::Loop { body, .. } = s {
                        tainted_loops.insert(body.as_ptr() as usize);
                    }
                });
            }
        }
    }
    Proofs {
        loops: c
            .passes
            .keys()
            .filter(|b| !log.endless.contains(b) && !tainted_loops.contains(b))
            .copied()
            .collect(),
        index_most: log
            .index
            .into_iter()
            .filter_map(|(k, most)| (!tainted_fns.contains(&k.0)).then_some((k, most?)))
            .collect(),
        divisors: log
            .div
            .into_iter()
            .filter(|(k, ok)| *ok && !tainted_fns.contains(&k.0))
            .map(|(k, _)| k)
            .collect(),
    }
}

/// What a [`proofs`] count has found so far, and the order it found it in, so what a loop it
/// can't bound found can be taken back.
#[derive(Default)]
struct ProofLog {
    /// The most of each index (`None`: not known on some way).
    index: HashMap<(usize, ValueId), Option<u64>>,
    /// Whether each divisor was safe every time.
    div: HashMap<(usize, ValueId), bool>,
    /// What was recorded, in order: an index (`true`) or a divisor.
    log: Vec<(bool, (usize, ValueId))>,
    /// The loops found unbounded, by their bodies' addresses.
    endless: std::collections::HashSet<usize>,
}

impl ProofLog {
    fn index(&mut self, key: (usize, ValueId), most: Option<u64>) {
        let e = self.index.entry(key).or_insert(most);
        *e = match (*e, most) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };
        self.log.push((true, key));
    }

    fn divisor(&mut self, key: (usize, ValueId), ok: bool) {
        *self.div.entry(key).or_insert(ok) &= ok;
        self.log.push((false, key));
    }

    /// Takes back what was found since `from`: a loop the count couldn't bound computed it.
    fn unprove(&mut self, from: usize, body: usize) {
        for (index, key) in self.log.split_off(from) {
            if index {
                self.index.insert(key, None);
            } else {
                self.div.insert(key, false);
            }
        }
        self.endless.insert(body);
    }
}

#[derive(Clone, Debug)]
struct Called {
    work: u64,
    unbounded: bool,
    loop_at: Option<Span>,
    ret: Option<Const>,
}

/// Where the work of one invocation of `entry` goes, by function: each function's runs and the
/// work of its own statements in all of them (its runs' work less its calls'), most first. For
/// reading a kernel's cost (`WRELA_DUMP_IR=work`): the count is [`CallRuns`]', which follows
/// each call once for each set of known arguments; a loop it can't bound counts one pass.
pub fn work_by_function(m: &Module, entry: FuncId) -> Vec<(FuncId, u64, u64)> {
    let mut runs = CallRuns::new(m);
    let mut own: HashMap<FuncId, (u64, u64)> = HashMap::new();
    let mut seen: HashMap<CallKey, (u64, Vec<(FuncId, Known, u64, u64)>)> = HashMap::new();
    let mut stack: Vec<(FuncId, Known, u64)> = vec![(entry, Known::new(), 1)];
    while let Some((f, known, times)) = stack.pop() {
        let key = (f.0, known.clone());
        if !seen.contains_key(&key) {
            let total = runs.work_of(f, &known).unwrap_or(0);
            let (sites, _) = runs.of(f, &known);
            let mut callee_of: HashMap<usize, FuncId> = HashMap::new();
            crate::visit::walk(&m.functions[f.index()].body, &mut |st| {
                if let Some(e) = st.expr()
                    && let Some(g) = e.callee()
                {
                    callee_of.insert(e as *const Expr as usize, g);
                }
            });
            let mut calls = Vec::new();
            let mut called = 0u64;
            for (at, r) in sites {
                let Some(&g) = callee_of.get(&at) else { continue };
                called = called.saturating_add(r.work);
                for (k, n) in r.known {
                    if n > 0 {
                        calls.push((g, k, n, 0));
                    }
                }
            }
            seen.insert(key.clone(), (total.saturating_sub(called), calls));
        }
        let (self_work, calls) = seen[&key].clone();
        let e = own.entry(f).or_default();
        e.0 = e.0.saturating_add(times);
        e.1 = e.1.saturating_add(self_work.saturating_mul(times));
        for (g, k, n, _) in calls {
            stack.push((g, k, n.saturating_mul(times)));
        }
    }
    let mut out: Vec<(FuncId, u64, u64)> = own.into_iter().map(|(f, (t, w))| (f, t, w)).collect();
    out.sort_by(|a, b| b.2.cmp(&a.2));
    out
}

/// A call, by its function and what's known of its arguments.
type CallKey = (u32, Known);

/// What's known of a call's arguments: of each, a kind and a value. Only what control can
/// depend on is told apart: integers and `bool`s.
pub type Known = Vec<Option<(u8, u32)>>;

fn known_of(args: &[Option<Const>]) -> Known {
    args.iter()
        .map(|a| match a {
            Some(Const::Bool(b)) => Some((0, u32::from(*b))),
            Some(Const::I32(i)) => Some((1, *i as u32)),
            Some(Const::U32(u)) => Some((2, *u)),
            _ => None,
        })
        .collect()
}

fn consts_of(k: &Known) -> Vec<Option<Const>> {
    k.iter()
        .map(|a| match a {
            Some((0, b)) => Some(Const::Bool(*b != 0)),
            Some((1, i)) => Some(Const::I32(*i as i32)),
            Some((2, u)) => Some(Const::U32(*u)),
            _ => None,
        })
        .collect()
}

/// A call's runs in one call of the function it's in ([`CallRuns`]).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct SiteRuns {
    /// How many times it runs: each of its loops' passes (one, for a loop the count can't
    /// bound), every side of a branch the count doesn't know taken.
    pub times: u64,
    /// All those runs' work, each given what's known of its arguments then.
    pub work: u64,
    /// A run's work is unbounded, or the count gave up before it was sure of them all.
    pub unbounded: bool,
    /// What's known of its arguments, each way it differs between runs, with how many runs (a
    /// way may be left with none).
    pub known: Vec<(Known, u64)>,
}

/// What a [`CallRuns`] count has found so far: each call's runs, and each run's record (the
/// call, which of its `known`, how many runs, their work), so a loop the count can't bound can
/// take back all but a pass of what it added.
#[derive(Default)]
struct SiteLog {
    runs: HashMap<usize, SiteRuns>,
    log: Vec<(usize, u32, u64, u64)>,
    /// The loops found unbounded (by their bodies' addresses): met again, each runs one pass.
    endless: std::collections::HashSet<usize>,
}

impl SiteLog {
    fn record(&mut self, at: usize, known: Known, work: u64, unbounded: bool) {
        let r = self.runs.entry(at).or_default();
        r.times = r.times.saturating_add(1);
        r.work = r.work.saturating_add(work);
        r.unbounded |= unbounded;
        let k = match r.known.iter().position(|(j, _)| *j == known) {
            Some(k) => k,
            None => {
                r.known.push((known, 0));
                r.known.len() - 1
            }
        };
        r.known[k].1 += 1;
        self.log.push((at, k as u32, 1, work));
    }

    /// Scales the runs recorded since `from` down to one of the loop's `passes`: the count can't
    /// bound it. What was known of a call's arguments then is what all of those runs agree on.
    fn one_pass(&mut self, from: usize, passes: u64) {
        let tail = self.log.split_off(from);
        // (Each call: its runs, their work, and how many of them each way of `known` had.)
        type Added = (usize, u64, u64, Vec<(u32, u64)>);
        let mut each: Vec<Added> = Vec::new();
        for (at, k, n, w) in tail {
            let e = match each.iter().position(|e| e.0 == at) {
                Some(i) => &mut each[i],
                None => {
                    each.push((at, 0, 0, Vec::new()));
                    each.last_mut().expect("pushed")
                }
            };
            e.1 += n;
            e.2 = e.2.saturating_add(w);
            match e.3.iter_mut().find(|(j, _)| *j == k) {
                Some((_, m)) => *m += n,
                None => e.3.push((k, n)),
            }
        }
        let passes = passes.max(1);
        for (at, n, w, ks) in each {
            let r = self.runs.get_mut(&at).expect("a recorded call");
            let (n1, w1) = (n.div_ceil(passes), w.div_ceil(passes));
            r.times = r.times - n + n1;
            r.work = r.work - w + w1;
            let mut agreed: Option<Known> = None;
            for (k, m) in ks {
                let (known, count) = &mut r.known[k as usize];
                *count -= m;
                agreed = Some(match agreed {
                    None => known.clone(),
                    Some(a) => a
                        .iter()
                        .zip(known.iter())
                        .map(|(x, y)| if x == y { *x } else { None })
                        .collect(),
                });
            }
            let agreed = agreed.expect("a run");
            let k = match r.known.iter().position(|(j, _)| *j == agreed) {
                Some(k) => k,
                None => {
                    r.known.push((agreed, 0));
                    r.known.len() - 1
                }
            };
            r.known[k].1 += n1;
            self.log.push((at, k as u32, n1, w1));
        }
    }
}

/// The most statements a [`CallRuns`] follows in all (a guard on the count's own time): past
/// it, the calls of what's counted after are unbounded.
pub const MOST_CALL_RUN_STEPS: u64 = 1 << 26;

/// How each call in a function runs in one call of it, knowing what the count knows: its
/// constants, what's known of its arguments, and the values computed from them. One count
/// serves the calls it makes, so a function called many times is followed once for each set of
/// known arguments.
pub struct CallRuns<'a> {
    c: Counter<'a>,
    /// The statements followed so far, over every `of`.
    steps: u64,
}

impl<'a> CallRuns<'a> {
    pub fn new(m: &'a Module) -> CallRuns<'a> {
        CallRuns { c: Counter::new(m, false), steps: 0 }
    }

    /// The most work one call of `f` can do given `known` of its arguments (`None`: unbounded).
    pub fn work_of(&mut self, f: FuncId, known: &Known) -> Option<u64> {
        (self.c.steps, self.c.gave_up) = (0, false);
        let c = self.c.call(f, &consts_of(known));
        (!c.unbounded && !self.c.gave_up).then_some(c.work)
    }

    /// Each call in function `f`'s own body, by the call expression's address, with its runs
    /// in one call of `f` given `known` of its arguments, and whether the count was sure of them
    /// all. Sure, a call missing doesn't run; not (past [`MOST_STEPS`] in `f`, or
    /// [`MOST_CALL_RUN_STEPS`] in all), each found is unbounded and one missing may run.
    pub fn of(&mut self, f: FuncId, known: &Known) -> (HashMap<usize, SiteRuns>, bool) {
        if self.steps > MOST_CALL_RUN_STEPS {
            return (HashMap::new(), false);
        }
        let func = &self.c.m.functions[f.0 as usize];
        let mut args = consts_of(known);
        args.resize(func.params.len(), None);
        let mut fr = Frame::new(func, args);
        fr.sites = Some(SiteLog::default());
        (self.c.steps, self.c.gave_up) = (0, false);
        self.c.block(&mut fr, &mut State::default(), &func.body);
        self.steps = self.steps.saturating_add(self.c.steps);
        let mut runs = fr.sites.map(|s| s.runs).unwrap_or_default();
        let sure = !self.c.gave_up;
        if !sure {
            for r in runs.values_mut() {
                r.unbounded = true;
            }
        }
        (runs, sure)
    }
}

struct Counter<'a> {
    m: &'a Module,
    /// Whether the count uses what it knows of the most an integer can be (a clamp), and the
    /// parts of a value built of them, and follows a loop to an exit after its last pass: the
    /// work bound a host weighs a dispatch by (`module_work`, `entry_work`). The counts E0712
    /// and `wrela pipelines`' few-input calls take (`loop_passes`, `ExprWork`, `CallRuns`) don't,
    /// so their findings are as they were.
    bounds: bool,
    steps: u64,
    max_steps: u64,
    /// The count went past `max_steps` (default [`MOST_STEPS`]): what it found after is not the
    /// code's, so no function is reported over its budget from then on.
    gave_up: bool,
    memo: HashMap<CallKey, Called>,
    breaches: Vec<Breach>,
    /// The most passes each loop that ended made, by its body's address.
    passes: HashMap<usize, u32>,
    /// What the count proves of the run-time checks ([`proofs`]), when it's asked.
    proof: Option<ProofLog>,
    /// Each loop's most work in all its passes, by its body's address, `None` once a way
    /// through it had no bound ([`work_and_loop_totals`]), when it's asked.
    totals: Option<HashMap<usize, Option<u64>>>,
}

impl<'a> Counter<'a> {
    /// A count of module `m` with nothing found yet, asked for nothing past the work.
    fn new(m: &'a Module, bounds: bool) -> Counter<'a> {
        Counter {
            m,
            bounds,
            steps: 0,
            max_steps: MOST_STEPS,
            gave_up: false,
            memo: HashMap::new(),
            breaches: Vec::new(),
            passes: HashMap::new(),
            proof: None,
            totals: None,
        }
    }
}

/// How a block ended: `Normal` when some way through it goes on past it (the state is what's
/// known on those ways), otherwise how every way left it (`Leaves`: not all the same way). A
/// way that leaves by `break` or `continue` leaves its state with its loop ([`Exits`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Flow {
    Normal,
    Break,
    Continue,
    Return,
    Leaves,
}

#[derive(Clone, Debug, Default)]
struct State {
    /// Locals whose whole value is known.
    locals: HashMap<LocalId, Const>,
    /// Integer locals whose value isn't known, with the most each can be.
    most: HashMap<LocalId, i64>,
    /// Locals that hold a value built of parts (a constant table), by that value.
    built: HashMap<LocalId, ValueId>,
    /// `bool` locals whose whole value is a value not known, by that value: on each side of an
    /// `if` on it (or on its negation), they are known. `a && b` is `r = a; if a { r = b }`,
    /// so where `b` is known false, `r` is false on both sides.
    copies: HashMap<LocalId, ValueId>,
}

impl State {
    /// The most integer local `l` can be here: its value, or what's known of its most.
    fn bound(&self, l: &LocalId) -> Option<i64> {
        self.locals.get(l).and_then(int_of).or_else(|| self.most.get(l).copied())
    }

    /// What's known on either of two ways: a value both agree on, and of an integer the most
    /// either way can make it (a value one way and another the other is at most the larger).
    fn join(&mut self, other: &State) {
        let mut most = HashMap::new();
        for (l, c) in &self.locals {
            if other.locals.get(l) != Some(c)
                && let (Some(a), Some(b)) = (int_of(c), other.bound(l))
            {
                most.insert(*l, a.max(b));
            }
        }
        for (l, m) in &self.most {
            if let Some(b) = other.bound(l) {
                most.insert(*l, (*m).max(b));
            }
        }
        self.locals.retain(|l, c| other.locals.get(l) == Some(c));
        self.built.retain(|l, v| other.built.get(l) == Some(v));
        self.copies.retain(|l, v| other.copies.get(l) == Some(v));
        self.most = most;
    }

    /// Forgets what a loop the count couldn't follow to its end may have changed since `entry`
    /// (what it knew when the loop began): only what's the same as then is still sure.
    fn keep_unchanged(&mut self, entry: &State) {
        self.locals.retain(|l, c| entry.locals.get(l) == Some(c));
        self.most.retain(|l, m| entry.most.get(l) == Some(m));
        self.built.retain(|l, v| entry.built.get(l) == Some(v));
        self.copies.retain(|l, v| entry.copies.get(l) == Some(v));
    }

    /// What's known on the side of an `if` on `cond` where it is `holds`: each `bool` local
    /// that is `cond` (or its negation, `nots`) is that.
    fn on_side(&mut self, cond: ValueId, holds: bool, nots: &HashMap<ValueId, ValueId>) {
        let neg = nots.get(&cond).copied();
        let mut known = Vec::new();
        for (l, v) in &self.copies {
            if *v == cond {
                known.push((*l, holds));
            } else if Some(*v) == neg {
                known.push((*l, !holds));
            }
        }
        for (l, b) in known {
            self.locals.insert(l, Const::Bool(b));
            self.copies.remove(&l);
        }
    }
}

/// The ways out of a loop the count is following: what's known where each `break` left it
/// (all passes), and where each `continue` left the pass being followed.
#[derive(Default)]
struct Exits {
    breaks: Option<State>,
    continues: Option<State>,
    break_vals: Option<Vec<Option<Const>>>,
    cont_vals: Option<Vec<Option<Const>>>,
}

fn join_consts(slot: &mut Option<Vec<Option<Const>>>, vals: &[Option<Const>]) {
    match slot {
        Some(prev) => {
            for (p, v) in prev.iter_mut().zip(vals.iter()) {
                if p.as_ref() != v.as_ref() {
                    *p = None;
                }
            }
        }
        None => *slot = Some(vals.to_vec()),
    }
}

fn bind_ssa_results(fr: &mut Frame, dsts: &[ValueId], vals: Option<&[Option<Const>]>) {
    for (k, &dst) in dsts.iter().enumerate() {
        match vals.and_then(|vs| vs.get(k)).and_then(|c| c.clone()) {
            Some(c) => {
                fr.vals.insert(dst, c);
            }
            None => {
                fr.vals.remove(&dst);
            }
        }
        fr.most.remove(&dst);
    }
}

fn join_into(slot: &mut Option<State>, st: &State) {
    match slot {
        Some(s) => s.join(st),
        None => *slot = Some(st.clone()),
    }
}

struct Frame<'f> {
    f: &'f Function,
    args: Vec<Option<Const>>,
    vals: HashMap<ValueId, Const>,
    /// Integer values not known, with the most each can be ([`most_of`]).
    most: HashMap<ValueId, i64>,
    /// Values built of parts (a constant table's elements, a vector's components): an element
    /// read at a known place is its part.
    parts: HashMap<ValueId, Vec<ValueId>>,
    /// Values that are the negation of another (`!x`), by `x`.
    nots: HashMap<ValueId, ValueId>,
    work: u64,
    unbounded: bool,
    loop_at: Option<Span>,
    here: Option<Span>,
    /// What each sure return gave: `Some(None)` once two differ or one isn't known.
    ret: Option<Option<Const>>,
    /// Work of each function it calls itself.
    calls: HashMap<u32, u64>,
    /// Each call in its own body, by the call's address, and its runs ([`CallRuns`] only).
    sites: Option<SiteLog>,
    /// The loops being followed, innermost last, and the ways out of each found so far.
    exits: Vec<Exits>,
    /// Values yielded by the last `Stmt::Yield` executed in the current region.
    yielded: Option<Vec<Option<Const>>>,
    /// The most work any way through the function that has already returned did: a side of an
    /// `if` that returns ends its way there, so the code after the `if` is counted only on the
    /// sides that go on, and the call's work is the most of every way.
    left: u64,
    /// The most work at a `break` of the loop being followed, on a way that leaves it from a
    /// branch whose other side goes on: charged once, where the loop ends, not on each pass.
    broke: u64,
}

impl<'f> Frame<'f> {
    /// A frame for a call of `f` given `args`, with nothing counted or known yet.
    fn new(f: &'f Function, args: Vec<Option<Const>>) -> Frame<'f> {
        Frame {
            f,
            args,
            vals: HashMap::new(),
            most: HashMap::new(),
            parts: HashMap::new(),
            nots: HashMap::new(),
            work: 0,
            unbounded: false,
            loop_at: None,
            here: None,
            ret: None,
            calls: HashMap::new(),
            sites: None,
            exits: Vec::new(),
            yielded: None,
            left: 0,
            broke: 0,
        }
    }
}

impl<'a> Counter<'a> {
    fn call(&mut self, id: FuncId, args: &[Option<Const>]) -> Called {
        let key = (id.0, known_of(args));
        let args = consts_of(&key.1);
        if let Some(c) = self.memo.get(&key) {
            return c.clone();
        }
        let f = &self.m.functions[id.0 as usize];
        let mut fr = Frame::new(f, args);
        let mut st = State::default();
        self.block(&mut fr, &mut st, &f.body);
        let called = Called {
            work: fr.work.max(fr.left),
            unbounded: fr.unbounded,
            loop_at: fr.loop_at,
            ret: fr.ret.flatten(),
        };
        if let Some(Budget { work: Some(budget), at, .. }) = f.budget
            && !self.gave_up
        {
            let over = called.unbounded || called.work > budget;
            if over {
                let mut biggest: Vec<(String, u64)> = fr
                    .calls
                    .into_iter()
                    .map(|(c, w)| (self.m.functions[c as usize].name.clone(), w))
                    .collect();
                biggest.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
                biggest.truncate(3);
                let b = Breach {
                    function: f.name.clone(),
                    at,
                    budget,
                    work: (!called.unbounded).then_some(called.work),
                    unbounded: called.loop_at,
                    biggest,
                };
                match self.breaches.iter_mut().find(|x| x.at == at) {
                    Some(x) => {
                        if b.work.is_none() || x.work.is_some_and(|w| b.work.is_some_and(|v| v > w))
                        {
                            *x = b;
                        }
                    }
                    None => self.breaches.push(b),
                }
            }
        }
        if !self.gave_up {
            self.memo.insert(key, called.clone());
        }
        called
    }

    fn block(&mut self, fr: &mut Frame, st: &mut State, b: &[Stmt]) -> Flow {
        for s in b {
            self.steps += 1;
            if self.steps > self.max_steps {
                self.gave_up = true;
                fr.unbounded = true;
                return Flow::Return;
            }
            match self.stmt(fr, st, s) {
                Flow::Normal => {}
                other => return other,
            }
        }
        Flow::Normal
    }

    fn stmt(&mut self, fr: &mut Frame, st: &mut State, s: &Stmt) -> Flow {
        match s {
            Stmt::At(span) => fr.here = Some(*span),
            Stmt::Let(v, e) => {
                // A value a loop's pass defines again forgets what an earlier pass gave it.
                // (A local that held its earlier pass's value holds no parts of this one's.)
                st.built.retain(|_, x| x != v);
                st.copies.retain(|_, x| x != v);
                match e {
                    Expr::Construct(_, parts) if self.bounds => fr.parts.insert(*v, parts.clone()),
                    _ => fr.parts.remove(v),
                };
                match e {
                    Expr::Unary(UnOp::Not, x) => fr.nots.insert(*v, *x),
                    _ => fr.nots.remove(v),
                };
                match self.expr(fr, st, e) {
                    Some(c) => {
                        fr.most.remove(v);
                        fr.vals.insert(*v, c)
                    }
                    None => {
                        let most =
                            if self.bounds { most_of(&self.m.types, fr, st, *v, e) } else { None };
                        match most {
                            Some(m) => fr.most.insert(*v, m),
                            None => fr.most.remove(v),
                        };
                        fr.vals.remove(v)
                    }
                };
            }
            Stmt::Eval(e) => {
                self.expr(fr, st, e);
            }
            Stmt::Store(p, v) => {
                self.prove_place(fr, p);
                fr.work = fr.work.saturating_add(self.place_cost(fr, p, true));
                match (p.root.clone(), p.path.is_empty()) {
                    (PlaceRoot::Local(l), true) => {
                        match fr.vals.get(v) {
                            Some(c) => {
                                st.locals.insert(l, c.clone());
                                st.copies.remove(&l);
                            }
                            None => {
                                st.locals.remove(&l);
                                let boolean = matches!(
                                    self.m.types.get(fr.f.value_ty(*v)),
                                    TypeDef::Scalar(Scalar::Bool)
                                );
                                match boolean {
                                    true => st.copies.insert(l, *v),
                                    false => st.copies.remove(&l),
                                };
                            }
                        }
                        match fr.most.get(v) {
                            Some(m) => st.most.insert(l, *m),
                            None => st.most.remove(&l),
                        };
                        match fr.parts.contains_key(v) {
                            true => st.built.insert(l, *v),
                            false => st.built.remove(&l),
                        };
                    }
                    (PlaceRoot::Local(l), false) => {
                        st.locals.remove(&l);
                        st.most.remove(&l);
                        st.built.remove(&l);
                        st.copies.remove(&l);
                    }
                    _ => {}
                }
            }
            Stmt::If { cond, then, else_, results } => {
                fr.work = fr.work.saturating_add(OP);
                match fr.vals.get(cond) {
                    Some(Const::Bool(true)) => {
                        fr.yielded = None;
                        let fl = self.block(fr, st, then);
                        let y = fr.yielded.take();
                        if !results.is_empty() {
                            bind_ssa_results(fr, results, y.as_deref());
                        }
                        return fl;
                    }
                    Some(Const::Bool(false)) => {
                        fr.yielded = None;
                        let fl = self.block(fr, st, else_);
                        let y = fr.yielded.take();
                        if !results.is_empty() {
                            bind_ssa_results(fr, results, y.as_deref());
                        }
                        return fl;
                    }
                    _ => return self.both(fr, st, *cond, then, else_, results),
                }
            }
            Stmt::Loop { iter_args, body, continuing, results } => {
                return self.lp(fr, st, iter_args, body, continuing, results);
            }
            Stmt::Break(vs) => {
                let bvals: Vec<Option<Const>> =
                    vs.iter().map(|v| fr.vals.get(v).cloned()).collect();
                if let Some(x) = fr.exits.last_mut() {
                    join_into(&mut x.breaks, st);
                    if !bvals.is_empty() {
                        join_consts(&mut x.break_vals, &bvals);
                    }
                }
                return Flow::Break;
            }
            Stmt::Continue(vs) => {
                let cvals: Vec<Option<Const>> =
                    vs.iter().map(|v| fr.vals.get(v).cloned()).collect();
                if let Some(x) = fr.exits.last_mut() {
                    join_into(&mut x.continues, st);
                    if !cvals.is_empty() {
                        join_consts(&mut x.cont_vals, &cvals);
                    }
                }
                return Flow::Continue;
            }
            Stmt::Return(v) => {
                let c = v.and_then(|v| fr.vals.get(&v).cloned());
                fr.ret = Some(match fr.ret.take() {
                    None => c,
                    Some(prev) => prev.filter(|p| Some(p) == c.as_ref()),
                });
                return Flow::Return;
            }
            Stmt::Yield(vs) => {
                fr.yielded = Some(vs.iter().map(|v| fr.vals.get(v).cloned()).collect());
            }
            Stmt::Trap => return Flow::Return,
        }
        Flow::Normal
    }

    /// An `if` on a condition the count doesn't know: the costlier side's work, and what's
    /// known after it on the sides that go on. A side that leaves by `break` or `continue` left
    /// what it knew with its loop, which joins it with the loop's other ways out.
    fn both(
        &mut self,
        fr: &mut Frame,
        st: &mut State,
        cond: ValueId,
        then: &[Stmt],
        else_: &[Stmt],
        results: &[ValueId],
    ) -> Flow {
        let start = fr.work;
        let mut a = st.clone();
        a.on_side(cond, true, &fr.nots);
        fr.yielded = None;
        let fa = self.block(fr, &mut a, then);
        let ya = fr.yielded.take();
        let wa = fr.work - start;
        fr.work = start;
        let mut b = st.clone();
        b.on_side(cond, false, &fr.nots);
        fr.yielded = None;
        let fb = self.block(fr, &mut b, else_);
        let yb = fr.yielded.take();
        let wb = fr.work - start;
        fr.work = start.saturating_add(wa.max(wb));
        if !results.is_empty() {
            match (fa, fb) {
                (Flow::Normal, Flow::Normal) => {
                    let mut joined = ya;
                    if let Some(y2) = yb {
                        join_consts(&mut joined, &y2);
                    } else {
                        joined = None;
                    }
                    bind_ssa_results(fr, results, joined.as_deref());
                }
                (Flow::Normal, _) => bind_ssa_results(fr, results, ya.as_deref()),
                (_, Flow::Normal) => bind_ssa_results(fr, results, yb.as_deref()),
                _ => bind_ssa_results(fr, results, None),
            }
        }
        match (fa, fb) {
            // One side returns: its way ends with its own work, and only the other's goes on.
            (Flow::Normal, Flow::Return) => {
                fr.left = fr.left.max(start.saturating_add(wb));
                fr.work = start.saturating_add(wa);
                *st = a;
                Flow::Normal
            }
            (Flow::Return, Flow::Normal) => {
                fr.left = fr.left.max(start.saturating_add(wa));
                fr.work = start.saturating_add(wb);
                *st = b;
                Flow::Normal
            }
            // One side leaves the loop: its way ends the loop with its own work (charged once,
            // where the loop ends), and only the other's goes on to the next pass.
            (Flow::Normal, Flow::Break) => {
                fr.broke = fr.broke.max(start.saturating_add(wb));
                fr.work = start.saturating_add(wa);
                *st = a;
                Flow::Normal
            }
            (Flow::Break, Flow::Normal) => {
                fr.broke = fr.broke.max(start.saturating_add(wa));
                fr.work = start.saturating_add(wb);
                *st = b;
                Flow::Normal
            }
            (x, y) if x == y => {
                a.join(&b);
                *st = a;
                x
            }
            (Flow::Normal, _) => {
                *st = a;
                Flow::Normal
            }
            (_, Flow::Normal) => {
                *st = b;
                Flow::Normal
            }
            // Each side leaves, differently: what follows doesn't run.
            _ => {
                a.join(&b);
                *st = a;
                Flow::Leaves
            }
        }
    }

    fn lp(
        &mut self,
        fr: &mut Frame,
        st: &mut State,
        iter_args: &[(ValueId, ValueId)],
        body: &[Stmt],
        continuing: &[Stmt],
        results: &[ValueId],
    ) -> Flow {
        let at = fr.here;
        let mut passes = 0u32;
        // Bind initial Structured SSA `iter_args` values before pass 0.
        for &(init, param) in iter_args {
            match fr.vals.get(&init).cloned() {
                Some(c) => {
                    fr.vals.insert(param, c);
                }
                None => {
                    fr.vals.remove(&param);
                }
            }
            match fr.most.get(&init).copied() {
                Some(m) => {
                    fr.most.insert(param, m);
                }
                None => {
                    fr.most.remove(&param);
                }
            }
        }
        // (Counting its calls' runs, a loop goes on past an unbounded call in it: its passes
        // are still sure. Unbounded itself, each call in it counts one pass, and met again, it
        // runs one.)
        let mark = fr.sites.as_ref().map(|s| s.log.len());
        let body_at = body.as_ptr() as usize;
        let endless = fr.sites.as_ref().is_some_and(|s| s.endless.contains(&body_at));
        let proof_mark = self.proof.as_ref().map(|p| p.log.len());
        let mut ran = 0u64;
        let work_at = fr.work;
        // The ways that return inside the loop, apart from those before it: a pass that returns
        // through costlier code than the passes that go on is part of the loop's total.
        let left_at = std::mem::take(&mut fr.left);
        let broke_at = std::mem::take(&mut fr.broke);
        // (Each pass is followed knowing what's sure on every way into it, so its work is the
        // most any of them does; the loop ends when no way goes on to another pass, and what's
        // known after it is what every `break` that left it knew, from every pass.)
        let entry = st.clone();
        fr.exits.push(Exits::default());
        loop {
            // (Its exit is looked for once more after its last pass: a loop of `MOST_PASSES`
            // passes is bounded.)
            let most = if self.bounds { MOST_PASSES + 1 } else { MOST_PASSES };
            let done = if mark.is_some() {
                passes >= most || (endless && passes >= 1)
            } else {
                passes >= most || fr.unbounded
            };
            if done {
                fr.unbounded = true;
                if let Some(t) = self.totals.as_mut() {
                    t.insert(body_at, None);
                }
                if let (Some(p), Some(mark)) = (self.proof.as_mut(), proof_mark) {
                    p.unprove(mark, body_at);
                }
                if fr.loop_at.is_none() {
                    fr.loop_at = at;
                }
                if let (Some(sites), Some(mark)) = (fr.sites.as_mut(), mark)
                    && !endless
                {
                    sites.one_pass(mark, ran);
                    sites.endless.insert(body_at);
                }
                // Not followed to its end: only what no pass followed changed is still known.
                let exits = fr.exits.pop().expect("this loop's exits");
                if !results.is_empty() {
                    bind_ssa_results(fr, results, exits.break_vals.as_deref());
                }
                if let Some(b) = &exits.breaks {
                    st.join(b);
                }
                st.keep_unchanged(&entry);
                fr.left = fr.left.max(left_at);
                fr.work = fr.work.max(fr.broke);
                fr.broke = broke_at;
                return Flow::Normal;
            }
            passes += 1;
            ran += 1;
            let before = st.locals.clone();
            let before_iter: Vec<Option<Const>> =
                iter_args.iter().map(|&(_, p)| fr.vals.get(&p).cloned()).collect();
            fr.yielded = None;
            let flow = self.block(fr, st, body);
            let body_yield = fr.yielded.take();
            let x = fr.exits.last_mut().expect("this loop's exits");
            let continues = x.continues.take();
            let cont_vals = x.cont_vals.take();
            // What's known on every way on to `continuing`: through the body's end, and from
            // each `continue`.
            let on = match (flow, continues) {
                (Flow::Normal, Some(c)) => {
                    st.join(&c);
                    true
                }
                (Flow::Normal, None) => true,
                (_, Some(c)) => {
                    *st = c;
                    true
                }
                (_, None) => false,
            };
            fr.yielded = None;
            let on = on && self.block(fr, st, continuing) == Flow::Normal;
            let cont_yield = fr.yielded.take();
            if !on {
                // No way goes on to another pass: after the loop is what each `break` knew,
                // and its work the most of its passes' and of any way that left it by `break`.
                fr.work = fr.work.max(fr.broke);
                fr.broke = broke_at;
                let exits = fr.exits.pop().expect("this loop's exits");
                if !results.is_empty() {
                    bind_ssa_results(fr, results, exits.break_vals.as_deref());
                }
                if let Some(t) = self.totals.as_mut() {
                    let total = fr.work.max(fr.left).saturating_sub(work_at);
                    let e = t.entry(body_at).or_insert(Some(0));
                    if let Some(most) = e {
                        *most = (*most).max(total);
                    }
                }
                fr.left = fr.left.max(left_at);
                return match exits.breaks {
                    Some(b) => {
                        *st = b;
                        let most = self.passes.entry(body.as_ptr() as usize).or_default();
                        *most = (*most).max(passes);
                        Flow::Normal
                    }
                    None => Flow::Return,
                };
            }
            // Update Structured SSA `iter_args` simultaneously for the next pass.
            let mut next_iter: Vec<Option<Const>> = vec![None; iter_args.len()];
            if !iter_args.is_empty() {
                let mut merged: Option<Vec<Option<Const>>> = None;
                if continuing.is_empty() {
                    if flow == Flow::Normal
                        && let Some(by) = body_yield
                    {
                        join_consts(&mut merged, &by);
                    }
                    if let Some(cv) = cont_vals {
                        join_consts(&mut merged, &cv);
                    }
                } else if let Some(cy) = cont_yield {
                    join_consts(&mut merged, &cy);
                }
                if let Some(vals) = merged {
                    for (k, &(_, param)) in iter_args.iter().enumerate() {
                        let c = vals.get(k).cloned().flatten();
                        next_iter[k] = c.clone();
                        match c {
                            Some(cv) => {
                                fr.vals.insert(param, cv);
                            }
                            None => {
                                fr.vals.remove(&param);
                            }
                        }
                        fr.most.remove(&param);
                    }
                } else {
                    for &(_, param) in iter_args {
                        fr.vals.remove(&param);
                        fr.most.remove(&param);
                    }
                }
            }
            // A pass that ends where it began runs the same way forever: no exit is sure.
            if st.locals == before && next_iter == before_iter {
                passes = MOST_PASSES + 1;
            }
        }
    }

    /// Counts `e`'s work, and gives its value when the count knows it.
    fn expr(&mut self, fr: &mut Frame, st: &mut State, e: &Expr) -> Option<Const> {
        let m = self.m;
        let comps = |v: &ValueId| comps(&m.types, fr.f.value_ty(*v));
        let known = |v: &ValueId| fr.vals.get(v).cloned();
        let (w, value): (u64, Option<Const>) = match e {
            Expr::Const(c) => (0, Some(c.clone())),
            Expr::Extract(v, i) => (0, self.part(fr, *v, Some(u64::from(*i)))),
            Expr::ExtractDyn(v, i) => {
                self.prove_index(fr, *i);
                let at = known(i).and_then(|c| int_of(&c)).and_then(|i| u64::try_from(i).ok());
                (OP, at.and_then(|at| self.part(fr, *v, Some(at))))
            }
            Expr::Zero(_)
            | Expr::Splat(..)
            | Expr::Swizzle(..)
            | Expr::Construct(..)
            | Expr::Variant(..)
            | Expr::Bitcast(..)
            | Expr::Run(_)
            | Expr::Addr(_)
            | Expr::Override(_)
            | Expr::EntryInput(_)
            | Expr::Discard
            | Expr::Host(..)
            | Expr::Mem(..) => (0, None),
            Expr::Param(i) => (0, fr.args.get(*i as usize).cloned().flatten()),
            Expr::Load(p) => {
                self.prove_place(fr, p);
                let v = match (&p.root, p.path.as_slice()) {
                    (PlaceRoot::Local(l), []) => st.locals.get(l).cloned(),
                    // An element of a table a local holds, at a known place.
                    (PlaceRoot::Local(l), [Proj::Index(i)]) => {
                        let at =
                            known(i).and_then(|c| int_of(&c)).and_then(|i| u64::try_from(i).ok());
                        st.built.get(l).and_then(|v| self.part(fr, *v, at))
                    }
                    _ => None,
                };
                (self.place_cost(fr, p, false), v)
            }
            Expr::Unary(op, x) => {
                let v = match (op, known(x)) {
                    (UnOp::Not, Some(Const::Bool(b))) => Some(Const::Bool(!b)),
                    (UnOp::Neg, Some(Const::I32(i))) => Some(Const::I32(i.wrapping_neg())),
                    (UnOp::Neg, Some(Const::F32(x))) => Some(Const::F32(-x)),
                    _ => None,
                };
                (OP * comps(x), v)
            }
            Expr::Binary(op, a, b) => {
                if matches!(op, BinOp::Div | BinOp::Rem) {
                    self.prove_divisor(fr, *b);
                }
                let n = binary_cost(&m.types, fr.f, *op, *a, *b);
                let v = match (known(a), known(b)) {
                    (Some(x), Some(y)) => fold(*op, x, y, m.strict),
                    // One side settles it: `done && i < n` is false once `i` reaches `n`,
                    // whatever `done` is (a loop's exit the count can see).
                    (Some(Const::Bool(false)), _) | (_, Some(Const::Bool(false)))
                        if *op == BinOp::And =>
                    {
                        Some(Const::Bool(false))
                    }
                    (Some(Const::Bool(true)), _) | (_, Some(Const::Bool(true)))
                        if *op == BinOp::Or =>
                    {
                        Some(Const::Bool(true))
                    }
                    (x, y) => compare_most(
                        *op,
                        (x.as_ref().and_then(int_of), fr.most.get(a).copied()),
                        (y.as_ref().and_then(int_of), fr.most.get(b).copied()),
                    ),
                };
                (n, v)
            }
            Expr::Builtin(b, args) => {
                let n = args.first().map_or(1, comps);
                // What E0712 and hoisting weigh, in a strict module, is what the built-in
                // becomes there: std's code (`strict_builtin_cost`).
                let w = if !self.bounds && self.m.strict {
                    strict_builtin_cost(*b, n, self.m.rounded_sqrt)
                } else {
                    builtin_cost(*b, n)
                };
                // `min`, `max` and `clamp` of known integers are known: a count (`0..min(n, 64)`)
                // or a choice made of them is followed as the code takes it.
                let known: Option<Vec<i64>> =
                    args.iter().map(|a| fr.vals.get(a).and_then(int_of)).collect();
                let v = match (b, known.as_deref(), args.first().and_then(|a| fr.vals.get(a))) {
                    (Builtin::Min, Some([x, y]), Some(c)) => same_int(c, (*x).min(*y)),
                    (Builtin::Max, Some([x, y]), Some(c)) => same_int(c, (*x).max(*y)),
                    (Builtin::Clamp, Some([x, lo, hi]), Some(c)) if lo <= hi => {
                        same_int(c, (*x).max(*lo).min(*hi))
                    }
                    _ => {
                        // Of known `f32`s, none NaN: their least, most and size are exact.
                        let fs: Option<Vec<f32>> = args
                            .iter()
                            .map(|a| match fr.vals.get(a) {
                                Some(Const::F32(x)) if !x.is_nan() => Some(*x),
                                _ => None,
                            })
                            .collect();
                        match (b, fs.as_deref()) {
                            (Builtin::Min, Some([x, y])) => Some(Const::F32(x.min(*y))),
                            (Builtin::Max, Some([x, y])) => Some(Const::F32(x.max(*y))),
                            (Builtin::Abs, Some([x])) => Some(Const::F32(x.abs())),
                            _ => None,
                        }
                    }
                };
                (w, v)
            }
            Expr::ArrayLength(_) => (OP, None),
            Expr::Convert(x, _) => (OP * comps(x), None),
            Expr::Select { cond, if_true, if_false } => {
                let v = match known(cond) {
                    Some(Const::Bool(true)) => known(if_true),
                    Some(Const::Bool(false)) => known(if_false),
                    _ => None,
                };
                (OP * comps(if_true), v)
            }
            Expr::Texture(op, ..) => (texture_cost(*op), None),
            Expr::TextureStore(..) => (TEXEL, None),
            Expr::Atomic(_, p, _) => {
                self.prove_place(fr, p);
                (ATOMIC, None)
            }
            Expr::Subgroup(..) => (2 * OP, None),
            Expr::Barrier => (4 * OP, None),
            Expr::Call(id, args) => {
                let vals: Vec<Option<Const>> = args
                    .iter()
                    .map(|a| match a {
                        Arg::Value(v) => known(v),
                        Arg::Place(_) => None,
                    })
                    .collect();
                for a in args {
                    if let Arg::Place(p) = a {
                        self.prove_place(fr, p);
                    }
                }
                // A place lent to the call may be written there.
                for a in args {
                    if let Arg::Place(p) = a
                        && let PlaceRoot::Local(l) = p.root
                    {
                        st.locals.remove(&l);
                        st.most.remove(&l);
                        st.built.remove(&l);
                        st.copies.remove(&l);
                    }
                }
                let c = self.call(*id, &vals);
                if c.unbounded {
                    fr.unbounded = true;
                    if fr.loop_at.is_none() {
                        fr.loop_at = c.loop_at;
                    }
                }
                if let Some(sites) = fr.sites.as_mut() {
                    sites.record(e as *const Expr as usize, known_of(&vals), c.work, c.unbounded);
                }
                let e = fr.calls.entry(id.0).or_insert(0);
                *e = e.saturating_add(c.work);
                (c.work, c.ret)
            }
        };
        fr.work = fr.work.saturating_add(w);
        value
    }

    /// Records the most each index of place `p` can be here ([`proofs`]).
    fn prove_place(&mut self, fr: &Frame, p: &Place) {
        if self.proof.is_some() {
            for x in &p.path {
                if let Proj::Index(i) = x {
                    self.prove_index(fr, *i);
                }
            }
        }
    }

    /// Records the most index `i` can be here: its value, or of a `u32`, the most it can be.
    fn prove_index(&mut self, fr: &Frame, i: ValueId) {
        let Some(log) = self.proof.as_mut() else { return };
        let most = match fr.vals.get(&i).and_then(int_of) {
            Some(k) => u64::try_from(k).ok(),
            None if matches!(self.m.types.get(fr.f.value_ty(i)), TypeDef::Scalar(Scalar::U32)) => {
                fr.most.get(&i).and_then(|m| u64::try_from(*m).ok())
            }
            None => None,
        };
        log.index((fr.f as *const Function as usize, i), most);
    }

    /// Records whether integer divisor `d` is safe here: a constant, not 0, and not -1 of a
    /// signed division.
    fn prove_divisor(&mut self, fr: &Frame, d: ValueId) {
        let Some(log) = self.proof.as_mut() else { return };
        let ok = match fr.vals.get(&d) {
            Some(Const::U32(k)) => *k != 0,
            Some(Const::I32(k)) => *k != 0 && *k != -1,
            _ => false,
        };
        log.divisor((fr.f as *const Function as usize, d), ok);
    }

    /// The known value of part `at` of value `v`, built of parts.
    fn part(&self, fr: &Frame, v: ValueId, at: Option<u64>) -> Option<Const> {
        let parts = fr.parts.get(&v)?;
        let p = parts.get(usize::try_from(at?).ok()?)?;
        fr.vals.get(p).cloned()
    }

    /// A read (or a write) of `p`: free for a local or a parameter, which are registers.
    /// A place's read or write: a storage buffer's a memory access, a workgroup's less, a
    /// uniform's an operation, a local's or a private's nothing (registers); and where the place
    /// is an element of an array, an operation for the index and a memory access more where
    /// the array is a uniform's (read through the constant cache, whatever the index) or a local's
    /// or a private's at an index the count can't settle (a GPU keeps an array it indexes at run
    /// time in thread memory). M4: a loop reading a local array at a run-time index ran 3.03 ms
    /// where the same counted work of arithmetic ran 0.61; one reading a uniform's array at the
    /// loop's index (unrolled: constant indices) 2.53 ms where more counted arithmetic ran 1.64.
    /// Without it a bound, which the host's step guard and E0714 take as the most a dispatch can
    /// take, was short of what such a loop takes.
    fn place_cost(&self, fr: &Frame, p: &Place, write: bool) -> u64 {
        let runtime_index =
            p.path.iter().any(|x| matches!(x, Proj::Index(i) if !fr.vals.contains_key(i)));
        let index = p.path.iter().any(|x| matches!(x, Proj::Index(_)));
        let (base, memory) = match &p.root {
            PlaceRoot::Resource(r) => match self.m.resources[r.0 as usize].kind {
                ResourceKind::Uniform { .. } if !write => (OP, index),
                ResourceKind::Workgroup => (SHARED, false),
                ResourceKind::Private => (0, runtime_index),
                _ => (MEMORY, false),
            },
            PlaceRoot::Local(_) => (0, runtime_index),
            _ => (0, false),
        };
        base + if index { OP } else { 0 } + if memory { MEMORY } else { 0 }
    }
}

/// How many components a value of type `t` has: what elementwise arithmetic on it costs.
fn comps(types: &Types, t: TypeId) -> u64 {
    match types.get(t) {
        TypeDef::Vector(_, n) => u64::from(*n),
        TypeDef::Matrix(c, r) => u64::from(*c) * u64::from(*r),
        _ => 1,
    }
}

fn binary_cost(types: &Types, f: &Function, op: BinOp, a: ValueId, b: ValueId) -> u64 {
    let (ta, tb) = (types.get(f.value_ty(a)), types.get(f.value_ty(b)));
    let per = if matches!(op, BinOp::Div | BinOp::Rem) { SLOW_OP } else { OP };
    let n = match (ta, tb) {
        // A matrix product: a multiply-add for each element of the result, each a row's length.
        (TypeDef::Matrix(c, r), TypeDef::Vector(..)) if op == BinOp::Mul => {
            u64::from(*c) * u64::from(*r)
        }
        (TypeDef::Vector(..), TypeDef::Matrix(c, r)) if op == BinOp::Mul => {
            u64::from(*c) * u64::from(*r)
        }
        (TypeDef::Matrix(k, r), TypeDef::Matrix(c, _)) if op == BinOp::Mul => {
            u64::from(*k) * u64::from(*r) * u64::from(*c)
        }
        _ => comps(types, f.value_ty(a)).max(comps(types, f.value_ty(b))),
    };
    per * n
}

/// A built-in's work, given its first argument's components.
pub fn builtin_cost(b: Builtin, n: u64) -> u64 {
    use Builtin as B;
    match b {
        B::Sqrt
        | B::InverseSqrt
        | B::Sin
        | B::Cos
        | B::Tan
        | B::Asin
        | B::Acos
        | B::Atan
        | B::Atan2
        | B::Exp
        | B::Exp2
        | B::Log
        | B::Log2
        | B::Sinh
        | B::Cosh
        | B::Tanh
        | B::Smoothstep => SLOW_OP * n,
        B::Pow => 2 * SLOW_OP * n,
        B::Clamp | B::Mix | B::Dpdx | B::Dpdy | B::Fwidth => 2 * OP * n,
        B::Dot | B::AllEqual => OP * n,
        B::Length | B::Distance => OP * n + SLOW_OP,
        B::Normalize => 2 * OP * n + SLOW_OP,
        B::Cross => 6 * OP,
        _ => OP * n,
    }
}

/// A built-in's work in a strict module (`Module::strict`), given its first argument's
/// components: a transcendental, a square root or a float remainder is std's code there
/// (`std::math`), whose work a strict kernel of one call counts, less the kernel's without it
/// (`toolchain/tests`' `strict_builtins_cost_what_std_s_code_does` holds the table to the
/// counts); the rest is `builtin_cost`.
pub fn strict_builtin_cost(b: Builtin, n: u64, rounded_sqrt: bool) -> u64 {
    use Builtin as B;
    if rounded_sqrt
        && matches!(b, B::Sqrt | B::InverseSqrt | B::Length | B::Distance | B::Normalize)
    {
        return builtin_cost(b, n);
    }
    let one = match b {
        B::Sqrt => 48,
        B::InverseSqrt => 48 + SLOW_OP,
        B::Sin => 302,
        B::Cos => 306,
        B::Tan => 300,
        B::Asin if rounded_sqrt => 99,
        B::Asin => 144,
        B::Acos if rounded_sqrt => 98,
        B::Acos => 143,
        B::Atan => 45,
        B::Atan2 => 82,
        B::Exp => 50,
        B::Exp2 => 46,
        B::Log => 72,
        B::Log2 => 202,
        B::Sinh => 114,
        B::Cosh => 103,
        B::Tanh => 73,
        B::Pow => 305,
        B::Length | B::Distance => return OP * n + 48,
        B::Normalize => return 2 * OP * n + 48,
        _ => return builtin_cost(b, n),
    };
    one * n
}

fn texture_cost(op: TextureOp) -> u64 {
    match op {
        TextureOp::Load => TEXEL,
        TextureOp::Width
        | TextureOp::Height
        | TextureOp::Depth
        | TextureOp::Layers
        | TextureOp::Levels => OP,
        _ => SAMPLE,
    }
}

/// An integer or `bool` operation on known values, as the GPU computes it.
/// `a op b` where both are known. Integers and `bool`s always; two `f32`s compared always (a
/// comparison of two values is exact everywhere), and their arithmetic where the module's is
/// exact (`exact`: a strict module, IEEE rounding with no contraction) and no input or result is
/// subnormal (a device may flush those): `steep(f)`, a constant steepness over a line, is then
/// known as the flattened code knows it, and the work behind it is counted only where it runs.
fn fold(op: BinOp, a: Const, b: Const, exact: bool) -> Option<Const> {
    use std::cmp::Ordering;
    let cmp = |o: Ordering| {
        Some(Const::Bool(match op {
            BinOp::Eq => o == Ordering::Equal,
            BinOp::Ne => o != Ordering::Equal,
            BinOp::Lt => o == Ordering::Less,
            BinOp::Le => o != Ordering::Greater,
            BinOp::Gt => o == Ordering::Greater,
            BinOp::Ge => o != Ordering::Less,
            _ => return None,
        }))
    };
    match (a, b) {
        (Const::I32(x), Const::I32(y)) => match op {
            BinOp::Add | BinOp::WrappingAdd => Some(Const::I32(x.wrapping_add(y))),
            BinOp::Sub | BinOp::WrappingSub => Some(Const::I32(x.wrapping_sub(y))),
            BinOp::Mul | BinOp::WrappingMul => Some(Const::I32(x.wrapping_mul(y))),
            BinOp::Div if y != 0 => Some(Const::I32(x.wrapping_div(y))),
            BinOp::Rem if y != 0 => Some(Const::I32(x.wrapping_rem(y))),
            _ => cmp(x.cmp(&y)),
        },
        (Const::U32(x), Const::U32(y)) => match op {
            BinOp::Add | BinOp::WrappingAdd => Some(Const::U32(x.wrapping_add(y))),
            BinOp::Sub | BinOp::WrappingSub => Some(Const::U32(x.wrapping_sub(y))),
            BinOp::Mul | BinOp::WrappingMul => Some(Const::U32(x.wrapping_mul(y))),
            BinOp::Div if y != 0 => Some(Const::U32(x / y)),
            BinOp::Rem if y != 0 => Some(Const::U32(x % y)),
            BinOp::BitAnd => Some(Const::U32(x & y)),
            BinOp::BitOr => Some(Const::U32(x | y)),
            BinOp::Shl => Some(Const::U32(x.wrapping_shl(y))),
            BinOp::Shr => Some(Const::U32(x.wrapping_shr(y))),
            _ => cmp(x.cmp(&y)),
        },
        (Const::F32(x), Const::F32(y)) => match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                Some(Const::Bool(match op {
                    BinOp::Eq => x == y,
                    BinOp::Ne => x != y,
                    BinOp::Lt => x < y,
                    BinOp::Le => x <= y,
                    BinOp::Gt => x > y,
                    _ => x >= y,
                }))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div if exact => {
                let r = match op {
                    BinOp::Add => x + y,
                    BinOp::Sub => x - y,
                    BinOp::Mul => x * y,
                    _ => x / y,
                };
                [x, y, r].iter().all(|v| !v.is_subnormal()).then_some(Const::F32(r))
            }
            _ => None,
        },
        (Const::Bool(x), Const::Bool(y)) => match op {
            BinOp::And => Some(Const::Bool(x && y)),
            BinOp::Or => Some(Const::Bool(x || y)),
            BinOp::Eq => Some(Const::Bool(x == y)),
            BinOp::Ne => Some(Const::Bool(x != y)),
            _ => None,
        },
        _ => None,
    }
}

/// A 32-bit integer constant's value.
/// `x` as a constant of `like`'s integer type.
fn same_int(like: &Const, x: i64) -> Option<Const> {
    match like {
        Const::U32(_) => u32::try_from(x).ok().map(Const::U32),
        Const::I32(_) => i32::try_from(x).ok().map(Const::I32),
        _ => None,
    }
}

fn int_of(c: &Const) -> Option<i64> {
    match c {
        Const::I32(i) => Some(i64::from(*i)),
        Const::U32(u) => Some(i64::from(*u)),
        _ => None,
    }
}

/// The most value `v`, defined by `e` and not known itself, can be: for a 32-bit integer made by
/// a clamp, a mask, a remainder or arithmetic on bounded values that can't wrap. Signed values
/// keep only what a clamp or a choice gives (their arithmetic may wrap at either end).
fn most_of(types: &Types, fr: &Frame, st: &State, v: ValueId, e: &Expr) -> Option<i64> {
    let unsigned = match types.get(fr.f.value_ty(v)) {
        TypeDef::Scalar(Scalar::U32) => true,
        TypeDef::Scalar(Scalar::I32) => false,
        _ => return None,
    };
    // The most an operand can be: its value if it's known, else what's known of its most.
    let m = |x: &ValueId| fr.vals.get(x).and_then(int_of).or_else(|| fr.most.get(x).copied());
    let least = |a: Option<i64>, b: Option<i64>| match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    };
    let fits = |x: i64| (x <= i64::from(u32::MAX)).then_some(x);
    match e {
        Expr::Load(p) => match (&p.root, p.path.is_empty()) {
            (PlaceRoot::Local(l), true) => st.most.get(l).copied(),
            _ => None,
        },
        Expr::Builtin(Builtin::Min, args) if args.len() == 2 => least(m(&args[0]), m(&args[1])),
        Expr::Builtin(Builtin::Max, args) if args.len() == 2 => {
            Some(m(&args[0])?.max(m(&args[1])?))
        }
        // `clamp(x, lo, hi)` is `min(max(x, lo), hi)`: never past `hi`, nor past both `x` and
        // `lo` (with `x` under `lo` it is `lo`).
        Expr::Builtin(Builtin::Clamp, args) if args.len() == 3 => {
            least(m(&args[2]), m(&args[0]).zip(m(&args[1])).map(|(x, lo)| x.max(lo)))
        }
        Expr::Select { if_true, if_false, .. } => Some(m(if_true)?.max(m(if_false)?)),
        Expr::Extract(x, i) => fr.parts.get(x).and_then(|p| p.get(*i as usize)).and_then(m),
        Expr::Binary(op, a, b) if unsigned => {
            let (ma, mb) = (m(a), m(b));
            let kb = fr.vals.get(b).and_then(int_of);
            match op {
                BinOp::BitAnd => least(ma, mb),
                // `x % 0` and `x / 0` are `x` or 0 on the GPU: never more than `x`.
                BinOp::Rem => match kb {
                    Some(k) if k > 0 => least(ma, Some(k - 1)),
                    _ => ma,
                },
                BinOp::Div => match kb {
                    Some(k) if k > 0 => ma.map(|x| x / k),
                    _ => ma,
                },
                BinOp::Shr => match kb {
                    Some(k) if (0..32).contains(&k) => ma.map(|x| x >> k),
                    _ => ma,
                },
                BinOp::Add | BinOp::WrappingAdd => fits(ma? + mb?),
                BinOp::Mul | BinOp::WrappingMul => fits(ma?.checked_mul(mb?)?),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A comparison the count can decide from one side's value and the other's most, each side as
/// (its value if known, its most if known): `i < n` is false once `i` reaches the most `n` can
/// be.
fn compare_most(
    op: BinOp,
    a: (Option<i64>, Option<i64>),
    b: (Option<i64>, Option<i64>),
) -> Option<Const> {
    // `x < y` is surely false when x is known and y can't reach it; surely true when x can't
    // reach a known y.
    let lt = |x: (Option<i64>, Option<i64>), y: (Option<i64>, Option<i64>)| match (x, y) {
        ((Some(k), _), (None, Some(most))) if k >= most => Some(false),
        ((None, Some(most)), (Some(k), _)) if most < k => Some(true),
        _ => None,
    };
    let le = |x: (Option<i64>, Option<i64>), y: (Option<i64>, Option<i64>)| match (x, y) {
        ((Some(k), _), (None, Some(most))) if k > most => Some(false),
        ((None, Some(most)), (Some(k), _)) if most <= k => Some(true),
        _ => None,
    };
    let r = match op {
        BinOp::Lt => lt(a, b),
        BinOp::Le => le(a, b),
        BinOp::Gt => lt(b, a),
        BinOp::Ge => le(b, a),
        _ => None,
    };
    r.map(Const::Bool)
}

/// How many statements function `f` comes to with every call written out in place: what a
/// GPU's shader compiler works through, since it copies a function into each place it's called
/// (§18.11, a pipeline's weight). A big function called from many places weighs each time.
pub fn weight(m: &Module, f: FuncId) -> u64 {
    fn go(m: &Module, f: FuncId, memo: &mut HashMap<u32, u64>) -> u64 {
        if let Some(&w) = memo.get(&f.0) {
            return w;
        }
        // A recursion (which GPU code can't have) counts once.
        memo.insert(f.0, 1);
        let mut own = 0u64;
        let mut calls = Vec::new();
        visit::walk(&m.functions[f.0 as usize].body, &mut |s| {
            if !matches!(s, Stmt::At(_)) {
                own += 1;
            }
            if let Some(Expr::Call(id, _)) = s.expr() {
                calls.push(*id);
            }
        });
        let w = calls.into_iter().fold(own, |w, c| w.saturating_add(go(m, c, memo)));
        memo.insert(f.0, w);
        w
    }
    go(m, f, &mut HashMap::new())
}

/// Computes the static machine-independent IR cost vector for a flattened GPU module (Level 1
/// of `wrela-sim` and optional `--budget` build checks). Bit-exact across all machines.
pub fn static_cost(m: &Module) -> wrela_abi::manifest::StaticCost {
    use std::collections::HashSet;
    let mut out = wrela_abi::manifest::StaticCost::default();
    let mut peak_live: u32 = 0;

    let scalar_count = |types: &Types, ty: TypeId| -> (Option<Scalar>, u32) {
        match types.get(ty) {
            TypeDef::Scalar(s) => (Some(*s), 1),
            TypeDef::Vector(s, n) => (Some(*s), u32::from(*n)),
            TypeDef::Matrix(c, r) => (Some(Scalar::F32), u32::from(*c) * u32::from(*r)),
            _ => (None, 1),
        }
    };

    let type_scalars = |types: &Types, ty: TypeId| -> u32 {
        fn go(types: &Types, ty: TypeId, depth: u32) -> u32 {
            if depth > 8 {
                return 1;
            }
            match types.get(ty) {
                TypeDef::Scalar(_) => 1,
                TypeDef::Vector(_, n) => u32::from(*n),
                TypeDef::Matrix(c, r) => u32::from(*c) * u32::from(*r),
                TypeDef::Array(elem, len) => go(types, *elem, depth + 1).saturating_mul((*len).min(64)),
                TypeDef::Struct { fields, .. } => {
                    fields.iter().fold(0u32, |a, (_, ty)| a.saturating_add(go(types, *ty, depth + 1)))
                }
                _ => 1,
            }
        }
        go(types, ty, 0)
    };

    let is_storage = |root: &PlaceRoot| -> bool {
        matches!(
            root,
            PlaceRoot::Resource(r)
                if matches!(
                    m.resources.get(r.index()).map(|x| &x.kind),
                    Some(ResourceKind::StorageRead | ResourceKind::StorageReadWrite)
                )
        )
    };

    let is_tex3d = |r: ResourceId| -> bool {
        matches!(
            m.resources.get(r.index()).map(|x| &x.kind),
            Some(
                ResourceKind::Texture { dim: TexDim::D3, .. }
                    | ResourceKind::StorageTexture { dim: TexDim::D3, .. }
            )
        )
    };

    for f in &m.functions {
        // Track invocation-varying values for `non_uniform_branches`.
        let mut varying: HashSet<ValueId> = HashSet::new();
        let mut varying_locals: HashSet<LocalId> = HashSet::new();
        let entry_inputs: Option<&[BuiltinInput]> = m
            .entry_points
            .iter()
            .find(|e| e.function.index() < m.functions.len() && std::ptr::eq(&m.functions[e.function.index()], f))
            .map(|e| e.inputs.as_slice());

        // Approximate peak live scalars: count scalar locals plus peak SSA values live across
        // straight-line segments (last-use sweep over flat statement order).
        let local_scalars: u32 = f
            .locals
            .iter()
            .map(|l| type_scalars(&m.types, l.ty).min(32))
            .fold(0u32, u32::saturating_add);

        let mut flat_defs: Vec<(ValueId, u32)> = Vec::new();
        let mut last_use: HashMap<ValueId, usize> = HashMap::new();
        let mut idx = 0usize;
        visit::walk(&f.body, &mut |s| {
            let cur = idx;
            idx += 1;
            match s {
                Stmt::Let(_, e) | Stmt::Eval(e) => e.for_each_value(&mut |u| {
                    last_use.insert(u, cur);
                }),
                Stmt::Store(p, v) => {
                    p.for_each_value(&mut |u| {
                        last_use.insert(u, cur);
                    });
                    last_use.insert(*v, cur);
                }
                Stmt::If { cond, .. } => {
                    last_use.insert(*cond, cur);
                }
                Stmt::Return(Some(v)) => {
                    last_use.insert(*v, cur);
                }
                _ => {}
            }
            if let Stmt::Let(v, _) = s {
                let (_, lanes) = scalar_count(&m.types, f.value_ty(*v));
                flat_defs.push((*v, lanes));
            }
        });
        // Sweep definitions & last-uses in statement order.
        let mut events: Vec<(usize, i32)> = Vec::with_capacity(flat_defs.len() * 2);
        let mut def_pos = HashMap::new();
        let mut pos = 0usize;
        visit::walk(&f.body, &mut |s| {
            let cur = pos;
            pos += 1;
            if let Stmt::Let(v, _) = s {
                def_pos.insert(*v, cur);
            }
        });
        for (v, lanes) in &flat_defs {
            if let Some(&start) = def_pos.get(v) {
                let end = last_use.get(v).copied().unwrap_or(start);
                if end > start {
                    events.push((start, *lanes as i32));
                    events.push((end, -(*lanes as i32)));
                }
            }
        }
        events.sort_by_key(|&(p, d)| (p, d));
        let mut live: i32 = 0;
        let mut max_ssa: u32 = 0;
        for (_, d) in events {
            live = (live + d).max(0);
            max_ssa = max_ssa.max(live as u32);
        }
        peak_live = peak_live.max(local_scalars.saturating_add(max_ssa));

        visit::walk(&f.body, &mut |s| {
            let expr_varying = |e: &Expr, varying: &HashSet<ValueId>, varying_locals: &HashSet<LocalId>| -> bool {
                let mut any = false;
                e.for_each_value(&mut |u| {
                    if varying.contains(&u) {
                        any = true;
                    }
                });
                if any {
                    return true;
                }
                match e {
                    Expr::EntryInput(i) => entry_inputs.and_then(|ins| ins.get(*i as usize)).is_none_or(|b| {
                        !matches!(b, BuiltinInput::WorkgroupId | BuiltinInput::NumWorkgroups)
                    }),
                    Expr::Param(_) | Expr::Atomic(..) | Expr::Subgroup(..) => true,
                    Expr::Load(p) => match p.root {
                        PlaceRoot::Local(l) => varying_locals.contains(&l),
                        _ => !p.path.is_empty(),
                    },
                    _ => false,
                }
            };

            match s {
                Stmt::Let(v, e) => {
                    if expr_varying(e, &varying, &varying_locals) {
                        varying.insert(*v);
                    }
                    let ty = f.value_ty(*v);
                    let (sc, lanes) = scalar_count(&m.types, ty);
                    match e {
                        Expr::Load(p) if is_storage(&p.root) => {
                            out.buf_loads = out.buf_loads.saturating_add(1);
                        }
                        Expr::Texture(op, r, _, _) if !op.is_query() => {
                            if is_tex3d(*r) {
                                out.tex3d = out.tex3d.saturating_add(1);
                            } else {
                                out.tex2d = out.tex2d.saturating_add(1);
                            }
                        }
                        Expr::TextureStore(r, _) => {
                            if is_tex3d(*r) {
                                out.tex3d = out.tex3d.saturating_add(1);
                            } else {
                                out.tex2d = out.tex2d.saturating_add(1);
                            }
                        }
                        Expr::Atomic(..) => {
                            out.atomics = out.atomics.saturating_add(1);
                        }
                        Expr::Builtin(b, _) => match b {
                            Builtin::Sqrt
                            | Builtin::InverseSqrt
                            | Builtin::Sin
                            | Builtin::Cos
                            | Builtin::Tan
                            | Builtin::Asin
                            | Builtin::Acos
                            | Builtin::Atan
                            | Builtin::Atan2
                            | Builtin::Exp
                            | Builtin::Exp2
                            | Builtin::Log
                            | Builtin::Log2
                            | Builtin::Sinh
                            | Builtin::Cosh
                            | Builtin::Tanh
                            | Builtin::Pow => {
                                out.sfu = out.sfu.saturating_add(lanes);
                            }
                            _ => match sc {
                                Some(Scalar::F16) => out.alu_f16 = out.alu_f16.saturating_add(lanes),
                                Some(Scalar::F32 | Scalar::F64) => {
                                    out.alu_f32 = out.alu_f32.saturating_add(lanes);
                                }
                                _ => out.alu_int = out.alu_int.saturating_add(lanes),
                            },
                        },
                        Expr::Binary(op, _, _) => {
                            if matches!(op, BinOp::Div | BinOp::Rem)
                                && matches!(sc, Some(Scalar::F32 | Scalar::F16 | Scalar::F64))
                            {
                                out.sfu = out.sfu.saturating_add(lanes);
                            } else {
                                match sc {
                                    Some(Scalar::F16) => {
                                        out.alu_f16 = out.alu_f16.saturating_add(lanes);
                                    }
                                    Some(Scalar::F32 | Scalar::F64) => {
                                        out.alu_f32 = out.alu_f32.saturating_add(lanes);
                                    }
                                    _ => out.alu_int = out.alu_int.saturating_add(lanes),
                                }
                            }
                        }
                        Expr::Unary(..) | Expr::Select { .. } | Expr::Convert(..) => match sc {
                            Some(Scalar::F16) => out.alu_f16 = out.alu_f16.saturating_add(lanes),
                            Some(Scalar::F32 | Scalar::F64) => {
                                out.alu_f32 = out.alu_f32.saturating_add(lanes);
                            }
                            _ => out.alu_int = out.alu_int.saturating_add(lanes),
                        },
                        _ => {}
                    }
                }
                Stmt::Eval(e) => match e {
                    Expr::TextureStore(r, _) => {
                        if is_tex3d(*r) {
                            out.tex3d = out.tex3d.saturating_add(1);
                        } else {
                            out.tex2d = out.tex2d.saturating_add(1);
                        }
                    }
                    Expr::Atomic(..) => {
                        out.atomics = out.atomics.saturating_add(1);
                    }
                    _ => {}
                },
                Stmt::Store(p, val) => {
                    if is_storage(&p.root) {
                        out.buf_stores = out.buf_stores.saturating_add(1);
                    }
                    if let PlaceRoot::Local(l) = p.root
                        && varying.contains(val)
                    {
                        varying_locals.insert(l);
                    }
                }
                Stmt::If { cond, .. } => {
                    if varying.contains(cond) {
                        out.non_uniform_branches = out.non_uniform_branches.saturating_add(1);
                    }
                }
                _ => {}
            }
        });
    }
    out.peak_live_scalars = peak_live;
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `fn f(hit: bool) { var done = hit; clear(&mut done); if hit { loop { if done { break } } } }`
    /// with `clear` storing `false` through its reference: after the call, `done` is no copy
    /// of `hit` any more, so the branch on `hit` says nothing of it, and the loop (which never
    /// leaves when `done` is false) has no bound. (The count once kept the copy across the call
    /// and took the loop as leaving at once.)
    #[test]
    fn a_bool_lent_to_a_call_is_no_copy_of_what_it_held() {
        let mut m = Module::default();
        let b = m.types.bool();
        let mut clear = Function::new(
            "clear",
            vec![Param { name: "done".into(), ty: b, by_ref: true, mutable: true }],
            None,
        );
        let no = clear.new_value(b);
        clear.body = vec![
            Stmt::Let(no, Expr::Const(Const::Bool(false))),
            Stmt::Store(Place::root(PlaceRoot::Param(0)), no),
            Stmt::Return(None),
        ];
        let clear = m.add_function(clear);
        let mut f = Function::new("f", vec![Param::value("hit", b)], None);
        let done = f.new_local("done", b);
        let (hit, d) = (f.new_value(b), f.new_value(b));
        f.body = vec![
            Stmt::Let(hit, Expr::Param(0)),
            Stmt::Store(Place::local(done), hit),
            Stmt::Eval(Expr::Call(clear, vec![Arg::Place(Place::local(done))])),
            Stmt::If {
                cond: hit,
                then: vec![Stmt::Loop {
                    iter_args: Vec::new(),
                    body: vec![
                        Stmt::Let(d, Expr::Load(Place::local(done))),
                        Stmt::If { cond: d, then: vec![Stmt::Break(Vec::new())], else_: vec![], results: Vec::new() },
                    ],
                    continuing: vec![],
                    results: Vec::new(),
                }],
                else_: vec![],
                results: Vec::new(),
            },
            Stmt::Return(None),
        ];
        let f = m.add_function(f);
        assert_eq!(entry_work(&m, f).work, None);
    }

    /// A loop of 4 passes, each of which may return through 50 square roots (200 work): its
    /// total, which fuel weighs it by, holds the pass that returns (it once held only the passes
    /// that went on, about 20).
    #[test]
    fn a_loop_s_total_holds_a_pass_that_returns() {
        let mut m = Module::default();
        let (u, b, f32_ty) = (m.types.u32(), m.types.bool(), m.types.f32());
        let v3u = m.types.vector_of(Scalar::U32, 3);
        let mut f = Function::new("k", Vec::new(), None);
        let i = f.new_local("i", u);
        let mut head = Vec::new();
        let id = f.let_(&mut head, v3u, Expr::EntryInput(0));
        let x = f.let_(&mut head, u, Expr::Extract(id, 0));
        let zero = f.let_(&mut head, u, Expr::Const(Const::U32(0)));
        let hit = f.let_(&mut head, b, Expr::Binary(BinOp::Eq, x, zero));
        let two = f.let_(&mut head, f32_ty, Expr::Const(Const::F32(2.0)));
        head.push(Stmt::Store(Place::local(i), zero));
        let mut body = Vec::new();
        let c = f.let_(&mut body, u, Expr::Load(Place::local(i)));
        let four = f.let_(&mut body, u, Expr::Const(Const::U32(4)));
        let t = f.let_(&mut body, b, Expr::Binary(BinOp::Ge, c, four));
        body.push(Stmt::If { cond: t, then: vec![Stmt::Break(Vec::new())], else_: vec![], results: Vec::new() });
        let mut heavy = Vec::new();
        for _ in 0..50 {
            f.let_(&mut heavy, f32_ty, Expr::Builtin(Builtin::Sqrt, vec![two]));
        }
        heavy.push(Stmt::Return(None));
        body.push(Stmt::If { cond: hit, then: heavy, else_: vec![], results: Vec::new() });
        let mut continuing = Vec::new();
        let r = f.let_(&mut continuing, u, Expr::Load(Place::local(i)));
        let one = f.let_(&mut continuing, u, Expr::Const(Const::U32(1)));
        let n = f.let_(&mut continuing, u, Expr::Binary(BinOp::Add, r, one));
        continuing.push(Stmt::Store(Place::local(i), n));
        head.push(Stmt::Loop { body, continuing, iter_args: Vec::new(), results: Vec::new() });
        head.push(Stmt::Return(None));
        f.body = head;
        let k = m.add_function(f);
        m.entry_points.push(EntryPoint {
            name: "k".into(),
            stage: Stage::Compute { workgroup_size: [64, 1, 1] },
            function: k,
            inputs: vec![BuiltinInput::GlobalInvocationId],
        });
        let at = m.functions[k.index()]
            .body
            .iter()
            .find_map(|s| match s {
                Stmt::Loop { body, .. } => Some(body.as_ptr() as usize),
                _ => None,
            })
            .expect("the loop");
        let (_, totals) = work_and_loop_totals(&m);
        let total = totals.get(&at).copied().flatten().expect("a bounded loop");
        assert!(total >= 50 * SLOW_OP, "{total}");
    }

    /// `fn steep() -> f32 { max(1.0, 0.5) }` and `if steep() > 1.15 { 50 square roots }`: the
    /// steepness is a constant the call returns, so the comparison is known false and the branch
    /// isn't counted, as the flattened code (which folds it away) isn't. (`cull_bricks`' octant
    /// tests behind `steep(f)` once counted 12,636 work before flattening to 2,136 after.)
    #[test]
    fn a_constant_float_s_comparison_settles_its_branch() {
        let mut m = Module::default();
        let (b, f32_ty) = (m.types.bool(), m.types.f32());
        let mut steep = Function::new("steep", Vec::new(), Some(f32_ty));
        let mut sb = Vec::new();
        let one = steep.let_(&mut sb, f32_ty, Expr::Const(Const::F32(1.0)));
        let half = steep.let_(&mut sb, f32_ty, Expr::Const(Const::F32(0.5)));
        let most = steep.let_(&mut sb, f32_ty, Expr::Builtin(Builtin::Max, vec![one, half]));
        sb.push(Stmt::Return(Some(most)));
        steep.body = sb;
        let steep = m.add_function(steep);
        let mut f = Function::new("f", Vec::new(), None);
        let mut body = Vec::new();
        let lip = f.let_(&mut body, f32_ty, Expr::Call(steep, Vec::new()));
        let line = f.let_(&mut body, f32_ty, Expr::Const(Const::F32(1.15)));
        let over = f.let_(&mut body, b, Expr::Binary(BinOp::Gt, lip, line));
        let two = f.let_(&mut body, f32_ty, Expr::Const(Const::F32(2.0)));
        let mut heavy = Vec::new();
        for _ in 0..50 {
            f.let_(&mut heavy, f32_ty, Expr::Builtin(Builtin::Sqrt, vec![two]));
        }
        body.push(Stmt::If { cond: over, then: heavy, else_: vec![], results: Vec::new() });
        body.push(Stmt::Return(None));
        f.body = body;
        let f = m.add_function(f);
        let w = entry_work(&m, f).work.expect("bounded");
        assert!(w < 50 * SLOW_OP, "{w}");
    }

    /// A merged module where one entry point exceeds `max_steps` must still keep sound proofs
    /// for independent entry points and their helpers while excluding the gave-up entry point
    /// and any shared helpers reachable from it.
    #[test]
    fn proofs_isolate_gave_up_entry_points_and_taint_shared_helpers() {
        let mut m = Module::default();
        let (u, b) = (m.types.u32(), m.types.bool());
        let arr = m.types.intern(TypeDef::Array(u, 8));

        let make_bounded_fn = |name: &str, trips: u32, extra_call: Option<FuncId>| -> (Function, ValueId, ValueId) {
            let mut f = Function::new(name, Vec::new(), None);
            let i = f.new_local("i", u);
            let a = f.new_local("a", arr);
            let mut head = Vec::new();
            let zero = f.let_(&mut head, u, Expr::Const(Const::U32(0)));
            let four = f.let_(&mut head, u, Expr::Const(Const::U32(4)));
            head.push(Stmt::Store(Place::local(i), zero));
            let mut body = Vec::new();
            let c = f.let_(&mut body, u, Expr::Load(Place::local(i)));
            let lim = f.let_(&mut body, u, Expr::Const(Const::U32(trips)));
            let done = f.let_(&mut body, b, Expr::Binary(BinOp::Ge, c, lim));
            body.push(Stmt::If {
                cond: done,
                then: vec![Stmt::Break(Vec::new())],
                else_: Vec::new(),
                results: Vec::new(),
            });
            let idx = f.let_(&mut body, u, Expr::Binary(BinOp::BitAnd, c, four));
            let elem = f.let_(&mut body, u, Expr::Load(Place::local(a).with(Proj::Index(idx))));
            let div_c = f.let_(&mut body, u, Expr::Const(Const::U32(3)));
            let _q = f.let_(&mut body, u, Expr::Binary(BinOp::Div, elem, div_c));
            if let Some(callee) = extra_call {
                body.push(Stmt::Eval(Expr::Call(callee, Vec::new())));
            }
            let mut continuing = Vec::new();
            let r = f.let_(&mut continuing, u, Expr::Load(Place::local(i)));
            let one = f.let_(&mut continuing, u, Expr::Const(Const::U32(1)));
            let next = f.let_(&mut continuing, u, Expr::Binary(BinOp::Add, r, one));
            continuing.push(Stmt::Store(Place::local(i), next));
            head.push(Stmt::Loop { body, continuing, iter_args: Vec::new(), results: Vec::new() });
            head.push(Stmt::Return(None));
            f.body = head;
            (f, idx, div_c)
        };

        let (shared_fn, shared_idx, shared_div) = make_bounded_fn("shared_helper", 2, None);
        let shared_id = m.add_function(shared_fn);
        let (clean_helper_fn, clean_h_idx, clean_h_div) = make_bounded_fn("clean_helper", 2, None);
        let clean_helper_id = m.add_function(clean_helper_fn);

        let (mut clean_entry_fn, clean_idx, clean_div) =
            make_bounded_fn("clean_entry", 3, Some(clean_helper_id));
        clean_entry_fn.body.insert(0, Stmt::Eval(Expr::Call(shared_id, Vec::new())));
        let clean_entry_id = m.add_function(clean_entry_fn);

        // `huge_entry` exceeds `max_steps = 400` and also calls `shared_helper`.
        let (huge_entry_fn, huge_idx, huge_div) = make_bounded_fn("huge_entry", 200, Some(shared_id));
        let huge_entry_id = m.add_function(huge_entry_fn);

        for (name, fid) in [("huge_entry", huge_entry_id), ("clean_entry", clean_entry_id)] {
            m.entry_points.push(EntryPoint {
                name: name.into(),
                stage: Stage::Compute { workgroup_size: [64, 1, 1] },
                function: fid,
                inputs: Vec::new(),
            });
        }

        let p = proofs_with_limit(&m, 400);
        let loop_body = |fid: FuncId| -> &[Stmt] {
            m.functions[fid.index()]
                .body
                .iter()
                .find_map(|s| match s {
                    Stmt::Loop { body, .. } => Some(body.as_slice()),
                    _ => None,
                })
                .expect("loop")
        };

        // Independent entry point and its private helper retain all proofs.
        assert!(p.ends(loop_body(clean_entry_id)));
        assert!(p.in_range(&m.functions[clean_entry_id.index()], clean_idx, 8));
        assert!(p.safe_divisor(&m.functions[clean_entry_id.index()], clean_div));
        assert!(p.ends(loop_body(clean_helper_id)));
        assert!(p.in_range(&m.functions[clean_helper_id.index()], clean_h_idx, 8));
        assert!(p.safe_divisor(&m.functions[clean_helper_id.index()], clean_h_div));

        // Gave-up entry point and shared helper reachable from it are conservatively unproven.
        assert!(!p.ends(loop_body(huge_entry_id)));
        assert!(!p.in_range(&m.functions[huge_entry_id.index()], huge_idx, 8));
        assert!(!p.safe_divisor(&m.functions[huge_entry_id.index()], huge_div));
        assert!(!p.ends(loop_body(shared_id)));
        assert!(!p.in_range(&m.functions[shared_id.index()], shared_idx, 8));
        assert!(!p.safe_divisor(&m.functions[shared_id.index()], shared_div));
    }
}
