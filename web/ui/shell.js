// Web-native application shell wired through `std::host` requests:
// - Atomic Trade Desk (server-confirmed escrow swaps; read-only when offline)
// - Guild Records Ledger (season cataclysm stages, witnessed echoes, verified seed hash)
// - WebAuthn Passkey Authentication (requires server challenge + real `navigator.credentials`)
// - 18+ Verification Shell (requires server-issued signed attestation; never client-faked)

import { escapeHtml } from "./escape.js";

const TEXT_DEC = new TextDecoder();

function fromBase64Url(s) {
  const norm = String(s).replace(/-/g, "+").replace(/_/g, "/");
  const pad = norm.length % 4 === 0 ? "" : "=".repeat(4 - (norm.length % 4));
  const bin = atob(norm + pad);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function mountShell(rootEl) {
  const state = {
    tab: "trade",
    authenticated: false,
    passkeyStatus: "Not signed in — server WebAuthn challenge required.",
    verified18: false,
    verifyStatus: "Unverified — server-issued 18+ attestation required for live social features.",
    tradeStatus: "Server escrow required to commit atomic swaps (offline preview: read-only).",
    trades: [
      { id: "TR-104", offer: "Leaf: Glass Resonance (0.842 Hz)", want: "Leaf: Sand Fusion Timing", status: "Open" },
      { id: "TR-105", offer: "Limestone True Name Study", want: "Cataclysm Stage II Margin Note", status: "Open" },
    ],
    guildLog: [
      { stage: "Season I · Seed Hash", note: "sha256:9f4c2a18…e7b1 (immutable until season end)" },
      { stage: "Cataclysm Stage I", note: "First syllable heard over the salt flats; 314 casters witnessed." },
      { stage: "Arena Record", note: "Clean glass-branch parry confirmed in 1.18s contact window." },
    ],
  };

  function render() {
    rootEl.innerHTML = `
      <div class="panel-header">
        <h2>Records, Trade &amp; Account Shell</h2>
        <div class="tabs">
          <button class="btn ${state.tab === "trade" ? "btn-primary" : ""}" data-tab="trade">Atomic Trade</button>
          <button class="btn ${state.tab === "guild" ? "btn-primary" : ""}" data-tab="guild">Guild Records</button>
          <button class="btn ${state.tab === "auth" ? "btn-primary" : ""}" data-tab="auth">Passkey Auth</button>
          <button class="btn ${state.tab === "verify" ? "btn-primary" : ""}" data-tab="verify">18+ Verification</button>
        </div>
      </div>
      <div class="workbench-grid" style="grid-template-columns: 1fr;">
        ${
          state.tab === "trade"
            ? `<div class="card">
                <h3>Atomic Escrow Trade Desk</h3>
                <div class="status-note">${escapeHtml(state.tradeStatus)}</div>
                <div class="list-col">
                  ${state.trades
                    .map(
                      (t, i) => `
                    <div class="card" style="flex-direction:row;align-items:center;justify-content:space-between;">
                      <div>
                        <strong>${escapeHtml(t.id)}</strong> — Offer: ${escapeHtml(t.offer)} · Ask: ${escapeHtml(t.want)}
                        <span class="status-note">[${escapeHtml(t.status)}]</span>
                      </div>
                      <button class="btn btn-primary" data-commit="${i}" ${t.status !== "Open" ? "disabled" : ""}>Request Escrow Swap</button>
                    </div>`,
                    )
                    .join("")}
                </div>
              </div>`
            : state.tab === "guild"
              ? `<div class="card">
                  <h3>Guild Records &amp; Season Seed</h3>
                  <div class="list-col">
                    ${state.guildLog
                      .map((g) => `<div class="status-note"><strong>${escapeHtml(g.stage)}:</strong> ${escapeHtml(g.note)}</div>`)
                      .join("")}
                  </div>
                </div>`
              : state.tab === "auth"
                ? `<div class="card">
                    <h3>WebAuthn Passkey Identity</h3>
                    <div class="status-note" id="auth-status">${escapeHtml(state.passkeyStatus)}</div>
                    <div class="tabs">
                      <button class="btn btn-primary" id="btn-passkey-reg">Register Passkey</button>
                      <button class="btn" id="btn-passkey-login">Sign In with Passkey</button>
                    </div>
                  </div>`
                : `<div class="card">
                    <h3>18+ Age Verification Shell</h3>
                    <div class="status-note" id="verify-status">Status: ${
                      state.verified18
                        ? '<span class="badge-ok">Verified (Server Attestation Active)</span>'
                        : escapeHtml(state.verifyStatus)
                    }</div>
                    <button class="btn btn-primary" id="btn-verify-18">${state.verified18 ? "Refresh Attestation" : "Request 18+ Verification"}</button>
                  </div>`
        }
      </div>
    `;

    rootEl.querySelectorAll("[data-tab]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.tab = btn.dataset.tab;
        render();
      });
    });

    rootEl.querySelectorAll("[data-commit]").forEach((btn) => {
      btn.addEventListener("click", async () => {
        const idx = Number(btn.dataset.commit);
        const trade = state.trades[idx];
        if (!trade || trade.status !== "Open") return;
        try {
          const resp = await fetch("/api/trade/commit", {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({ id: trade.id }),
          });
          if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
          const data = await resp.json();
          if (data && data.committed === true) {
            trade.status = "Committed";
            state.tradeStatus = `Atomic swap ${trade.id} confirmed by escrow server.`;
          } else {
            state.tradeStatus = `Escrow server rejected swap ${trade.id}.`;
          }
        } catch {
          state.tradeStatus = `Escrow server unreachable — ${trade.id} remains Open (offline mode is read-only).`;
        }
        render();
      });
    });

    rootEl.querySelector("#btn-passkey-reg")?.addEventListener("click", async () => {
      if (typeof PublicKeyCredential === "undefined" || !navigator.credentials?.create) {
        state.passkeyStatus = "WebAuthn unavailable in this browser context.";
        render();
        return;
      }
      try {
        const ch = await fetch("/api/auth/register-options", { method: "POST" });
        if (!ch.ok) throw new Error(`HTTP ${ch.status}`);
        const opts = await ch.json();
        const cred = await navigator.credentials.create({
          publicKey: {
            challenge: fromBase64Url(opts.challenge),
            rp: { name: "Wrela", id: opts.rpId || location.hostname },
            user: {
              id: fromBase64Url(opts.userId),
              name: String(opts.userName || "caster"),
              displayName: String(opts.displayName || "Caster"),
            },
            pubKeyCredParams: [{ type: "public-key", alg: -7 }],
          },
        });
        if (!cred) throw new Error("credential creation cancelled");
        const ver = await fetch("/api/auth/register-verify", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ id: cred.id }),
        });
        if (!ver.ok) throw new Error(`verify HTTP ${ver.status}`);
        state.authenticated = true;
        state.passkeyStatus = `Passkey registered and verified by server (${location.hostname}).`;
      } catch {
        state.authenticated = false;
        state.passkeyStatus = "Server WebAuthn challenge unavailable — offline preview mode (not signed in).";
      }
      render();
    });

    rootEl.querySelector("#btn-passkey-login")?.addEventListener("click", async () => {
      if (typeof PublicKeyCredential === "undefined" || !navigator.credentials?.get) {
        state.passkeyStatus = "WebAuthn unavailable in this browser context.";
        render();
        return;
      }
      try {
        const ch = await fetch("/api/auth/login-options", { method: "POST" });
        if (!ch.ok) throw new Error(`HTTP ${ch.status}`);
        const opts = await ch.json();
        const assertion = await navigator.credentials.get({
          publicKey: {
            challenge: fromBase64Url(opts.challenge),
            rpId: opts.rpId || location.hostname,
          },
        });
        if (!assertion) throw new Error("assertion cancelled");
        const ver = await fetch("/api/auth/login-verify", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ id: assertion.id }),
        });
        if (!ver.ok) throw new Error(`verify HTTP ${ver.status}`);
        state.authenticated = true;
        state.passkeyStatus = `Signed in with server-verified passkey (${location.hostname}).`;
      } catch {
        state.authenticated = false;
        state.passkeyStatus = "Server WebAuthn challenge unavailable — offline preview mode (not signed in).";
      }
      render();
    });

    rootEl.querySelector("#btn-verify-18")?.addEventListener("click", async () => {
      try {
        const resp = await fetch("/api/verify/status", { method: "POST" });
        if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
        const data = await resp.json();
        if (data && data.verified === true && typeof data.attestation === "string" && data.attestation.length > 0) {
          state.verified18 = true;
          state.verifyStatus = "Verified by server attestation.";
        } else {
          state.verified18 = false;
          state.verifyStatus = "Unverified — attestation not yet completed with verification provider.";
        }
      } catch {
        state.verified18 = false;
        state.verifyStatus = "Offline preview — verification server unreachable (status remains unverified).";
      }
      render();
    });
  }

  function handleService(service, body) {
    const txt = TEXT_DEC.decode(body);
    if (service === "auth/status") return state.authenticated ? "authenticated" : "unauthenticated";
    if (service === "verify/status") return state.verified18 ? "verified" : "unverified";
    if (service === "trade/list") return JSON.stringify(state.trades);
    if (service === "guild/append" && txt) {
      state.guildLog.push({ stage: "Witnessed", note: txt });
      render();
      return "ok";
    }
    return "ok";
  }

  render();
  return { render, handleService };
}
