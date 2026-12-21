// A read-only projection. The transaction form can supply a sample but the
// simulator never writes to it or initiates a wallet action.
import { effectiveMinimum, walletCapAt } from "./launch.js";
import { quoteGross, quoteLabel } from "./raiseToken.js";
import { personalOutcomes } from "./presaleTools.js";

const samples = new Map();
const MAX = (1n << 64n) - 1n;
const share = (n, d) => {
  const bps = n * 10_000n / d;
  return bps ? Number(bps) / 100 + "%" : "&lt;0.01%";
};

export function personalForecast({sale, receipts, connected, gap, key, fmt, quoteInput, symbol, esc}) {
  const l = sale, q = quoteLabel(l), d = l.quoteDecimals;
  const money = n => fmt(n,d) + " " + q;
  const decimal = n => fmt(n,d).replaceAll(",", "");
  const min = quoteGross(l, effectiveMinimum(l));
  const sample = receipts.length || min == null ? "" : samples.get(key) ?? decimal(min);
  const label = receipts.length ? "Try adding" : "Try a contribution";
  const field = (id, title, value, hint) => `<div class="field">
    <label for="${id}">${title}</label>
    <div class="lamt"><input id="${id}" value="${esc(value)}" maxlength="${Math.max(40,d+2)}"
      inputmode="decimal" placeholder="0" autocomplete="off" aria-describedby="${hint}"><span>${q}</span></div></div>`;
  const body = `<section class="card panel my-scenario" id="lPersonal" aria-labelledby="lForecastTitle">
    <div class="my-scenario-head"><h3 id="lForecastTitle">What you could get</h3><span>Estimate</span></div>
    ${gap ? '<p class="my-status">Some receipts could not be checked. Retry the receipt search to estimate your full position.</p>' : `
    <div class="my-fields">
      ${field("lPreviewAmount", label, sample, "lPreviewHint lAmountError")}
      ${field("lDemandAmount", "Total at close", "", "lPreviewHint lDemandError")}
    </div>
    <small id="lPreviewHint">Preview only. ${connected ? "Editing this estimate never changes your contribution." : "Assumes no earlier deposits from you."}</small>
    <div id="lOutcomes">
      <span class="my-status" id="lAmountError" role="status" hidden></span>
      <div id="lForecast" hidden>
        <div id="lCredit"></div>
        <div class="my-adjust">
          <div class="my-status-line"><label for="lDemand">Explore final demand</label><b id="lDemandValue"></b></div>
          <input id="lDemand" type="range" min="0" max="1000" step="1" value="0">
          <div id="lLevels"></div>
        </div>
        <span class="my-status" id="lDemandError" role="status" hidden></span>
        <div id="lPayout" aria-live="polite" aria-atomic="true"></div>
        <button type="button" class="linkbtn" id="lModelPrice" hidden>See price at this total ↓</button>
        <details class="my-compare"><summary>Compare outcomes</summary><div id="lTable"></div></details>
        <small id="lFallback"></small>
      </div>
    </div>`}
  </section>`;

  function bind(root, setPrice) {
    if (gap) return () => {};
    const el = id => root.querySelector("#"+id);
    const input = el("lPreviewAmount"), end = el("lDemandAmount"), range = el("lDemand"), price = el("lModelPrice");
    let model, ceiling, selected;
    const issue = (field, id, msg) => {
      field.setAttribute("aria-invalid",String(!!msg));
      el(id).textContent = msg;
      el(id).hidden = !msg;
    };
    const choose = (n, typing=false) => {
      const result = model.atDemand(n);
      const error = n == null || n > MAX ? "Use a valid decimal amount in " + q + "." :
        n < model.raised ? "The total must include at least " + money(model.raised) + " with your deposit." :
        !result ? "This sale stops at " + money(l.hard) + "." : "";
      issue(end,"lDemandError",error);
      el("lPayout").hidden = !!error;
      el("lDemandValue").textContent = result ? money(n) : "—";
      price.hidden = !setPrice || !!error;
      for (const b of el("lLevels").children) b.setAttribute("aria-pressed",String(!!result && BigInt(b.value) === n));
      if (!result) return;
      selected = n;
      if (!typing) end.value = decimal(n);
      if (n > ceiling) ceiling = n;
      const span = ceiling - model.raised;
      range.value = span ? String(((n-model.raised)*1000n+span/2n)/span) : "0";
      range.setAttribute("aria-valuetext", money(n) + " at close");
      const { tokens, back, used, refundFee, tokenFee, failed } = result;
      const status = failed ? "Below the soft cap" : n > l.hard ? "Pro rata above the hard cap" :
        l.terms.fill && n === l.hard ? "Hard cap reached" : "Soft cap met";
      const width = Number(used * 10000n / model.total) / 100;
      el("lPayout").innerHTML = `<div class="my-status-line"><b>${status}</b><span>${share(model.total,n)} of deposits</span></div>
        <div class="my-results">
          <div><span>Your tokens</span><strong>${fmt(tokens,l.decimals)} ${symbol}</strong></div>
          <div><span>Refund to claim</span><strong>${money(back)}</strong></div>
        </div>
        <div class="my-split" aria-hidden="true"><i style="width:${width}%"></i></div>
        <div class="my-status-line"><span>${money(used)} used</span><span>${money(model.total-used)} refundable${refundFee?" before fees":""}</span></div>
        ${failed ? `<small>Another ${money(l.soft-n)} would be needed to launch.</small>` : !tokens ?
          "<small>This allocation rounds to zero after fees and receipt rounding.</small>" : ""}
        ${refundFee ? `<small>Your refund includes a deduction of ${money(refundFee)} in transfer fees.</small>` : ""}
        ${tokenFee ? `<small>Token amount after a transfer fee of ${fmt(tokenFee,l.decimals)} ${symbol}.</small>` : ""}`;
    };
    end.oninput = () => choose(quoteInput(end.value,d),true);
    range.oninput = () => choose(model.raised + (ceiling-model.raised)*BigInt(range.value)/1000n);
    if (setPrice) price.onclick = () => setPrice(selected);
    function update() {
      const raw = input.value.trim();
      const request = raw ? quoteInput(raw,d) : receipts.length ? 0n : null;
      model = request == null ? null : personalOutcomes(l,receipts,request);
      const room = model?.remaining == null ? null : quoteGross(l,model.remaining);
      const error = !model ? (raw ? "Use a decimal point and check the number of decimal places." : "Enter a contribution to start.") :
        model.error === 23 ? room === 0n ? "Wallet limit reached. Clear the amount to see your current position." :
          room == null ? "Above the current wallet limit." : "Your wallet can add up to " + money(room) + "." :
        model.error === 8 ? min == null ? "The transfer fee leaves too little for the minimum deposit." :
          room != null && room < min ? "Enter exactly " + money(room) + " to fill the remaining allowance." :
          "Minimum " + money(min) + "." :
        model.error === 21 ? "This deposit no longer fits under the hard cap." :
        model.error ? "Enter a positive amount within the sale limits." : "";
      issue(input,"lAmountError",error);
      end.disabled = el("lForecast").hidden = !!error;
      if (error) { end.value = ""; issue(end,"lDemandError",""); return; }
      const {total,previous,raised,transferFee,retained,remainingAfter,rows} = model;
      el("lCredit").innerHTML = `<div class="my-total"><span>Your total</span><b>${money(total)}</b></div>
        ${previous ? `<small>Includes ${money(previous)} already contributed.</small>` : ""}
        ${transferFee ? `<small>Transfer fee · ${money(transferFee)}. Caps use your net contribution.</small>` : ""}
        ${retained ? `<small>${money(retained)} stays in your wallet because the sale stops at its maximum.</small>` : ""}
        ${l.walletCap ? `<small>Wallet limit${l.walletCapBps ? " after deposit" : ""} ${money(walletCapAt(l,raised))} · ${money(remainingAfter)} remaining</small>` : ""}`;
      const points = [rows[1],rows[0],...rows.slice(2)].filter((x,i,a)=>!x.passed && a.findIndex(y=>y.demand===x.demand)===i);
      el("lTable").closest("details").hidden = points.length < 2;
      el("lLevels").innerHTML = points.map(p=>`<button type="button" value="${p.demand}">${p.label}</button>`).join("");
      for (const b of el("lLevels").children) b.onclick = () => choose(BigInt(b.value));
      el("lTable").innerHTML = `<table><thead><tr><th scope="col">Total raised</th><th scope="col">Your tokens</th><th scope="col">${q} back</th></tr></thead>
        <tbody>${points.map(row=>`<tr${row.demand===raised?' class="my-current"':""}>
          <th scope="row">${row.label}<span>${money(row.demand)}</span></th>
          <td><span class="my-kind" aria-hidden="true">Your tokens</span><span class="my-value">${fmt(row.tokens,l.decimals)}</span></td>
          <td><span class="my-kind" aria-hidden="true">${q} back</span><span class="my-value">${fmt(row.back,d)}</span></td></tr>`).join("")}</tbody>
      </table>`;
      el("lFallback").textContent = "“With you” includes your deposit and the current raise. If the minimum is missed or settlement times out, your estimated refund is " +
        money(model.failureRefund) + ". Each receipt rounds separately." +
        (l.pump ? " Estimates use the Pump.fun curve at each total." : "") +
        (l.transferFee || l.quoteInfo?.transferFee ? " Transfer fees use current rates and can change." : "") +
        " Network fees and account rent are excluded.";
      ceiling = model.upper;
      range.disabled = raised === ceiling;
      choose(raised);
    }
    input.oninput = () => {
      if (!connected) {
        if (samples.size >= 24 && !samples.has(key)) samples.delete(samples.keys().next().value);
        samples.set(key,input.value);
      }
      update();
    };
    update();
    return amount => { input.value = amount; update(); };
  }
  return {body,bind};
}
