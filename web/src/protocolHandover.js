// The launch records a destination and permissions at settlement. Current SPL
// authorities, executable identity and independent build evidence are separate.
import { FINALIZED, RECLAIMED, refundable } from "./launch.js";
import { CPMM, split } from "./launchverify.js";
import {lpEvidence,lpDisclosure} from "./lpDisclosure.js";
import { icon } from "./ui.js";

export const noHandover = (l, now) => l.state === RECLAIMED ||
  (now != null && refundable(l, now));

export const pendingLP = l => l.venue === CPMM && l.state === FINALIZED &&
  l.terms.lpLock !== 2 && !l.raw.lpDone;

// Keep these states in sync with the token controls in the verification panel.
export function protocolMint({ l, mint, auth, now }) {
  const current = mint?.mintAuthority;
  if (current !== null && !current) return ["none", "Unknown", "The mint could not be read."];
  if (l.invalidProtocolDestination && current && (current === l.protocol.destination || l.mintMode === 1 && !noHandover(l,now)))
    return ["bad", "Check destination", "Program control of the mint authority destination could not be established."];
  if (l.mintMode === 1 && !noHandover(l, now) && l.state !== FINALIZED) {
    if (current !== auth) return ["bad", "Authority differs", "The launch address does not hold the expected mint authority. Check the mint before contributing."];
    return ["warn", "Pending protocol handover", "Fair Launch holds mint authority until settlement. The receiving code determines whether new tokens can be issued."];
  }
  if (current === null) return ["good", "Revoked", "The mint no longer has an authority to issue tokens."];
  if (current === auth && noHandover(l, now)) return ["none", "Held by Fair Launch", "The sale ended without a handover."];
  if (l.mintMode !== 0 && current === l.protocol.destination) return ["info", "Protocol-controlled", "The program address holds mint authority. Issuance depends on its code."];
  if (l.mintMode === 0) return ["bad", "Authority differs", "The token still has a mint authority despite the revocation in the launch terms."];
  return ["warn", l.mintMode === 1 ? "Authority changed" : "Authority retained", "This mint has an active authority outside the protocol destination. Additional issuance is possible."];
}

export function handoverChecks(r) {
  const { l, proto } = r;
  const unread = !proto || proto.unavailable;
  const invalid = !unread && !!proto.problem;
  const upgrade = invalid ? ["bad", "Program check failed"] :
    unread || typeof proto.frozen !== "boolean" ? ["none","Unavailable"] :
    proto.frozen && !proto.authority ? ["good","Revoked"] : ["bad","Upgradeable"];
  const hash = !proto?.hash || unread || invalid ? ["none","Unavailable"] :
    proto.hash === l.protocol.hash ? ["good","Matches pinned deployment"] : ["bad","Hash differs"];
  return { upgrade, hash, mint: protocolMint(r) };
}

const builds = {
  verified:["good", "Verified"],
  mismatch:["bad", "Build differs"],
  unverified:["warn", "Unverified"],
  unavailable:["none", "Unavailable"],
  pending:["none", "Checking…"],
};

function liquidity(l, failed) {
  if (failed) return ["none", "No pool opened"];
  if (l.terms.lpLock === 2) return ["none", l.state === FINALIZED ? "Burn recorded" : "Burn at launch"];
  if (pendingLP(l))
    return ["warn", l.terms.lpLock === 1 ? "Transfer pending" : "Lock pending"];
  if (l.terms.lpLock === 0) return ["info", l.lpToProtocol ? "Lock with protocol fee rights" : l.state === FINALIZED ? "Lock recorded" : "Lock at launch"];
  const proof=lpEvidence(l);
  if(proof)return ["info",proof.label];
  return l.lpToProtocol ? ["info", "Protocol-managed (unlocked)"] : ["warn", "Unlocked to a wallet"];
}

export function handoverHtml(r, buildStatus, {esc, fmt, pct, qsym, acct, dirLink}) {
  const {l,cluster:c} = r, p=l.protocol, settled=l.state === FINALIZED, failed=noHandover(l,r.now);
  const {upgrade,hash,mint}=handoverChecks(r);
  const lp=liquidity(l,failed), build=builds[buildStatus] || builds.unavailable;
  const conflict=l.invalidProtocolDestination ? ["bad","Invalid destination"] :
    [upgrade,hash,mint,build].find(([tone])=>tone==="bad");
  const missing=upgrade[0]==="none" || hash[0]==="none" || mint[0]==="none" && !failed;
  const state=conflict?"failed":missing?"unknown":"normal";
  const observed=Number.isFinite(r.now) ? new Date(r.now*1000).toISOString().slice(11,19)+" UTC" : null;
  const pending=pendingLP(l);
  const share=pct(l.tProtocol,l.tPresale+l.tPool+l.tTeam+l.tProtocol);
  const quote=qsym(l);
  const tokenLine=l.tProtocol ? fmt(l.tProtocol,l.decimals)+" "+(r.name?.symbol || "tokens")+" ("+share+")" : "No tokens";
  const quoteLine=settled ? fmt(split(l).protocol,l.quoteDecimals)+" "+quote :
    pct(9500n-l.poolBps,10000n)+" of accepted "+quote;
  const allocation=failed ? "None transferred" : tokenLine;
  const brief = failed ? "Sale ended without a transfer" : [
    l.tProtocol ? share+" of tokens" : null,
    l.poolBps < 9500n ? pct(9500n-l.poolBps,10000n)+" of raise" : null,
    l.lpToProtocol ? pending || lpEvidence(l) ? lp[1] : l.terms.lpLock === 1 ? "Unlocked LP" : "LP fees" : null,
    l.mintMode === 1 ? (mint[1]==="Revoked" ? "Mint revoked" : "Mint authority") : null,
  ].filter(Boolean).join(" · ");
  const badge = conflict || (missing ? ["none", "Checks incomplete"] :
    buildStatus==="verified" ? ["good","Build verified"] :
    buildStatus==="unverified" ? ["warn","Unverified build"] :
    buildStatus==="pending" ? ["none","Checking build…"] : ["none","Build unavailable"]);
  const row=(id,label,[tone,value])=>`<div data-handover="${id}"><dt>${label}</dt><dd data-tone="${tone}">${esc(value)}</dd></div>`;
  const status=l.invalidProtocolDestination ? "The recipient does not match a valid program address for the recorded seed and bump. Do not assume the program controls it." :
    conflict ? (!settled && !failed && (hash[0]==="bad" || upgrade[0]==="bad") ?
    "Settlement requires a frozen program with the pinned hash. If settlement fails, refunds open at the deadline." :
    "Review the discrepancy below before proceeding.") :
    missing ? "Some checks could not be completed. Recheck before contributing." : "";
  return `<details id="lHandover" class="handover" data-state="${state}"${conflict?" open":""}>
    <summary>
      <span class="ho-mark">${icon(conflict?"warning":"handover")}</span>
      <b>Protocol handover</b><span class="ho-brief">${esc(brief || "Program linked")}</span>
      <span class="ho-badge" data-tone="${badge[0]}">${esc(badge[1])}</span>${icon("down")}
    </summary>
    <div class="ho-body">
      ${status ? `<p class="ho-notice">${status}</p>` : ""}
      <dl>
        ${row("upgrade","Upgrade authority",upgrade)}
        ${row("hash","Program hash",hash)}
        ${row("mint","Mint authority",mint)}
        ${row("liquidity","Liquidity at launch",lp)}
        ${row("allocation","Protocol allocation",["plain",allocation])}
        ${row("funds",settled?"Funds transferred":"Direct share of raise",["plain",failed?"None":quoteLine])}
        ${row("build","Reproducible build",build)}
        ${observed ? row("time","Sale read at",["plain",observed]) : ""}
      </dl>
      <div class="ho-notes">
        <p>${esc(mint[2])}${r.mint?.mintAuthority?" Current authority "+acct(r.mint.mintAuthority,c)+".":""}</p>
        ${pending ? "<p>Fair Launch still holds the LP position. A separate transaction must complete the announced transfer or lock.</p>" :
          !failed && !lpEvidence(l) && l.lpToProtocol && l.terms.lpLock===1 ? `<p>${settled?"The program received LP withdrawal rights at settlement. The position may have moved since then.":"If the sale settles, the program receives an unlocked LP position."} Its code governs withdrawals.</p>`:""}
        <p>${buildStatus==="verified"?"Solana Verify reports a matching source build. ":buildStatus==="mismatch"?"The registered build differs from the deployed program. ":buildStatus==="unverified"?"Solana Verify has no matching build on record. ":""}The pinned hash identifies the program bytes. Fair Launch proofs do not cover the receiving program’s behavior.</p>
      </div>
      <div class="ho-links"><span>Program ${acct(p.program,c)}</span><span>Destination ${acct(p.destination,c)}</span>
        ${dirLink(p.program,c,"Proof directory ↗")}
        ${c==="mainnet-beta"?`<a href="https://verify.osec.io/status/${esc(p.program)}" target="_blank" rel="noopener noreferrer">Build record ↗</a>`:""}
      </div>
      ${!failed && c==="mainnet-beta" ? lpDisclosure(l,esc,acct) : ""}
      <div class="ho-pin">Seed / bump <code>${esc(new TextDecoder().decode(p.seed) || "(none)")} / ${esc(String(p.destBump))}</code></div>
      ${r.proto?.authority ? `<div class="ho-pin">Upgrade authority ${acct(r.proto.authority,c)}</div>`:""}
      <div class="ho-pin">Pinned SHA-256 <code>${esc(p.hash)}</code></div>
      ${hash[0]==="bad"?`<div class="ho-pin">On-chain SHA-256 <code>${esc(r.proto.hash)}</code></div>`:""}
    </div></details>`;
}
