import {lpProofLink} from "./lpPolicy.js";
import {FINALIZED} from "./launch.js";

// Proof of a restriction on the LP controller and a venue's own lock are
// distinct. Never remove the original terms or imply all fees are claimable.
export function lpEvidence(l){
  const p=l.lpProof;
  if(!p || !["no-sign","fees"].includes(p.policy) || p.sale!==l.key || p.recipient!==l.terms.lpDest || l.terms.lpLock!==1 ||
    p.program!==(l.lpToProtocol?l.protocol?.program:l.lpProgram?.program) ||
    !Number.isFinite(p.observedAt) || Math.abs(Date.now()/1000-p.observedAt)>90 ||
    (l.state===FINALIZED ? p.stage!=="custody"||!p.position : p.stage!=="announced"))return null;
  const fees=p.policy==="fees", pending=p.stage==="announced";
  const label=pending?"Proof · Custody pending":fees?"Fee calls only":"No LP signing";
  const scope=fees?"In the sBPF model, the controller can request the LP signature only on a direct venue fee claim.":
    "In the sBPF model, the controller cannot request the LP signature in a call to another program.";
  const status=pending?"The sale has not settled. Position custody is still pending.":
    "The position NFT is held by the program’s address, with no delegate or close authority.";
  return {p,label,scope,status,pending,fees};
}

export function lpDisclosure(l,esc,acct){
  const e=lpEvidence(l), url=lpProofLink(l);
  const guide=url?`<a href="https://leanclient.app/docs?lp=${esc(l.key)}&amp;policy=${e?.p.policy==="fees"?"fees":"no-sign"}#lp-proofs" target="_blank" rel="noopener noreferrer">LP proof guide ↗</a>`:"";
  if(!e)return url?`<div class="ho-links"><a href="${esc(url)}">Prove LP restrictions →</a>${guide}</div>`:"";
  const {p,scope,status,fees}=e;
  return `<section class="ho-proof">
    <b>${fees?"Conditional proof · Fee calls only":"Verified proof · No LP signing"}</b>
    <p>${scope} ${status}</p>
    <p>The launch itself does not lock this LP. The proof depends on the Solana runtime and token and venue rules.${p.venueFrozen?"":" The venue can be upgraded."}${fees?" Fee destinations and the venue’s handling of calls are outside this proof.":""}</p>
    ${p.position?`<p>Position ${acct(p.position.position,"mainnet-beta")} · ${esc(p.position.units)} liquidity units. ${p.position.atLeastOpening===true?"At least the calculated opening units remain.":"The opening amount was not independently verified."} Past withdrawals are not checked.</p>`:""}
    <div class="ho-links"><a href="https://leanclient.app/proofs/${esc(p.id)}">Inspect proof ↗</a>
      <a href="${esc(lpProofLink(l,p.policy))}">Rebuild statement ↗</a>${guide}<span>Finalized slot ${esc(String(p.slot))}</span></div>
  </section>`;
}
