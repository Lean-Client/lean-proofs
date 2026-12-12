import { isKey } from "./market.js";
import { Buffer } from "buffer";

// Never merge arbitrary link data into the wizard (especially acknowledgement,
// transaction state, issued mints, wallet, or protocol handover settings).
export function readDraft(hash, cluster) {
  if (!/^#draft=[A-Za-z0-9_-]{1,8192}$/.test(hash)) throw Error("Invalid draft");
  const d = JSON.parse(Buffer.from(hash.slice(7).replaceAll("-", "+").replaceAll("_", "/"), "base64").toString());
  const str = v => typeof v === "string" && v.length <= 512 && !/[\x00-\x1f<>"]/.test(v);
  const addr = v => str(v) && isKey(v);
  const num = v => str(v) && /^\d+(\.\d+)?$/.test(v) && Number.isFinite(+v);
  const time = v => Number.isSafeInteger(v) && v > 0 && v < 4102444800;
  const local = t => {
    const value = new Date((t - new Date(t*1000).getTimezoneOffset()*60)*1000).toISOString().slice(0,19);
    if (new Date(value).getTime() !== t*1000) throw Error("Ambiguous local time");
    return value;
  };
  if (d?.v !== 1 || d.cluster !== cluster || ![1,2,3].includes(d.venue) ||
      ![0,1].includes(d.fill) || ![0,1,2].includes(d.lp) || !["me","other"].includes(d.lpTo) ||
      !time(d.start) || !time(d.end) || d.end <= d.start ||
      ![d.anti,d.dyn,d.qOnly].every(v => typeof v === "boolean") ||
      ![d.teamPct,d.soft,d.hard,d.dfee,d.aStart,d.aMin].every(num) ||
      (d.team !== "" && !addr(d.team)) || (d.lpOther !== "" && !addr(d.lpOther)) ||
      (d.lpTo === "other" && !addr(d.lpOther)) || (d.tier !== null && !addr(d.tier))) throw Error("Invalid terms");
  const { teamPct,team,soft,hard,venue,fill,lp,lpTo,lpOther,tier,dfee,anti,aStart,aMin,dyn,qOnly } = d;
  const out = { teamPct,team,soft,hard,venue,fill,lp,lpTo,lpOther,tier,dfee,anti,aStart,aMin,dyn,qOnly,
    start: local(d.start), end: local(d.end), len: d.end-d.start, openPick: null, lenPick: null };
  if (d.tm === undefined && addr(d.mint)) return { ...out, mint: d.mint, tm: { mode: "old" } };
  const { mode,name,symbol,uri,decimals,supply } = d.tm || {};
  if (d.mint !== undefined || mode !== "new" || ![name,symbol,uri].every(str) || !num(decimals) || !num(supply)) throw Error("Invalid token");
  return { ...out, tm: { mode,name,symbol,uri,decimals,supply } };
}
