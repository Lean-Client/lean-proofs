import {splitBuilds} from "./splitBuilds.js";

export const splitSource = {
  revision:"ceab4d03d48d27b50e239faac96bb4fb71572347",
  runner:"95a6d795e6d1369ea5c0fa2baab80bdbe427bbf4",
  guide:"https://github.com/Lean-Client/lean-launch/blob/95a6d795e6d1369ea5c0fa2baab80bdbe427bbf4/SPLIT.md",
  manifest:"build/SPLIT-SHA256SUMS",
  status:"Lean checks the total allocation, token floors, team ceiling, quote constraints and timing when the terms checker succeeds.",
  assumptions:"The checker uses the supplied spendable amount. Separate arithmetic lemmas model percentage rounding and conservation.",
  limits:"These checks exclude the full announcement, JavaScript, compiler, settlement, claims and external programs."
};

const releases = {
  2:["37AZS8wv4YfvnLSbNXwwsNJqSzPfT9ce5nQD67TgH15Z","cpmm"],
  3:["9NEgTJH6AD3deyLiWstiSPJ81whV5FArjpXXmkV83fbs","damm"],
  4:["EzainJbdmVDDM7Kryf9NY9BBBP3By43Xs3XQM4tBxdsh","creator"],
  5:["BWLiF79J2z9xPyeeqwW9nuC6pytSEJ6goCcT8idsVw9B","dlmm"],
};

export function splitBuildFor(cluster, p) {
  if (cluster !== "mainnet-beta" || !p?.scheduled || p.customSplit !== true) return null;
  const info = releases[p.venue], build = splitBuilds[p.venue];
  return info && p.program === info[0] && p.size === build[0] && p.build === build[1]
    ? {...p, walletCaps:true, file:"build/lean_launch_split_"+info[1]+".so"} : null;
}
export function splitSourceFor(cluster,p,facts) {
  return splitBuildFor(cluster,p) && facts?.frozen === true && facts.match === true && !facts.problem && !facts.authority ? splitSource : null;
}
