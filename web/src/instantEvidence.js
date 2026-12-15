import {instantBuilds} from "./instantBuilds.js";

export const instantSource = {
  revision:"c4f6958c0fa75a9cee4a66bb05bd69863a24c5ce",
  runner:"9d5cb88c7c1091add98f22d58ada76aebc5e3e37",
  guide:"https://github.com/Lean-Client/lean-launch/blob/9d5cb88c7c1091add98f22d58ada76aebc5e3e37/INSTANT.md",
  manifest:"build/INSTANT-SHA256SUMS",
  status:"Lean checks the opening time, 24-hour to 30-day contribution window, deadline and token allocation when the source checks succeed.",
  assumptions:"The timing checks assume the supplied chain clock. Allocation uses the supplied spendable amount.",
  limits:"These checks exclude the full announcement, compiler, bytecode, settlement, claims and external programs."
};

const releases = {
  2:["GxWQ4FTw6kgvrz159aeK3MEf7wHmUPyn3WEp2ffZTG6C","cpmm"],
  3:["5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq","damm"],
  4:["FpnV6qn7CRAUhQc4Fg5mQD3yUMQtfFF12tQz1FUuynuy","creator"],
  5:["ArnRnxywPpBsQSKDJK2qZ7R9N4ejL7A3aASnNGfPwnAQ","dlmm"],
};

export function instantBuildFor(cluster, p) {
  if (cluster !== "mainnet-beta" || !p?.scheduled || p.instant !== true || p.customSplit !== true) return null;
  const info = releases[p.venue], build = instantBuilds[p.venue];
  return info && p.program === info[0] && p.size === build[0] && p.build === build[1]
    ? {...p, walletCaps:true, file:"build/lean_launch_instant_"+info[1]+".so"} : null;
}
export function instantSourceFor(cluster,p,facts) {
  return instantBuildFor(cluster,p) && facts?.frozen === true && facts.match === true && !facts.problem && !facts.authority ? instantSource : null;
}
