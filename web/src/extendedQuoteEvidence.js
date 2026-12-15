import {extendedQuoteBuilds} from "./extendedQuoteBuilds.js";

export const extendedQuoteSource = {
  revision:"9c9ddc1cf6844ccb4cf77236b940d1f73337b1c3",
  runner:"47e1a3a50b92ab03a1b55b26bb1747117ae5fc83",
  guide:"https://github.com/Lean-Client/lean-launch/blob/47e1a3a50b92ab03a1b55b26bb1747117ae5fc83/EXTENDED-QUOTE.md",
  manifest:"build/EXTENDED-QUOTE-SHA256SUMS",
  status:"Lean source checks cover selected mint, vault, transfer credit, signed excess consent and hook account rules.",
  assumptions:"The checks use the supplied account data and token program behavior. Independently verify the mint address and its authorities.",
  limits:"They exclude the full launch flow, compiler, deployed bytecode, exchange rate, hook behavior and future transfers."
};

const releases = {
  4:["3c9LT6hB32ddjXBZTsYM5rRKK2A3s7YCTCz8VtDYYtKU","creator"],
};

export function extendedQuoteBuildFor(cluster, p) {
  if (cluster !== "mainnet-beta" || !p?.scheduled || p.extendedQuote !== true || p.customQuote !== true || p.instant !== true || p.customSplit !== true) return null;
  const info = releases[p.venue], build = extendedQuoteBuilds[p.venue];
  return info && p.program === info[0] && p.size === build[0] && p.build === build[1]
    ? {...p, walletCaps:true, file:"build/lean_launch_extended_quote_"+info[1]+".so"} : null;
}
export function extendedQuoteSourceFor(cluster,p,facts) {
  return extendedQuoteBuildFor(cluster,p) && facts?.frozen === true && facts.match === true && !facts.problem && !facts.authority ? extendedQuoteSource : null;
}
