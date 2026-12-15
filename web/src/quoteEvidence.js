import {quoteBuilds} from "./quoteBuilds.js";

export const quoteSource = {
  revision:"cdabef47cbdeb01df5766393008ba62d34962fe2",
  runner:"a30245b04b058fa30e3de72fc31113848cb6188f",
  guide:"https://github.com/Lean-Client/lean-launch/blob/a30245b04b058fa30e3de72fc31113848cb6188f/QUOTE.md",
  manifest:"build/QUOTE-SHA256SUMS",
  status:"Lean source checks cover selected mint, vault, fee recipient and minimum liquidity rules.",
  assumptions:"The checks use the supplied account data and token program behavior. Independently verify the mint address and its authorities.",
  limits:"They exclude the full launch flow, compiler, deployed bytecode, exchange rate and external programs."
};

const releases = {
  2:["5XiJXq8mK4BEfEwg5RwFi2TgbA1XSAMbFntVpTxMHmAo","cpmm"],
  3:["88gNoDFRZaEYUuif8oXqbeAF8gxtNgQBqwyMSZvwNZFn","damm"],
  4:["CFwz4jvPshhhRHYw2ZjcKHyis9k3kwtypdqUAWhuBgES","creator"],
  5:["4YKAW6raRYzvARoMnQJYatactzJza19CfQadfmgijKTp","dlmm"],
};

export function quoteBuildFor(cluster, p) {
  if (cluster !== "mainnet-beta" || !p?.scheduled || p.extendedQuote || p.customQuote !== true || p.instant !== true || p.customSplit !== true) return null;
  const info = releases[p.venue], build = quoteBuilds[p.venue];
  return info && p.program === info[0] && p.size === build[0] && p.build === build[1]
    ? {...p, walletCaps:true, file:"build/lean_launch_quote_"+info[1]+".so"} : null;
}
export function quoteSourceFor(cluster,p,facts) {
  return quoteBuildFor(cluster,p) && facts?.frozen === true && facts.match === true && !facts.problem && !facts.authority ? quoteSource : null;
}
