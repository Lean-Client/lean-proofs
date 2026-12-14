// Mainnet DLMM adapter and coverage. Verify the external deployment separately.
export const dlmmSource = {
  revision:"751e9230c81adf9f8b72f05765c2d04fd34be96e",
  guide:"https://github.com/Lean-Client/lean-launch/blob/751e9230c81adf9f8b72f05765c2d04fd34be96e/DLMM.md",
  manifest:"build/DLMM-SHA256SUMS",
  status:"Lean source checks cover the wide product, opening price comparison, bin-array span, distribution totals and base fee encoding.",
  assumptions:"The price check uses positive token amounts and the venue’s Q64.64 prices. Settlement requires the tested Meteora deployment slot.",
  limits:"These results do not cover the compiler, CPI execution, all withdrawal paths or the external DLMM implementation."
};
const release = {program:"67zSVtU5rhNDFMgDqFxuUeLHsdKMmLW5hbTZoPVi9jwt",
  venue:5, walletCaps:true, size:101144, build:"6d3cb26869fc27d7d7daca7e596ea0df5aca7175260b3eb3ec2511aa37f3608e",
  file:"build/lean_launch_dlmm.so"};
export function dlmmBuildFor(cluster,p) {
  return cluster==="mainnet-beta" && p?.scheduled===true && p.venue===5 && p.program===release.program &&
    p.build===release.build && p.size===release.size ? release : null;
}
export function dlmmSourceFor(cluster,p,facts) {
  return dlmmBuildFor(cluster,p) && facts?.frozen===true && facts.match===true && !facts.problem && !facts.authority ? dlmmSource : null;
}
