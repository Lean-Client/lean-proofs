// A package can attach program.so to any proposition. Only the checker signs
// a relation between the proposition and that build (DESIGN.md §9.4).
// When the server has a registry, require a known slot in that registry too.
export function proofSubject(pf, buildHash, registry) {
  const model = Array.isArray(pf?.flags) && pf.flags.includes("MODEL_LEVEL");
  const fallback = model ? "model" : "custom";
  if (pf?.kind !== "preflight" || pf.result !== "ok" || typeof pf.standard !== "string" || !pf.standard ||
      typeof pf.slot !== "string" || !pf.slot) return fallback;
  if (registry !== undefined) {
    const standard = pf.standard === registry?.id ? registry : registry?.superseded?.[pf.standard];
    if (!Object.hasOwn(standard?.slots || {}, pf.slot)) return fallback;
  }
  if (pf.level === "source" || pf.level === "model") return pf.level;
  return pf.level === "bytecode" && !model && buildHash && pf.build_hash === buildHash ? "bytecode" : fallback;
}
