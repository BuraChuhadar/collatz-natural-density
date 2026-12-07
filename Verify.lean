import Lean
import Lean.Replay

/-!
# Independent C++ Kernel Replay & Axiom Verifier (`Verify.lean`)

Run after `lake build`:
```bash
lake env lean --run Verify.lean
```

This script independently verifies the compiled `.olean` artifacts of the entire repository:
1. Confirms zero external dependencies (only Lean core `Init.*` / `Std.*` and `CollatzMoonshot.*`).
2. Confirms zero custom `axiom` declarations, zero project `opaque` declarations, and zero `unsafe`
   declarations across all `CollatzMoonshot.*` modules.
3. Re-typechecks **every constant** in the entire repository from scratch inside a clean Lean-core-only
   kernel environment using `Lean.Kernel.Environment.replay` (the same C++ kernel replay API underlying
   `lean4checker`).
4. Verifies inside the freshly replayed `Kernel.Environment` that every headline theorem in
   `IndependentAudit` depends strictly on Lean's three standard axioms:
   `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
   zero `Lean.trustCompiler`).
5. Exits with code `1` if any check fails.
-/

open Lean

private def isProjectModule (m : Name) : Bool :=
  match m.getRoot with
  | `CollatzMoonshot => true
  | _ => false

private def log (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def collectKernelDeps (kenv : Kernel.Environment) (roots : Array Name) :
    (Array Name × Array Name × Array Name × Array Name × Nat) := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut axioms : Std.HashSet Name := {}
  let mut opaques : Std.HashSet Name := {}
  let mut unsafes : Std.HashSet Name := {}
  let mut missing : Std.HashSet Name := {}
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if visited.contains name then
      continue
    visited := visited.insert name
    match kenv.find? name with
    | none =>
      missing := missing.insert name
    | some cinfo =>
      if cinfo.isUnsafe then
        unsafes := unsafes.insert name
      match cinfo with
      | .axiomInfo _ =>
        axioms := axioms.insert name
      | .opaqueInfo _ =>
        opaques := opaques.insert name
      | _ => pure ()
      for dep in cinfo.getUsedConstantsAsSet.toList do
        if !visited.contains dep then
          stack := stack.push dep
  return (axioms.toArray, opaques.toArray, unsafes.toArray, missing.toArray, visited.size)

def main : IO UInt32 := do
  log "=== Collatz Natural-Density Formalization: Independent Kernel Verification ==="
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `CollatzMoonshot.StatementCheck }] {} (loadExts := false)

  let modNames := env.header.moduleNames
  let mut projectMods : Array Name := #[]
  let mut stdImports : Array Import := #[]
  let mut nonCoreExternal : Array Name := #[]

  for i in [:modNames.size] do
    let m := modNames[i]!
    if isProjectModule m then
      projectMods := projectMods.push m
    else
      stdImports := stdImports.push { module := m }
      let r := m.getRoot
      if r != `Init && r != `Std then
        nonCoreExternal := nonCoreExternal.push m

  log s!"[1/4] Loaded {modNames.size} modules ({projectMods.size} project modules, {stdImports.size} Lean core modules)."
  if !nonCoreExternal.isEmpty then
    log s!"FAIL: Unexpected non-core external modules: {nonCoreExternal.toList}"
    return 1

  let mut allProjectConsts : Std.HashMap Name ConstantInfo := {}
  let mut projectConstNames : Array Name := #[]
  let mut customAxioms : Array Name := #[]
  let mut opaqueDecls : Array Name := #[]
  let mut unsafeDecls : Array Name := #[]

  for (name, cinfo) in env.constants.map₁.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      let m := modNames[idx.toNat]!
      if isProjectModule m then
        allProjectConsts := allProjectConsts.insert name cinfo
        projectConstNames := projectConstNames.push name
        match cinfo with
        | .axiomInfo _ => customAxioms := customAxioms.push name
        | .opaqueInfo _ => opaqueDecls := opaqueDecls.push name
        | _ => pure ()
        if cinfo.isUnsafe then
          unsafeDecls := unsafeDecls.push name
    | none => pure ()

  log s!"[2/4] Scanned {projectConstNames.size} constants across {projectMods.size} project modules:"
  log s!"      custom axioms = {customAxioms.size}, project opaques = {opaqueDecls.size}, project unsafes = {unsafeDecls.size}"
  if !customAxioms.isEmpty || !opaqueDecls.isEmpty || !unsafeDecls.isEmpty then
    log s!"FAIL: Forbidden declarations found: axioms={customAxioms.toList}, opaques={opaqueDecls.toList}, unsafes={unsafeDecls.toList}"
    return 1

  log s!"[3/4] Replaying ALL {projectConstNames.size} project constants from scratch via Lean.Kernel.Environment.replay..."
  let t0 ← IO.monoMsNow
  let baseEnv ← importModules stdImports {} (loadExts := false)
  let replayedEnv ← Lean.Kernel.Environment.replay allProjectConsts baseEnv.toKernelEnv
  let t1 ← IO.monoMsNow
  log s!"      KERNEL REPLAY PASSED in {t1 - t0} ms!"

  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets := #[
    `IndependentAudit.tao_natural_density,
    `IndependentAudit.superpoly_natural_density,
    `IndependentAudit.bitLen_natural_density_superpoly,
    `IndependentAudit.iterated_bitLen_natural_density_superpoly,
    `IndependentAudit.tao_log_density,
    `IndependentAudit.log_density_zero_implies_nat_density_zero,
    `IndependentAudit.reachesOne_log_density_iff_nat_density,
    `IndependentAudit.quasipoly_natural_density,
    `IndependentAudit.short_interval_superpoly_contraction,
    `IndependentAudit.power_short_interval_superpoly_contraction,
    `IndependentAudit.short_interval_quasipoly_contraction,
    `IndependentAudit.short_interval_future_minima_ballot_three_halves,
    `IndependentAudit.short_interval_minimal_counterexample_ballot_three_halves,
    `IndependentAudit.divergent_tower_local_gap_ballot
  ]

  log "[4/4] Auditing transitive axioms inside freshly replayed Kernel.Environment:"
  let mut failed := false
  for t in targets do
    match replayedEnv.find? t with
    | none =>
      log s!"  FAIL: Target {t} missing from replayed kernel environment!"
      failed := true
    | some _ =>
      let (ax, _op, us, mi, vis) := collectKernelDeps replayedEnv #[t]
      let badAx := ax.toList.filter (fun a => !allowedAxioms.contains a)
      let axSorted := (ax.map (·.toString)).qsort (· < ·)
      if !badAx.isEmpty || !us.isEmpty || !mi.isEmpty then
        log s!"  FAIL {t}: badAxioms={badAx}, unsafes={us.toList}, missing={mi.toList}"
        failed := true
      else
        log s!"  PASS {t} ({vis} constants) -> axioms={axSorted.toList}"

  let mut skippedNonVm : Array Name := #[]
  let mut kernelProjectConsts : Array Name := #[]
  for n in projectConstNames do
    if (replayedEnv.find? n).isSome then
      kernelProjectConsts := kernelProjectConsts.push n
    else
      if !n.toString.endsWith "._unsafe_rec" then
        skippedNonVm := skippedNonVm.push n

  if !skippedNonVm.isEmpty then
    log s!"FAIL: Non-VM constants missing after kernel replay: {skippedNonVm.toList}"
    failed := true

  let (allAx, _allOp, allUs, allMi, allVis) := collectKernelDeps replayedEnv kernelProjectConsts
  let badAllAx := allAx.toList.filter (fun a => !allowedAxioms.contains a)
  if !badAllAx.isEmpty || !allUs.isEmpty || !allMi.isEmpty then
    log s!"FAIL: Repository-wide scan found badAxioms={badAllAx}, unsafes={allUs.toList}, missing={allMi.toList}"
    failed := true
  else
    let allAxSorted := (allAx.map (·.toString)).qsort (· < ·)
    log s!"  PASS REPOSITORY-WIDE ({kernelProjectConsts.size} kernel project constants, {allVis} visited) -> axioms={allAxSorted.toList}"

  if failed then
    log "=== VERIFICATION FAILED ==="
    return 1
  else
    log "=== ALL CHECKS PASSED ==="
    return 0
