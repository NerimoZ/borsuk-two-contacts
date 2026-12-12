import Lean

/-!
Replay a freshly built module into its imports and check the union of axiom
dependencies of ALL module constants. This file is outside the proof.
The implementation of the kernel is Lean's own.
-/

open Lean

/-- Follow only edges within the proof module, including proof bodies. -/
def proofPath (defs : Std.HashMap Name ConstantInfo) (root : Name)
    (required forbidden : List Name) : IO Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  for _ in [:defs.size + 1] do
    if todo.isEmpty then break
    let mut next := #[]
    for n in todo do
      if seen.contains n then continue
      let some c := defs.get? n | throw (IO.userError s!"Unknown local dependency {n}")
      seen := seen.insert n
      for dep in c.getUsedConstantsAsSet do
        if defs.contains dep && !seen.contains dep then next := next.push dep
    todo := next
  unless todo.isEmpty do throw (IO.userError "Dependency traversal incomplete")
  for n in required do
    unless seen.contains n do throw (IO.userError s!"Missing dependency {n} in {root}")
  for n in forbidden do
    if seen.contains n then throw (IO.userError s!"Unexpected dependency {n} in {root}")
  IO.println s!"Checked {seen.size} local declarations on the path from {root}."

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Pass the path to Borsuk47.olean")
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData path
  for imp in data.imports do
    unless imp.module == `Init || imp.module.getRoot == `Mathlib do
      throw (IO.userError s!"Unexpected proof import {imp.module}")
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throw (IO.userError s!"Unsafe or partial declaration {c.name}")
    match c with
    | .axiomInfo _ => throw (IO.userError s!"New axiom {c.name}")
    | .thmInfo _ => thms := thms + 1
    | _ => pure ()
    if defs.contains c.name then throw (IO.userError s!"Duplicate declaration {c.name}")
    defs := defs.insert c.name c
  for n in [`Borsuk47.borsuk8,
            `Borsuk47.borsuk4,
            `Borsuk47.borsuk5,
            `Borsuk47.borsuk6,
            `Borsuk47.borsuk7,
            `Borsuk47.uniform47,
            `Borsuk47.contact46,
            `Borsuk47.SphereCover.partition,
            `Borsuk47.SphereCover.contacts,
            `Borsuk47.SphereCover.uniform,
            `Borsuk47.b_works,
            `Borsuk47.N_works,
            `Borsuk47.N6_le_44,
            `Borsuk47.b8_le_47,
            `Borsuk47.b8_via_N,
            `Borsuk47.b_le_N_add_three,
            `Borsuk47.contact_N_add_two,
            `Borsuk47.RayCheck.totals,
            `Borsuk47.RayCheck.actual,
            `Borsuk47.RayCheck.all_labels,
            `Borsuk47.GridCheck.squared_slack,
            `Borsuk47.quartic_pos,
            `Borsuk47.threshold_comparison,
            `Borsuk47.side_strict] do
    unless defs.contains n do throw (IO.userError s!"Missing export {n}")
  IO.println s!"Read {defs.size} constants including {thms} theorem declarations."
  let base ← importModules data.imports {} 0
  for c in data.constants do
    if base.contains c.name then throw (IO.userError s!"Import name collision {c.name}")
  let checked ← base.replay defs
  for c in data.constants do
    unless checked.contains c.name do throw (IO.userError s!"Missing after replay {c.name}")
  let supplements := [`Borsuk47.GridCheck.grid, `Borsuk47.RayCheck.axis, `Borsuk47.RayCheck.word]
  let shared := [`Borsuk47.Six.fan, `Borsuk47.avoid_all, `Borsuk47.Barrier.insert_good,
                 `Borsuk47.quartic_pos, `Borsuk47.Frame.shorter, `Borsuk47.enclosing_contacts,
                 `Borsuk47.Covered.partition]
  for (root, coloring) in [(`Borsuk47.b5_le_11, `Borsuk47.borsuk5),
                           (`Borsuk47.b6_le_19, `Borsuk47.borsuk6),
                           (`Borsuk47.b7_le_35, `Borsuk47.borsuk7)] do
    proofPath defs root
      [coloring, `Borsuk47.orthant_bound, `Borsuk47.orthants, `Borsuk47.fromFan,
       `Borsuk47.Tight.cover, `Borsuk47.Frame.shorter, `Borsuk47.Covered.partition,
       `Borsuk47.enclosing_contacts, `Borsuk47.avoid_all, `Borsuk47.Barrier.insert_good,
       `Borsuk47.quartic_pos]
      ([`Borsuk47.Six.fan, `Borsuk47.SphereCover.partition, `Borsuk47.Tight.any_cover] ++ supplements)
  proofPath defs `Borsuk47.b8_le_47
    ([`Borsuk47.borsuk8, `Borsuk47.Tight.cover, `Borsuk47.cut_generators,
      `Borsuk47.fromFan] ++ shared)
    ([`Borsuk47.Tight.any_cover, `Borsuk47.SphereCover.partition] ++ supplements)
  proofPath defs `Borsuk47.b8_via_N
    ([`Borsuk47.b_le_N_add_three, `Borsuk47.Tight.any_cover,
      `Borsuk47.SphereCover.partition] ++ shared)
    ([`Borsuk47.borsuk8, `Borsuk47.fromFan, `Borsuk47.Tight.cover] ++ supplements)
  let collect : CollectAxioms.M Unit := do
    for c in data.constants do CollectAxioms.collect c.name
  let (_, s) := ((collect.run checked).run {})
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in s.axioms do
    unless allowed.contains n do throw (IO.userError s!"Unexpected axiom {n}")
  for n in allowed do
    unless s.axioms.contains n do throw (IO.userError s!"Missing expected dependency {n}")
  IO.println s!"Axioms used across the whole module {s.axioms}"
  IO.println "Kernel replay and module-wide axiom check passed."
