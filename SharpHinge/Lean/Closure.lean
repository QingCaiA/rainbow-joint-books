import Lean
import Lean.Util.FoldConsts

/-! A second audit using the type and value dependency graph, including external constants. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Rainbow}] {} 0
  let mut home : Std.HashMap Name Name := {}
  let mut physical := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Rainbow).isPrefixOf m then
      unless data.constNames.size == data.constants.size do
        throw <| IO.userError s!"index mismatch {m}"
      for ci in data.constants do
        physical := physical + 1
        home := home.insert ci.name m
  if home.isEmpty then throw <| IO.userError "no project"
  for root in [`Rainbow.Hinge.Match.forceC,`Rainbow.Hinge.Match.sharpC,`Rainbow.Hinge.Match.finite,`Rainbow.Five.realizeC,`Rainbow.Five.leastC,`Rainbow.Hinge.A3.forceC,
      `Rainbow.Five.boundsC,`Rainbow.FiveCheck.checkLiteral] do
    unless home.contains root do throw <| IO.userError s!"missing {root}"
    let mut todo := #[root]
    let mut visited : Std.HashSet Name := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if visited.contains n then continue
      visited := visited.insert n
      let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
      for dep in ci.getUsedConstantsAsSet do
        if home.contains dep then todo := todo.push dep
    IO.println s!"ROOT {root} internal={visited.size} newlower={visited.contains `Rainbow.Hinge.Match.forceC} construction={visited.contains `Rainbow.Five.make} lower={visited.contains `Rainbow.Hinge.A3.forceC}"
    if root == `Rainbow.Five.realizeC then
      unless visited.contains `Rainbow.Five.make && visited.contains `Rainbow.Five.tip &&
          visited.contains `Rainbow.Five.allocate && visited.contains `Rainbow.Five.hostMass &&
          !(visited.contains `Rainbow.Hinge.A3.forceC) do
        throw <| IO.userError "unexpected upper dependencies"
    if root == `Rainbow.Hinge.Match.forceC then
      unless visited.contains `Rainbow.Hinge.Match.finite && visited.contains `Rainbow.Hinge.Match.middle &&
          visited.contains `Rainbow.Hinge.A3.sharpCoverage && visited.contains `Rainbow.Hinge.Match.coldCount &&
          visited.contains `Rainbow.Hinge.Match.layers && !(visited.contains `Rainbow.Hinge.A3.forceC) &&
          !(visited.contains `Rainbow.Five.realizeC) do
        throw <| IO.userError "unexpected lower dependencies"
    if root == `Rainbow.Hinge.Match.sharpC then
      unless visited.contains `Rainbow.Five.realizeC && visited.contains `Rainbow.Hinge.Match.forceC &&
          !(visited.contains `Rainbow.Hinge.A3.forceC) do
        throw <| IO.userError "wrong combined order"
    if root == `Rainbow.Five.boundsC then
      unless visited.contains `Rainbow.Five.realizeC && visited.contains `Rainbow.Hinge.A3.forceC do
        throw <| IO.userError "missing branch"
  let mut todo := home.toList.toArray.map Prod.fst
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"unsafe or partial dependency {n}"
    if let .axiomInfo _ := ci then
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw <| IO.userError s!"forbidden axiom {n}"
      axs := axs.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"PASS full closure physical={physical} distinct={home.size} visited={seen.size} axioms={axs.toArray}"
