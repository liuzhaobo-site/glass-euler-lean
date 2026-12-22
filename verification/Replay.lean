import LeanChecker
open Lean

-- Replay the union over external imports only. No project olean enters the base.
unsafe def replayProject : IO Unit := do
  let mods := ((← IO.FS.readFile ".verification/modules.txt").splitOn "\n").filter (· != "")
  let mut imports : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for m in mods do
    let f ← findOLean m.toName
    let mut files := #[f]
    for level in [OLeanLevel.server,OLeanLevel.private] do
      let g := level.adjustFileName f
      if ← g.pathExists then files := files.push g
    let parts ← readModuleDataParts files
    let some (md,_) := parts.back? | throw <| IO.userError "empty module"
    for i in md.imports do
      if !mods.contains i.module.toString && !imports.any (·.module == i.module) then
        imports := imports.push {module := i.module}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      if let some prev := cs[ci.name]? then
        unless prev == ci do throw <| IO.userError s!"collision {ci.name}"
      cs := cs.insert ci.name ci
  IO.println s!"modules={mods.length} constants={cs.size} unsafe_or_partial={skipped} external={imports.size}"
  (← IO.getStdout).flush
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    if mods.contains m.toString then throw <| IO.userError s!"base includes {m}"
  for (n,_) in cs do
    if (env.find? n).isSome then throw <| IO.userError s!"preexisting {n}"
  let checked ← env.toKernelEnv.replay cs
  for (n,ci) in cs do
    if !ci.isUnsafe && !ci.isPartial && (checked.find? n).isNone then
      throw <| IO.userError s!"missing {n}"
  IO.println "PASS Lean kernel replay"
#eval replayProject

