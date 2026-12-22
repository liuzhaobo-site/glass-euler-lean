import Recheck.Join
import Lean.Util.FoldConsts

open Lean Elab Command
run_cmd do
  let lines := (← IO.FS.readFile ".verification/modules.txt").splitOn "\n"
  let mods := (lines.map String.toName).foldl (fun (s : NameSet) m => s.insert m) {}
  let env ← getEnv
  for m in env.header.moduleNames, md in env.header.moduleData do
    if m == `Submission12 || m == `EuclideanPaper12 || m == `BackReady12 then
      throwError "unexpected import {m}"
    unless mods.contains m || m.getRoot == `Recheck do continue
    for name in md.constNames do
      let some ci := env.find? name | throwError "missing {name}"
      let mut edges := #[]
      for d in ci.getUsedConstantsAsSet do
        if let some i := env.getModuleIdxFor? d then
          let mm := env.header.moduleNames[i.toNat]!
          if mods.contains mm || mm.getRoot == `Recheck then
            edges := edges.push d.toString
      IO.println s!"NODE|{m}|{name}|{ci.isUnsafe}|{ci.isPartial}|{String.intercalate "," edges.toList}"
