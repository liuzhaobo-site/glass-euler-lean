import GlassEuler
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let lines := (← IO.FS.readFile ".verification/modules.txt").splitOn "\n"
  let mods := (lines.map String.toName).foldl (fun (s : NameSet) m => s.insert m) {}
  let env ← getEnv
  let mut n := 0
  let mut t := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless mods.contains m do continue
    IO.println s!"MODULE|{m}|{md.constNames.size}"
    for name in md.constNames, raw in md.constants do
      let some ci := env.find? name | throwError "missing constant {name}"
      unless raw == ci do throwError "nonidentical data for {m}.{name}"
      if ci.isUnsafe || ci.isPartial then IO.println s!"SKIPPED|{m}|{name}"
      let axs ← collectAxioms name
      for a in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unapproved axiom {a} in {name}"
      let kind := if ci.isTheorem then "thm" else "other"
      let mut deps := #[]
      for d in ci.getUsedConstantsAsSet do
        if let some i := env.getModuleIdxFor? d then
          if mods.contains env.header.moduleNames[i.toNat]! then
            deps := deps.push d.toString
      IO.println s!"CHECK|{m}|{kind}|{name}|{axs}|{String.intercalate "," deps.toList}"
      n := n + 1
      if ci.isTheorem then t := t + 1
  if t == 0 then throwError "no project theorems"
  IO.println s!"TOTAL|{n}|{t}"
