import Lean
import FormalResearch

/- This is an inspection script, never imported by a theorem module. -/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`FormalResearch).isPrefixOf mod do continue
    let used ← collectAxioms decl
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl} ({mod})"
    count := count + 1
  if count == 0 then throwError "No declarations were checked"
  IO.println s!"Audited {count} local declarations. Allowlist: {allowed}."
