-- Modified 2026-11-28 to include the bundled GrhConsequences modules.
import MillerSharp.Applications
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless ["Ankeny", "Erdos985", "Vendor", "Miller", "DirichletSmoothing",
            "GrhConsequences", "QuasiRH", "Sharp", "MillerSharp"].contains mod.getRoot.toString do continue
    for info in data.constants do
      let .thmInfo thm := info | continue
      unless isPrivateName thm.name || thm.name.hasMacroScopes do
        IO.println s!"#print axioms {thm.name}"
