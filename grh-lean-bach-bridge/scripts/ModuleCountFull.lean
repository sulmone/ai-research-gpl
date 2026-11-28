import GrhBachBridge.MillerTest
import GrhBachBridge.Smoothed
import GrhBachBridge.Sharp

/-! Counts the modules in the import closure of `GrhBachBridge.MillerTest`, `GrhBachBridge.Smoothed` and `GrhBachBridge.Sharp`, by package (by module-name prefix).
Run in the sandbox: `scripts/sbx-build.sh modules`. -/

open Lean in
#eval show CoreM Unit from do
  let mods := (← getEnv).header.moduleNames
  let groups : List (String × List String) := [
    ("Lean core (Init, Std, Lean, Lake)", ["Init", "Std", "Lean", "Lake"]),
    ("Mathlib and its dependencies", ["Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
      "Plausible", "ImportGraph", "LeanSearchClient", "Cli"]),
    ("grh-lean 72fead1 (grh-compact)", ["Main", "Statements", "Lib", "New"]),
    ("Rudich-Rousseau c91cc3f", ["Solution", "Factoring_aux", "FactoringAux"]),
    ("package A (grh-lean-consequences)", ["GrhConsequences"]),
    ("vendored: erdos-985, ankeny-grh, PNT, Mathlib backport", ["Erdos985", "Ankeny", "Vendor"]),
    ("vendored: miller-grh", ["Miller"]),
    ("vendored: DirichletSmoothing (independent reviewer)", ["DirichletSmoothing"]),
    ("this bridge: certificates for q < 2^17 (J2Cert)", ["J2Cert"]),
    ("this bridge", ["GrhBachBridge"])]
  let root (m : Name) : String := (m.components.headD Name.anonymous).toString
  let mut known := 0
  for (label, roots) in groups do
    let n := (mods.filter fun m => roots.contains (root m)).size
    known := known + n
    IO.println s!"{label}: {n}"
  IO.println s!"other: {mods.size - known}"
  IO.println s!"total: {mods.size}"
