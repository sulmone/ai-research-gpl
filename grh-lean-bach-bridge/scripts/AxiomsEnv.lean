-- SPDX-License-Identifier: GPL-3.0-or-later
-- Part of grh-lean-bach-bridge. New file.
import Lean

/-!
# The axiom check, from the environment (no command elaboration)

Run from `code/` inside the sandbox: `lake env lean --run ../scripts/AxiomsEnv.lean AXIOMS.lean`
(`scripts/sbx-build.sh build` and `axioms` do this after `#print axioms`).

`#print axioms` is a command. A command elaborator in an imported file could change what it
prints. This program elaborates no command: it imports the modules named in the `import` lines of
`AXIOMS.lean` with `importModules` (no initializers run, no environment extensions loaded), and
walks the imported declarations itself (`axiomTable`; Lean's `collectAxioms` and the axiom data
cached in the `.olean` files are not used).

It prints, in the format of `#print axioms` (so `scripts/check_axioms.py` reads it):
1. one record for every `#print axioms NAME` line of `AXIOMS.lean`;
2. then audits of the declarations of the modules `GrhBachBridge.*` and `J2Cert.*`:
   * every declaration (definition, instance, theorem, ...), the generated data included, must
     use only `propext`, `Classical.choice` and `Quot.sound` (or fewer), and none may be an axiom;
   * every theorem outside `J2Cert.Data.*` must be listed, except names that Lean generates
     (internal names, `eq_N`, `match_N`, `proof_N`, `eq_def`, `congr_simp`, ...);
   * the names in `J2Cert.Data.*` must be the generated ones: the numerals `PM`, `GT`,
     `qNNNNN`, `tabNNN`, the theorems `qNNNNN_ok`, `tabNNN_ok`, `QNNNN_ok`, `tableOK` and
     `closure_top_range`, and names that Lean generates (byte identity of the data with
     `certgen/`'s output is checked separately, by `certgen/regen.sh`).
A constant that a declaration mentions but the environment lacks is a failure. The walk reads
the declarations as stored in the `.olean` files; that they type-check is the kernel replay's
job (`leanchecker`). Exit code 0 only if every audit passes. A missing listed name prints
`unknown constant`, which `check_axioms.py` rejects. -/

open Lean

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants that a declaration mentions: its type, and its value (definitions, theorems,
opaque constants), its recursor rules, or, for an inductive type, its constructors and the other
types of its mutual block (as Lean's `collectAxioms` does). -/
def usedOf (ci : ConstantInfo) : Array Name :=
  let vs : Array Expr := match ci with
    | .defnInfo v => #[v.value]
    | .thmInfo v => #[v.value]
    | .opaqueInfo v => #[v.value]
    | .recInfo v => v.rules.toArray.map (·.rhs)
    | _ => #[]
  let extra : Array Name := match ci with
    | .inductInfo v => (v.ctors ++ v.all).toArray
    | _ => #[]
  (vs.push ci.type).foldl (fun acc e => acc ++ e.getUsedConstants) extra

/-- Marks a constant that is mentioned but missing from the environment (an audit failure). -/
def missingMark : Name := Name.mkSimple "missing_constant"

/-- The axioms each constant depends on, for every constant reachable from `roots`: one
depth-first walk over the imported declarations, then passes to a fixed point, so that
dependency cycles (an inductive type and its constructors) are complete. Lean's own
`collectAxioms` is not used. -/
def axiomTable (env : Environment) (roots : Array Name) : IO (Std.HashMap Name (Array Name)) := do
  let mut memo : Std.HashMap Name (Array Name) := {}
  let mut deps : Std.HashMap Name (Array Name) := {}
  let mut visiting : Std.HashSet Name := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while h : stack.size > 0 do
    let (c, done) := stack[stack.size - 1]
    stack := stack.pop
    if memo.contains c then continue
    let some ci := env.find? c | memo := memo.insert c #[missingMark]; continue
    if done then
      let ds := deps.getD c #[]
      let mut s : NameSet := {}
      -- an axiom depends on itself, and on whatever its type mentions
      if let .axiomInfo _ := ci then s := s.insert c
      for d in ds do
        for a in memo.getD d #[] do s := s.insert a
      memo := memo.insert c s.toArray
    else
      if visiting.contains c then continue
      visiting := visiting.insert c
      let ds := usedOf ci
      deps := deps.insert c ds
      stack := stack.push (c, true)
      for d in ds do
        unless memo.contains d do stack := stack.push (d, false)
  -- fixed point: a constant inside a cycle may have been finished before the rest of its cycle
  let mut changed := true
  let mut passes := 0
  while changed do
    changed := false
    passes := passes + 1
    for (c, ds) in deps.toList do
      let old := memo.getD c #[]
      let mut s : NameSet := {}
      for a in old do s := s.insert a
      for d in ds do
        for a in memo.getD d #[] do s := s.insert a
      if s.size != old.size then
        memo := memo.insert c s.toArray
        changed := true
  IO.eprintln s!"axiomTable: {memo.size} constants, {passes} pass(es) to the fixed point"
  return memo

def record (n : Name) (axs : Array Name) : String :=
  if axs.isEmpty then s!"'{n}' does not depend on any axioms"
  else s!"'{n}' depends on axioms: [{", ".intercalate (axs.toList.map toString)}]"

/-! String helpers on `List Char` (independent of the `String`/`String.Slice` API). -/
def dropL (s : String) (k : Nat) : String := String.ofList (s.toList.drop k)
def dropR (s : String) (k : Nat) : String := String.ofList (s.toList.take (s.toList.length - k))
def trimL (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
def firstWord (s : String) : String := String.ofList ((trimL s).toList.takeWhile (· != ' '))

def isDigits (s : String) (k : Nat) : Bool := s.length == k && s.all Char.isDigit

/-- The generated names of `J2Cert/Data/` (certgen/gen_lean.py). -/
def dataName (n : Name) : Bool :=
  match n with
  | .str (.str .anonymous "J2") s =>
    s == "PM" || s == "GT" || s == "tableOK" || s == "closure_top_range" ||
    (s.startsWith "q" && (isDigits (dropL s 1) 5 ||
      (s.endsWith "_ok" && isDigits (dropR (dropL s 1) 3) 5))) ||
    (s.startsWith "tab" && (isDigits (dropL s 3) 3 ||
      (s.endsWith "_ok" && isDigits (dropR (dropL s 3) 3) 3))) ||
    (s.startsWith "Q" && s.endsWith "_ok" && isDigits (dropR (dropL s 1) 3) 4)
  | _ => false

/-- `s` is `pre` followed by a decimal number (`eq_1`, `match_2`, `proof_3`). -/
def numbered (s pre : String) : Bool :=
  s.startsWith pre && (dropL s pre.length).length > 0 && (dropL s pre.length).all Char.isDigit

/-- Names made by the compiler or the elaborator, not written in the source. -/
def auxName (n : Name) : Bool :=
  n.isInternalDetail || n.isImplementationDetail ||
  match n with
  | .str _ s => s == "eq_def" || s == "induct" || s == "eq_unfold" || s == "congr_simp" ||
      s == "inj" || s == "injEq" || s == "sizeOf_spec" ||
      numbered s "eq_" || numbered s "match_" || numbered s "proof_"
  | _ => false

def main (args : List String) : IO UInt32 := do
  let path := args[0]!
  let lines ← IO.FS.lines path
  let imports : Array Import := lines.filterMap fun l =>
    if l.startsWith "import " then some { module := (trimL (dropL l 7)).toName } else none
  let listed : Array Name := lines.filterMap fun l =>
    if l.startsWith "#print axioms " then
      some (firstWord (dropL l 14)).toName
    else none
  initSearchPath (← findSysroot)
  -- no environment extensions are loaded and no initializer runs
  let env ← importModules imports {} (loadExts := false)
  let mut bad := 0
  let mods := env.header.moduleNames
  -- our declarations: the modules GrhBachBridge.* and J2Cert.*
  let mut ours : Array (Name × ConstantInfo × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    let root := (m.components.headD .anonymous).toString
    if root == "GrhBachBridge" || root == "J2Cert" then ours := ours.push (n, ci, m)
  let table ← axiomTable env (listed ++ ours.map (·.1))
  let axiomsOf (n : Name) : Array Name :=
    ((table.getD n #[]).qsort Name.quickLt)
  -- 1. the listed records
  for n in listed do
    if env.contains n then
      IO.println (record n (axiomsOf n))
    else
      IO.println s!"unknown constant '{n}'"; bad := bad + 1
  -- 2. the audits of our modules
  let mut nThm := 0
  let mut nData := 0
  for (n, ci, m) in ours do
    let isData := (m.components.take 2).map toString == ["J2Cert", "Data"]
    if isData then
      nData := nData + 1
      unless dataName n || auxName n do
        IO.println s!"AUDIT FAIL: unexpected declaration {n} in generated module {m}"; bad := bad + 1
    -- every declaration of ours (definitions, instances, theorems, ...) uses only the standard
    -- axioms, and none of ours is itself an axiom
    let axs := axiomsOf n
    unless axs.all standard.contains do
      IO.println s!"AUDIT FAIL: {n} uses {axs}"; bad := bad + 1
    if let .axiomInfo _ := ci then
      IO.println s!"AUDIT FAIL: {n} (module {m}) is an axiomInfo declaration"; bad := bad + 1
    if let .thmInfo _ := ci then
      nThm := nThm + 1
      unless isData || auxName n || listed.contains n do
        IO.println s!"AUDIT FAIL: theorem {n} (module {m}) is not listed in {path}"; bad := bad + 1
  IO.println s!"environment audit: {listed.size} listed records; {ours.size} declarations of GrhBachBridge.* and J2Cert.* ({nThm} theorems), none of kind axiomInfo, all using only the standard axioms (or fewer); {nData} declarations of J2Cert.Data.* all with generated names; failures: {bad}"
  return if bad == 0 then 0 else 1
