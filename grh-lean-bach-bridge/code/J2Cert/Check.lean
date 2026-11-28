-- SPDX-License-Identifier: GPL-3.0-only
-- Part of grh-lean-bach-bridge (folder of github.com/sulmone/ai-research-gpl).
-- `yOf` restates `Ankeny.Checker.yOf` of conjectures/ankeny-grh/Ankeny/Checker.lean of
-- senamakel/conjectures-lean at commit f34a5482921096c7f0a7c40e43aca1dc21987635 (GPL-3.0);
-- modified 2026-11-27 (core Lean only, for kernel evaluation). The rest of this file is new.
/-!
# Kernel-checked certificates for the small range `q < 2^17` (core Lean only)

These definitions are evaluated by the kernel (`decide +kernel`) on certificate data in
`J2Cert/Data/`. Nothing here is trusted: `J2Cert/Sound.lean` proves that a `true` answer implies
that the units of residue `≤ yOf q` generate `(ZMod q)ˣ`.

Certificate for one `q ≥ 3` (a stream of naturals):
`r, s₁ … s_r, t, p₁, [a₁ … a_r], …, p_t, [a₁ … a_r]`.
The `sᵢ` are small units (`sᵢ ≤ yOf q`, coprime to `q`). The `pⱼ` are the prime factors of `q`
with multiplicity, `d₀ = 1`, `dⱼ = dⱼ₋₁ pⱼ`, and `d_t = q`. Step `j` gives an exponent vector `a`
(except when `pⱼ = 2 ∤ dⱼ₋₁`); `h = ∏ sᵢ^aᵢ mod dⱼ` must satisfy `h ≡ 1 (mod dⱼ₋₁)` and
* if `pⱼ ∣ dⱼ₋₁`: `h ≢ 1`, `h^pⱼ ≡ 1 (mod dⱼ)` (so `h` has order `pⱼ` mod `dⱼ`);
* else: `h ≡ g(pⱼ) (mod pⱼ)`, a primitive root from the global table (order `pⱼ - 1`).
Counting then gives `|⟨small units⟩| ≥ ∏ (order) = φ(q)`.

What acceptance means is the mathematical witness, not one canonical encoding: a word with fewer
exponents than generators uses the identity for the missing ones (`wordVal` stops at the shorter
list), and fields left over after the last modulus of a block are ignored. `J2Cert/Sound.lean`
covers every accepted stream.
-/

namespace J2

/-- `acc * b ^ e mod m`, by binary exponentiation with fuel. -/
def powModAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc else
      powModAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- `b ^ e mod m` (fuel `e` is always enough). -/
def powMod (b e m : Nat) : Nat := powModAux m e (b % m) e 1

/-- Upstream's (ankeny-grh `Ankeny.Checker.yOf`) bound `⌊(cn/cd) (⌊log₂ q⌋ · 0.6931471803)²⌋`. -/
def yOf (cn cd q : Nat) : Nat := cn * (Nat.log2 q) ^ 2 * 6931471803 ^ 2 / (cd * 10 ^ 20)

/-- Prime table membership: bit `p` of the bitmask `pm`, for `p < 2^17`. -/
def isP (pm p : Nat) : Bool := decide (p < 131072) && (pm >>> p) % 2 == 1

/-- Table entry: the chosen primitive root mod `p` (7 bits per `p`). -/
def gOf (gt p : Nat) : Nat := (gt >>> (7 * p)) % 128

/-- Decode `n` fields of 18 bits (little-endian) from a natural number. -/
def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 262144 :: decode n (x >>> 18)

/-! ### The per-`q` checker -/

/-- `∏ sᵢ ^ aᵢ mod D`. -/
def wordVal (D : Nat) : List Nat → List Nat → Nat
  | s :: gs, a :: as => powMod s a D * wordVal D gs as % D
  | _, _ => 1 % D

/-- Check the prime steps; on success return the rest of the stream. -/
def stepsOK (pm gt q r : Nat) (gs : List Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, d, l => if d = q then some l else none
  | _ + 1, _, [] => none
  | t + 1, d, p :: l =>
    if isP pm p = true then
      if d % p = 0 then
        if wordVal (d * p) gs (l.take r) % d = 1 % d ∧
            wordVal (d * p) gs (l.take r) % (d * p) ≠ 1 % (d * p) ∧
            powMod (wordVal (d * p) gs (l.take r)) p (d * p) % (d * p) = 1 % (d * p) then
          stepsOK pm gt q r gs t (d * p) (l.drop r)
        else none
      else if p = 2 then stepsOK pm gt q r gs t (d * p) l
      else
        if wordVal (d * p) gs (l.take r) % d = 1 % d ∧
            wordVal (d * p) gs (l.take r) % p = gOf gt p % p then
          stepsOK pm gt q r gs t (d * p) (l.drop r)
        else none
    else none

/-- Check the certificate of one `q`; on success return the rest of the stream. -/
def qOK (pm gt q : Nat) : List Nat → Option (List Nat)
  | r :: l =>
    if (l.take r).length = r ∧ (l.take r).all (fun s => decide (s ≤ yOf 21 5 q) && Nat.gcd s q == 1)
    then
      match l.drop r with
      | t :: l' => stepsOK pm gt q r (l.take r) t 1 l'
      | [] => none
    else none
  | [] => none

/-- Check `n` consecutive moduli `q, q+1, …` (those `≤ 2` need no certificate). -/
def checkQs (pm gt : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, q, l =>
    if q ≤ 2 then checkQs pm gt n (q + 1) l else
      match qOK pm gt q l with
      | some l' => checkQs pm gt n (q + 1) l'
      | none => false

/-! ### The prime-table checker (Lucas certificates) -/

/-- Factor pairs `ℓ e` of `p - 1`: each `ℓ < p` is in the table and `g^((p-1)/ℓ) ≢ 1`. -/
def facOK (pm p g : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, acc, l => if acc = p - 1 then some l else none
  | n + 1, acc, ℓ :: e :: l =>
    if ℓ < p ∧ isP pm ℓ = true ∧ powMod g ((p - 1) / ℓ) p % p ≠ 1 % p then
      facOK pm p g n (acc * ℓ ^ e) l
    else none
  | _ + 1, _, _ => none

/-- Check the table entries `p, p+1, …` (`n` of them); stream: `nf, ℓ₁, e₁, …` per prime. -/
def tabOK (pm gt : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, p, l =>
    if isP pm p = true then
      if 2 ≤ p ∧ powMod (gOf gt p) (p - 1) p % p = 1 % p then
        match l with
        | nf :: l' =>
          match facOK pm p (gOf gt p) nf 1 l' with
          | some l'' => tabOK pm gt n (p + 1) l''
          | none => false
        | [] => false
      else false
    else tabOK pm gt n (p + 1) l

end J2
