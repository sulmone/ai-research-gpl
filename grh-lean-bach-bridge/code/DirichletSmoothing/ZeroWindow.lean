import Mathlib
open scoped BigOperators
open Complex DirichletCharacter

namespace DirichletSmoothing.ZeroWindow

def window (Z : Set ℂ) (t : ℝ) : Set ℂ := {z | z ∈ Z ∧ |z.im - t| ≤ 1}
def box (Z : Set ℂ) (x : ℝ) : Set ℂ := {z | z ∈ Z ∧ |z.im| < x}

private noncomputable def band (z : ℂ) : ℕ := ⌊|z.im|⌋₊

private theorem mem_signed_window {Z : Set ℂ} {z : ℂ} (hz : z ∈ Z) :
    (0 ≤ z.im → z ∈ window Z (band z)) ∧
    (z.im < 0 → z ∈ window Z (-(band z : ℝ))) := by
  have hlo : (band z : ℝ) ≤ |z.im| := Nat.floor_le (abs_nonneg _)
  have hhi : |z.im| < (band z : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · intro h
    refine ⟨hz, ?_⟩
    rw [abs_of_nonneg h] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨hz, ?_⟩
    rw [abs_of_neg h] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem band_weight {z : ℂ} {m : ℝ} (hm : 0 ≤ m) (hz : z.re = 1 / 2) :
    m / (‖z‖ * ‖z + 1‖) ≤ 9 * m / ((band z : ℝ) + 1)^2 := by
  have hn : (band z : ℝ) ≤ |z.im| := Nat.floor_le (abs_nonneg _)
  have ha : (band z : ℝ) ≤ ‖z‖ := hn.trans (Complex.abs_im_le_norm z)
  have hb : (band z : ℝ) ≤ ‖z + 1‖ := hn.trans (by simpa using Complex.abs_im_le_norm (z + 1))
  have hhalf : (1 : ℝ) / 2 ≤ ‖z‖ := by
    simpa [hz] using Complex.abs_re_le_norm z
  have hthree : (3 : ℝ) / 2 ≤ ‖z + 1‖ := by
    convert Complex.abs_re_le_norm (z + 1) using 1
    norm_num [hz]
  have h₁ : (band z : ℝ) + 1 ≤ 3 * ‖z‖ := by linarith
  have h₂ : (band z : ℝ) + 1 ≤ 3 * ‖z + 1‖ := by linarith
  have hmul := mul_le_mul h₁ h₂ (by positivity) (by positivity : 0 ≤ 3 * ‖z‖)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh : ((band z : ℝ) + 1)^2 ≤ 9 * (‖z‖ * ‖z + 1‖) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hh hm]

private theorem finset_mass_le {Z : Set ℂ} {t : ℝ} {s : Finset ℂ}
    {m : ℂ → ℝ} (hm : ∀ z, 0 ≤ m z)
    (hf : (window Z t).Finite) (hs : ∀ z ∈ s, z ∈ window Z t) :
    ∑ z ∈ s, m z ≤ ∑ᶠ z ∈ window Z t, m z := by
  rw [finsum_mem_eq_finite_toFinset_sum m hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hz => hf.mem_toFinset.mpr (hs _ hz)) (fun z _ _ => hm z)

private theorem band_mass {Z : Set ℂ} {q C : ℝ} {s : Finset ℂ} {m : ℂ → ℝ}
    (hm : ∀ z, 0 ≤ m z) (hs : ∀ z ∈ s, z ∈ Z)
    (hw : ∀ t : ℝ, (window Z t).Finite ∧
      ∑ᶠ z ∈ window Z t, m z ≤ C * Real.log (q * (|t| + 2))) (n : ℕ) :
    ∑ z ∈ s.filter (fun z => band z = n), m z ≤ 2 * C * Real.log (q * ((n : ℝ) + 2)) := by
  classical
  let b := s.filter (fun z => band z = n)
  have hp := finset_mass_le hm (hw n).1 (s := b.filter (fun z => 0 ≤ z.im)) (by
    intro z hz
    obtain ⟨⟨hzs, hzb⟩, hsign⟩ := by simpa [b, Finset.mem_filter] using hz
    simpa [hzb] using (mem_signed_window (hs z hzs)).1 hsign)
  have hn := finset_mass_le hm (hw (-(n : ℝ))).1 (s := b.filter (fun z => ¬ 0 ≤ z.im)) (by
    intro z hz
    obtain ⟨⟨hzs, hzb⟩, hsign⟩ := by simpa [b, Finset.mem_filter] using hz
    simpa [hzb] using (mem_signed_window (hs z hzs)).2 hsign)
  have hp' := hp.trans (hw n).2
  have hn' := hn.trans (hw (-(n : ℝ))).2
  simp only [abs_neg, abs_of_nonneg ((Nat.cast_nonneg n : (0 : ℝ) ≤ n))] at hp' hn'
  change ∑ z ∈ b, m z ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not b (fun z => 0 ≤ z.im)]
  linarith

private noncomputable def pWeight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-3 / 2 : ℝ)

private theorem pWeight_pos (n : ℕ) : 0 < pWeight n := Real.rpow_pos_of_pos (by positivity) _

private theorem pWeight_summable : Summable pWeight := by
  change Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-3 / 2 : ℝ))
  simpa [pWeight, Nat.cast_add] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1))

private theorem log_weight {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    Real.log (q * ((n : ℝ) + 2)) / ((n : ℝ) + 1)^2 ≤
      (1 + 2 / Real.log 2) * Real.log (2 * q) * pWeight n := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ha' : 0 < a := by linarith
  have hq' : 0 < q := by linarith
  have hroot : 1 ≤ a ^ (1 / 2 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 * q) := Real.log_le_log (by norm_num) (by linarith)
  have hlog' : 0 ≤ Real.log (2 * q) := hlog2.le.trans hlog
  have haLog := Real.log_le_rpow_div ha'.le (by norm_num : (0 : ℝ) < 1 / 2)
  have hmono : Real.log (q * ((n : ℝ) + 2)) ≤ Real.log ((2 * q) * a) := by
    apply Real.log_le_log (by positivity)
    dsimp [a]
    nlinarith [mul_nonneg hq'.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [Real.log_mul (by positivity) ha'.ne'] at hmono
  have hcoeff : 2 ≤ (2 / Real.log 2) * Real.log (2 * q) := by
    calc
      2 = (2 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hbound : Real.log (q * ((n : ℝ) + 2)) ≤
      ((1 + 2 / Real.log 2) * Real.log (2 * q)) * a ^ (1 / 2 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hroot hlog',
      mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ a ^ (1 / 2 : ℝ) by positivity)]
  change Real.log (q * ((n : ℝ) + 2)) / a^2 ≤ _ * a ^ (-3 / 2 : ℝ)
  rw [div_le_iff₀ (by positivity)]
  have hexp : a ^ (-3 / 2 : ℝ) * a^2 = a ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha']
    norm_num
  rwa [mul_assoc, hexp]


theorem box_finite {Z : Set ℂ} (hf : ∀ t : ℝ, (window Z t).Finite) (x : ℝ) :
    (box Z x).Finite := by
  let S : ℕ → Set ℂ := fun n => window Z n ∪ window Z (-(n : ℝ))
  have hu : (⋃ n ∈ Set.Iic ⌊x⌋₊, S n).Finite :=
    (Set.finite_Iic _).biUnion fun n _ => (hf n).union (hf (-(n : ℝ)))
  refine hu.subset ?_
  intro z hz
  have hs := mem_signed_window hz.1
  have hband : band z ∈ Set.Iic ⌊x⌋₊ := Nat.floor_mono (le_of_lt hz.2)
  apply Set.mem_iUnion₂.mpr
  refine ⟨band z, hband, ?_⟩
  rcases le_or_gt 0 z.im with h | h
  · exact Or.inl (hs.1 h)
  · exact Or.inr (hs.2 h)

theorem low_height {Z : Set ℂ} {m : ℂ → ℝ} {q C : ℝ}
    (hm : ∀ z, 0 ≤ m z) (hline : ∀ z ∈ Z, z.re = 1 / 2)
    (hw : ∀ t : ℝ, (window Z t).Finite ∧
      ∑ᶠ z ∈ window Z t, m z ≤ C * Real.log (q * (|t| + 2))) :
    ∑ᶠ z ∈ box Z 1, m z / ‖z‖ ≤ (2 * C) * Real.log (2 * q) := by
  have hf := box_finite (fun t => (hw t).1) 1
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  calc
    _ ≤ ∑ z ∈ hf.toFinset, 2 * m z := by
      apply Finset.sum_le_sum
      intro z hz
      have hz' := hf.mem_toFinset.mp hz
      have hnorm : (1 : ℝ) / 2 ≤ ‖z‖ := by
        simpa [hline z hz'.1] using Complex.abs_re_le_norm z
      apply (div_le_iff₀ (by linarith)).2
      nlinarith [mul_le_mul_of_nonneg_right hnorm (hm z)]
    _ = 2 * ∑ z ∈ hf.toFinset, m z := by rw [Finset.mul_sum]
    _ ≤ 2 * (C * Real.log (q * (|0| + 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (finset_mass_le hm (hw 0).1 ?_).trans (hw 0).2
      intro z hz
      have hz' := hf.mem_toFinset.mp hz
      exact ⟨hz'.1, by simpa using hz'.2.le⟩
    _ = _ := by simp only [abs_zero, zero_add]; ring_nf

theorem finite_finset_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : Set ℂ) (m : ℂ → ℝ) (q C : ℝ),
      1 ≤ q → 0 ≤ C → (∀ z, 0 ≤ m z) → (∀ z ∈ Z, z.re = 1 / 2) →
      (∀ t : ℝ, (window Z t).Finite ∧
        ∑ᶠ z ∈ window Z t, m z ≤ C * Real.log (q * (|t| + 2))) →
      ∀ s : Finset ℂ, (∀ z ∈ s, z ∈ Z) →
        ∑ z ∈ s, m z / (‖z‖ * ‖z + 1‖) ≤ K * C * Real.log (2 * q) := by
  classical
  have hsum : 0 ≤ ∑' n, pWeight n := tsum_nonneg fun n => (pWeight_pos n).le
  refine ⟨18 * (1 + 2 / Real.log 2) * ((∑' n, pWeight n) + 1), by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity, ?_⟩
  intro Z m q C hq hC hm hline hw s hs
  let f : ℂ → ℝ := fun z => m z / (‖z‖ * ‖z + 1‖)
  let b := s.image band
  have hlog : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    ∑ z ∈ s, f z = ∑ n ∈ b, ∑ z ∈ s.filter (fun z => band z = n), f z :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hz => Finset.mem_image_of_mem band hz) f).symm
    _ ≤ ∑ n ∈ b, (18 * C) * (Real.log (q * ((n : ℝ) + 2)) / ((n : ℝ) + 1)^2) := by
      apply Finset.sum_le_sum
      intro n _
      calc
        _ ≤ ∑ z ∈ s.filter (fun z => band z = n), (9 / ((n : ℝ) + 1)^2) * m z := by
          apply Finset.sum_le_sum
          intro z hz
          obtain ⟨hzs, hband⟩ := Finset.mem_filter.mp hz
          have hb := band_weight (hm z) (hline z (hs z hzs))
          rw [hband] at hb
          simpa [f, div_mul_eq_mul_div] using hb
        _ = (9 / ((n : ℝ) + 1)^2) * (∑ z ∈ s.filter (fun z => band z = n), m z) := by
          rw [Finset.mul_sum]
        _ ≤ (9 / ((n : ℝ) + 1)^2) * (2 * C * Real.log (q * ((n : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left (band_mass hm hs hw n) (by positivity)
        _ = _ := by ring
    _ ≤ ∑ n ∈ b, (18 * C) * ((1 + 2 / Real.log 2) * Real.log (2 * q) * pWeight n) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (log_weight hq n) (by positivity)
    _ = (18 * C * (1 + 2 / Real.log 2) * Real.log (2 * q)) * ∑ n ∈ b, pWeight n := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ ≤ (18 * C * (1 + 2 / Real.log 2) * Real.log (2 * q)) * ((∑' n, pWeight n) + 1) :=
      mul_le_mul_of_nonneg_left
        ((pWeight_summable.sum_le_tsum b (fun n _ => (pWeight_pos n).le)).trans (by linarith))
        (by positivity)
    _ = _ := by ring

theorem finite_box_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : Set ℂ) (m : ℂ → ℝ) (q C : ℝ),
      1 ≤ q → 0 ≤ C → (∀ z, 0 ≤ m z) → (∀ z ∈ Z, z.re = 1 / 2) →
      (∀ t : ℝ, (window Z t).Finite ∧
        ∑ᶠ z ∈ window Z t, m z ≤ C * Real.log (q * (|t| + 2))) →
      ∀ x : ℝ, (box Z x).Finite ∧
        ∑ᶠ z ∈ box Z x, m z / (‖z‖ * ‖z + 1‖) ≤ K * C * Real.log (2 * q) := by
  obtain ⟨K, hK, hsum⟩ := finite_finset_bound
  refine ⟨K, hK, fun Z m q C hq hC hm hline hw x => ?_⟩
  have hf := box_finite (fun t => (hw t).1) x
  refine ⟨hf, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  exact hsum Z m q C hq hC hm hline hw _ (fun z hz => (hf.mem_toFinset.mp hz).1)


/-- The exact proposition of the original `count_zeros_window`. -/
def CountZerosWindow : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ t : ℝ,
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ LFunction χ ρ = 0}.Finite ∧
    ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ LFunction χ ρ = 0},
      ((analyticOrderNatAt (LFunction χ) ρ : ℕ) : ℝ) ≤ C * Real.log (N * (|t| + 2))

/-- Dirichlet nonvanishing in the open right half of the critical strip, with the pole excluded. -/
def RightHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem primitive_zero_on_line (hGRH : RightHalf) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re < 1) (hz : LFunction χ z = 0) : z.re = 1 / 2 := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at h0
  have hz1 : z ≠ 1 := by
    intro h
    simp [h] at h1
  have hright : ¬ 1 / 2 < z.re := fun h => hGRH N χ z h (Or.inr hz1) hz
  have hleft : ¬ z.re < 1 / 2 := by
    intro h
    have hg : gammaFactor χ z ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]
        exact Gammaℝ_ne_zero_of_re_pos h0
      · rw [ho.gammaFactor_def]
        apply Gammaℝ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.one_re]
        linarith
    rw [LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0)] at hz
    have hcomp : completedLFunction χ z = 0 := (div_eq_zero_iff.mp hz).resolve_right hg
    have hinv : (χ⁻¹).IsPrimitive := by
      rwa [DirichletCharacter.IsPrimitive, conductor_inv]
    have hReflect := hinv.completedLFunction_one_sub z
    simp only [inv_inv, hcomp, mul_zero] at hReflect
    have hReflect0 : 1 - z ≠ 0 := by
      intro hh
      have hh' := congrArg Complex.re hh
      simp at hh'
      linarith
    have hReflect1 : 1 - z ≠ 1 := by
      intro hh
      have hh' := congrArg Complex.re hh
      simp at hh'
      linarith
    apply hGRH N χ⁻¹ (1 - z) (by simp; linarith) (Or.inr hReflect1)
    rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hReflect0), hReflect, zero_div]
  linarith

theorem dirichlet_majorants (hcount : CountZerosWindow) (hGRH : RightHalf) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive →
      (∑ᶠ z ∈ {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < 1 ∧ LFunction χ z = 0},
        (analyticOrderNatAt (LFunction χ) z : ℝ) / ‖z‖) ≤ B * Real.log (2 * N) ∧
      ∀ x : ℝ,
        {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < x ∧ LFunction χ z = 0}.Finite ∧
        (∑ᶠ z ∈ {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < x ∧ LFunction χ z = 0},
          (analyticOrderNatAt (LFunction χ) z : ℝ) / (‖z‖ * ‖z + 1‖)) ≤
          B * Real.log (2 * N) := by
  obtain ⟨C, hC, hwindow⟩ := hcount
  obtain ⟨K, hK, hbox⟩ := finite_box_bound
  refine ⟨(K + 2) * C, by positivity, ?_⟩
  intro N inst χ hχ
  let Z : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0}
  let m : ℂ → ℝ := fun z => (analyticOrderNatAt (LFunction χ) z : ℝ)
  have hm (z : ℂ) : 0 ≤ m z := Nat.cast_nonneg _
  have hline (z : ℂ) (hz : z ∈ Z) : z.re = 1 / 2 :=
    primitive_zero_on_line hGRH hχ hz.1 hz.2.1 hz.2.2
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlog : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hw (t : ℝ) :
      (window Z t).Finite ∧ ∑ᶠ z ∈ window Z t, m z ≤ C * Real.log (N * (|t| + 2)) := by
    simpa only [window, Z, m, Set.mem_ofPred_eq, and_assoc, and_left_comm, and_comm] using hwindow N χ hχ t
  have hlowC : 2 * C ≤ (K + 2) * C := by nlinarith [mul_nonneg hK.le hC.le]
  have low := (low_height hm hline hw).trans (mul_le_mul_of_nonneg_right hlowC hlog)
  refine ⟨?_, fun x => ?_⟩
  · simpa only [box, Z, m, Set.mem_ofPred_eq, and_assoc, and_left_comm, and_comm] using low
  · have ⟨hf, hsum⟩ := hbox Z m N C hN hC.le hm hline hw x
    refine ⟨?_, ?_⟩
    · simpa only [box, Z, Set.mem_ofPred_eq, and_assoc, and_left_comm, and_comm] using hf
    · have hsumC : K * C ≤ (K + 2) * C := by nlinarith
      have hb := hsum.trans (mul_le_mul_of_nonneg_right hsumC hlog)
      simpa only [box, Z, m, Set.mem_ofPred_eq, and_assoc, and_left_comm, and_comm] using hb


end DirichletSmoothing.ZeroWindow
