module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Assembly.FullCutSheet
public import SteklovLean.Realization.Assembly.PieceGluing

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Flux
end SteklovLean.Realization.Flux

@[expose] public section

/-! **The cut circles of a sheet.** The points of the cut `j` are `cutCircle T R j φ`; at a half centre `|φ| ≤ π/2`. A point of the sheet at the distance of the hole `j` is such a point, up to the period (`exists_cutCircle`), the angle is unique up to the period (`cutCircle_injective`), and different cuts are disjoint
(`cutCircle_disjoint`). Also the angle `wrap` of the half necks. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_00eaf3d3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem wrap_same (x : ℝ) : ∃ n : ℤ, x = wrap x + n * (2 * Real.pi) := ⟨round (x / (2 * Real.pi)), by unfold wrap; ring⟩

theorem wrap_shift (x : ℝ) (n : ℤ) : wrap (x + n * (2 * Real.pi)) = wrap x := by rw [mul_comm]; exact wrap_add_int x n

theorem SamePoint.wrap_eq {q q' : Pl} (h : SamePoint q q') : wrap q'.2 = wrap q.2 := by
  obtain ⟨-, n, e⟩ := h
  rw [e, wrap_shift]

theorem holeDist_same {t θ : ℝ} {q q' : Pl} (h : SamePoint q q') : holeDist t θ q' = holeDist t θ q := by
  obtain ⟨h1, n, e⟩ := h
  have : q' = (q.1, q.2 + n * (2 * Real.pi)) := Prod.ext h1.symm e
  rw [this]; exact holeDist_shift t θ q.1 q.2 n

/-- The point with angle `φ` of the cut `j`. -/
def cutCircle (T : ReferenceSheet) (R : ℝ) (j : Fin T.γ ⊕ Fin T.β) (φ : ℝ) : Pl := fullCutPoint (sheetTau T.tF j) (mixAngle T.θF T.θH j) (filledDoublingScale T.d (sheetTau T.tF j)) R (0, φ)

theorem cutCircle_full (T : ReferenceSheet) (R : ℝ) (j : Fin T.γ) (φ : ℝ) : cutCircle T R (.inl j) φ = fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R (0, φ) := rfl

theorem cutCircle_half (T : ReferenceSheet) (R : ℝ) (j : Fin T.β) (φ : ℝ) : cutCircle T R (.inr j) φ = cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ) := by
  change fullCutPoint (filledDoublingA T.d) (T.θH j) (filledDoublingScale T.d (filledDoublingA T.d)) R (0, φ) = _
  rw [filledDoublingScale_side T.pole.le T.le_half]
  rfl

theorem cutCircle_continuous (T : ReferenceSheet) (R : ℝ) (j : Fin T.γ ⊕ Fin T.β) : Continuous (cutCircle T R j) :=
  (fullCutPoint_contDiff (n := 0) _ _ _ _).continuous.comp (continuous_const.prodMk continuous_id)

theorem polarPoint_period (R φ : ℝ) (n : ℤ) : polarPoint R (0, φ + n * (2 * Real.pi)) = polarPoint R (0, φ) := by
  apply Complex.ext
  · rw [polarPoint_re, polarPoint_re]; simp only [Real.cos_add_int_mul_two_pi]
  · simp [polarPoint, Jets.planeC_apply, Complex.exp_im, Real.sin_add_int_mul_two_pi]

theorem cutCircle_period (T : ReferenceSheet) (R : ℝ) (j : Fin T.γ ⊕ Fin T.β) (φ : ℝ) (n : ℤ) : cutCircle T R j (φ + n * (2 * Real.pi)) = cutCircle T R j φ := by
  unfold cutCircle fullCutPoint
  rw [polarPoint_period]

variable {T : ReferenceSheet} {R : ℝ}

theorem sheetScale_pos (T : ReferenceSheet) (t : ℝ) : 0 < filledDoublingScale T.d t := filledDoublingScale_pos_all T.pole.le T.le_half _

/-- The coordinate at the centre `j` of a point of the cut `j`. -/
theorem cutCircle_centre (hR : 0 < R) {j : Fin T.γ ⊕ Fin T.β} (small : R < 3 * filledDoublingScale T.d (sheetTau T.tF j)) (φ : ℝ) :
    centreCoord (sheetTau T.tF j) (mixAngle T.θF T.θH j) (filledDoublingScale T.d (sheetTau T.tF j)) (cutCircle T R j φ) = polarPoint R (0, φ) :=
  centreCoord_fullCutPoint (sheetScale_pos T _) hR (by simpa using small)

theorem centreCoord_same {t θ l : ℝ} {q q' : Pl} (h : SamePoint q q') : centreCoord t θ l q' = centreCoord t θ l q := by
  obtain ⟨h1, n, e⟩ := h
  unfold centreCoord
  rw [← h1, e, show q.2 + n * (2 * Real.pi) - θ = (q.2 - θ) + n * (2 * Real.pi) by ring, wrap_shift]


/-- **The angle on a cut is unique up to the period.** -/
theorem cutCircle_injective (hR : 0 < R) {j : Fin T.γ ⊕ Fin T.β} (small : R < 3 * filledDoublingScale T.d (sheetTau T.tF j)) {φ φ' : ℝ} (h : SamePoint (cutCircle T R j φ) (cutCircle T R j φ')) : ∃ n : ℤ, φ' = φ + n * (2 * Real.pi) := by
  have e := centreCoord_same (t := sheetTau T.tF j) (θ := mixAngle T.θF T.θH j) (l := filledDoublingScale T.d (sheetTau T.tF j)) h
  rw [cutCircle_centre hR small, cutCircle_centre hR small] at e
  have k := mul_left_cancel₀ (show (R : ℂ) ≠ 0 by exact_mod_cast hR.ne') (show (R : ℂ) * Complex.exp (Jets.planeC (0, φ')) = R * Complex.exp (Jets.planeC (0, φ)) from e)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp k
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [Jets.planeC_apply] using this

/-- **Different cuts are disjoint.** -/
theorem cutCircle_disjoint (hR : 0 < R) (apart : CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) fun j => filledDoublingScale T.d (sheetTau T.tF j)) {j k : Fin T.γ ⊕ Fin T.β} (hj : R < 3 * filledDoublingScale T.d (sheetTau T.tF j))
    (hk : R < 3 * filledDoublingScale T.d (sheetTau T.tF k)) {φ φ' : ℝ} (h : SamePoint (cutCircle T R j φ) (cutCircle T R k φ')) : j = k := by
  by_contra ne
  have a := (apart (cutCircle T R j φ) j k ne (by rw [cutCircle_centre hR hj, norm_polarPoint hR]; simp; linarith)).1
  rw [← centreCoord_same h, cutCircle_centre hR hk, norm_polarPoint hR] at a
  simp at a
  linarith

/-- **A point at the distance of the hole is a point of the cut**; the angle is at most `π/2` on the side `t ≥ τ`. -/
theorem exists_cutCircle (hR : 0 < R) {j : Fin T.γ ⊕ Fin T.β} {q : Pl} (h : holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q = sheetHole R T.tF j) :
    ∃ φ : ℝ, |φ| ≤ Real.pi ∧ SamePoint (cutCircle T R j φ) q ∧ (sheetTau T.tF j ≤ q.1 → |φ| ≤ Real.pi / 2) := by
  have hl := sheetScale_pos T (sheetTau T.tF j)
  set w := centreCoord (sheetTau T.tF j) (mixAngle T.θF T.θH j) (filledDoublingScale T.d (sheetTau T.tF j)) q with hw
  have n : ‖w‖ = R := by
    rw [hw, norm_centreCoord hl, h]
    exact mul_div_cancel₀ _ hl.ne'
  have p : polarPoint R (0, w.arg) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [n] at this
    refine Eq.trans ?_ this
    unfold polarPoint
    congr 2
    apply Complex.ext <;> simp [Jets.planeC_apply]
  have e : cutCircle T R j w.arg = centreMark (sheetTau T.tF j) (mixAngle T.θF T.θH j) (filledDoublingScale T.d (sheetTau T.tF j)) w := by
    unfold cutCircle fullCutPoint
    rw [p]
  refine ⟨w.arg, Complex.abs_arg_le_pi w, ?_, fun side => Complex.abs_arg_le_pi_div_two_iff.mpr (mul_nonneg hl.le (sub_nonneg.mpr side))⟩
  rw [e]
  obtain ⟨m, hm⟩ := wrap_same (q.2 - mixAngle T.θF T.θH j)
  have a1 : w.re / filledDoublingScale T.d (sheetTau T.tF j) = q.1 - sheetTau T.tF j := by change filledDoublingScale T.d _ * _ / _ = _; exact mul_div_cancel_left₀ _ hl.ne'
  have a2 : w.im / filledDoublingScale T.d (sheetTau T.tF j) = wrap (q.2 - mixAngle T.θF T.θH j) := by change filledDoublingScale T.d _ * _ / _ = _; exact mul_div_cancel_left₀ _ hl.ne'
  refine ⟨?_, m, ?_⟩
  · change sheetTau T.tF j + w.re / _ = q.1
    rw [a1]; ring
  · change q.2 = mixAngle T.θF T.θH j + w.im / _ + _
    rw [a2]; linarith


end Steklov.Realization.Nonlinear
