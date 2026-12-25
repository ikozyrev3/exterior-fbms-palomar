module

public import SteklovLean.Realization.Nonlinear.CentreRadiusLower
public import SteklovLean.Realization.Nonlinear.CollarMembership

@[expose] public section

/-! **lem:nonlinear, first assertion: flat distance and horizontal radius at the marks of the stacking.** The analogue of `centreRadius_flat_lower` at the parameter `4/5`, for the moved frames of the half bridges and for points near the catenoid. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar SteklovLean.Realization.Finite.ForceBallField
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The horizontal coordinate of the critical catenoid at a mark is almost `4/5` times the flat one. -/
theorem native_near : ∃ δ : ℝ, 0 < δ ∧ ∀ (θ : ℝ) (w : ℝ × ℝ), ‖w‖ < δ → ‖nativeBoundaryHorizontal (4 / 5) θ w - (4 / 5 : ℝ) • w‖ ≤ 1 / 250 * ‖w‖ := by
  have h := nativeBoundaryHorizontal_linear_quadratic (c := 4 / 5) (by norm_num) (by norm_num) 0
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨min δ (1 / (250 * (|C| + 1))), by positivity, fun θ w hw => ?_⟩
  rw [nativeBoundaryHorizontal_rotate]
  have h1 := hb (y := w) (by
    change dist w 0 < δ
    rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _))
  have h2 := hw.le.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  refine h1.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have n0 := norm_nonneg w
  calc C * ‖w‖ ^ 2 ≤ (|C| + 1) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
    _ = ‖w‖ * (250 * (|C| + 1)) * ‖w‖ / 250 := by ring
    _ ≤ 1 * ‖w‖ / 250 := by gcongr
    _ = _ := by ring

/-- **The horizontal radius at a mark and the flat distance.** `b`, `p` are the parameters of the frame of the half bridge, `X` is a point near the point `q` of the catenoid. -/
theorem stackRadius_flat_lower : ∃ K r δ : ℝ, 0 < K ∧ 0 < r ∧ 0 < δ ∧ ∀ (θ : Real.Angle) (b p η : ℝ), |b| ≤ η → |p| ≤ η → η < r → ∀ (q : ℝ × ℝ) (X : ExteriorAmbient), T₀ ≤ q.1 → holeDist T₀ θ.toReal q ≤ δ →
    ‖X - annulusCylinderPosition (4 / 5) (StackOuter.cylinderPoint T₀ q)‖ ≤ 1 / 16 →
      98 / 100 * (4 / 5 * holeDist T₀ θ.toReal q) ≤ stackRadius θ b p X + K * (η + ‖X - annulusCylinderPosition (4 / 5) (StackOuter.cylinderPoint T₀ q)‖) := by
  obtain ⟨K₀, r₀, hK₀, hr₀, near⟩ := recentering_near_identity
  obtain ⟨L, hL, lip⟩ := stackRadius_lipschitz
  obtain ⟨δ₀, hδ₀, native⟩ := native_near
  refine ⟨(L + 1) * (K₀ + 1), min r₀ (1 / (16 * K₀)), min (δ₀ / 2) (1 / 200), by positivity, by positivity, by positivity, ?_⟩
  intro θ b p η hb hp hη q X hq hs hX
  set P := annulusCylinderPosition (4 / 5) (StackOuter.cylinderPoint T₀ q) with hP
  let H := holeDist T₀ θ.toReal q
  have H0 : 0 ≤ H := Real.sqrt_nonneg _
  have H1 : H ≤ 1 / 200 := hs.trans (min_le_right _ _)
  have η0 : 0 ≤ η := (abs_nonneg b).trans hb
  let w : ℝ × ℝ := (q.1 - T₀, wrap (q.2 - θ.toReal))
  have w1 : |w.1| ≤ H := abs_sub_le_holeDist _ _ _
  have w2 : |w.2| ≤ H := abs_wrap_le_holeDist _ _ _
  have nw : ‖w‖ ≤ H := max_le w1 w2
  -- the frame without displacement
  let T := (halfFrame (4 / 5) θ).symm
  have fr (Z : ExteriorAmbient) : stackRadius θ 0 0 Z = flatRadius (chartPlane (T Z)) := by
    unfold stackRadius
    rw [stackFrame_symm, articleHalfRecenteringQTranspose_zero_parameters]
  -- the radius of the point of the catenoid
  have rad : 98 / 100 * (4 / 5 * H) ≤ stackRadius θ 0 0 P := by
    have e : chartPlane (T P) = nativeBoundaryHorizontal (4 / 5) θ.toReal w := by
      rw [hP, position_wrap (4 / 5) hq θ.toReal]
      have : q.1 = T₀ + w.1 := by simp only [w]; ring
      rw [this]
      rfl
    have k := native θ.toReal w (nw.trans_lt ((hs.trans (min_le_left _ _)).trans_lt (by linarith)))
    rw [fr, e]
    set N := nativeBoundaryHorizontal (4 / 5) θ.toReal w
    have k1 : |N.1 - 4 / 5 * w.1| ≤ 1 / 250 * ‖w‖ := (norm_fst_le (N - (4 / 5 : ℝ) • w)).trans k
    have k2 : |N.2 - 4 / 5 * w.2| ≤ 1 / 250 * ‖w‖ := (norm_snd_le (N - (4 / 5 : ℝ) • w)).trans k
    have e1 : flatRadius N = ‖(⟨N.1, N.2⟩ : ℂ)‖ := flatRadius_complex ⟨N.1, N.2⟩
    have e2 : 4 / 5 * H = ‖(⟨4 / 5 * w.1, 4 / 5 * w.2⟩ : ℂ)‖ := (norm_markCoord θ.toReal q).symm
    have e3 : ‖(⟨4 / 5 * w.1, 4 / 5 * w.2⟩ : ℂ) - ⟨N.1, N.2⟩‖ ≤ 1 / 125 * ‖w‖ := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      dsimp only
      rw [abs_sub_comm, abs_sub_comm (4 / 5 * w.2)]
      linarith
    have := norm_sub_norm_le (⟨4 / 5 * w.1, 4 / 5 * w.2⟩ : ℂ) ⟨N.1, N.2⟩
    rw [e1]
    linarith
  -- the centre
  have cen : ‖P - stackPoint θ 0 0‖ ≤ 1 / 8 := by
    have e : stackPoint θ 0 0 = annulusCylinderPosition (4 / 5) (boundaryCylinderPoint (4 / 5) θ) := by
      have k (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 8192) := (stack_radius_comparison near (θ := θ) (b := 0) (p := 0) (η := 0) (by simp) (by simp) hr₀ (by rw [mul_zero]; positivity) h0 h1).1
      refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
      rw [zero_add]
      refine (k (min ε (1 / 8192)) (by positivity) (min_le_right _ _)).trans ?_
      have : 0 < min ε (1 / 8192) := by positivity
      linarith [min_le_left ε (1 / 8192)]
    have low : ((StackOuter.cylinderPoint T₀ q).1 : ℝ) = q.1 := max_eq_right hq
    have c1 := centre_separation θ (StackOuter.cylinderPoint T₀ q) ((compact_position (by rw [low]; linarith [(abs_le.mp w1).2, show w.1 = q.1 - T₀ from rfl])).trans (by norm_num))
    have c2 : centreDistance (boundaryCylinderPoint (4 / 5) θ) (StackOuter.cylinderPoint T₀ q) = ‖P - stackPoint θ 0 0‖ := by
      rw [e, ← dist_eq_norm, dist_comm]; rfl
    let φ : Real.Angle := (StackOuter.cylinderPoint T₀ q).2
    have c3 : angleChord (φ - θ) ≤ H := by
      have e2 : φ - θ = ((wrap (q.2 - θ.toReal) : ℝ) : Real.Angle) := by
        rw [coe_wrap, Real.Angle.coe_sub, Real.Angle.coe_toReal]; rfl
      rw [e2]
      exact (angleChord_coe_le_abs _).trans w2
    rw [low, c2] at c1
    have c4 : q.1 - T₀ ≤ H := (le_abs_self _).trans w1
    change _ ≤ 9 * (q.1 - T₀ + angleChord (φ - θ)) at c1
    linarith
  -- the moved point
  let X' := halfFrame (4 / 5) θ (articleHalfRecenteringQTranspose b p (T X))
  have eX : stackRadius θ b p X = stackRadius θ 0 0 X' := by
    rw [fr]
    simp only [X', T, LinearIsometryEquiv.symm_apply_apply]
    unfold stackRadius
    rw [stackFrame_symm]
  have nP : ‖stackPoint θ 0 0‖ = 1 := stackPoint_norm _ _ _
  have nX : ‖T X‖ ≤ 2 := by
    rw [LinearIsometryEquiv.norm_map]
    have h1 := norm_le_norm_sub_add X P
    have h2 := norm_le_norm_sub_add P (stackPoint θ 0 0)
    linarith
  have mv : ‖X' - X‖ ≤ K₀ * η := by
    have h := near b p η hb hp (hη.trans_le (min_le_left _ _)) (T X) nX
    have e : X' - X = halfFrame (4 / 5) θ (articleHalfRecenteringQTranspose b p (T X) - T X) := by
      rw [map_sub]; simp only [X', T, LinearIsometryEquiv.apply_symm_apply]
    rw [e, LinearIsometryEquiv.norm_map]
    exact h
  have small : K₀ * η ≤ 1 / 16 := by
    have h := hη.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have d1 : ‖X' - P‖ ≤ K₀ * η + ‖X - P‖ := (norm_sub_le_norm_sub_add_norm_sub X' X P).trans (by linarith)
  have d2 : ‖X' - stackPoint θ 0 0‖ ≤ 1 / 4 := (norm_sub_le_norm_sub_add_norm_sub X' P _).trans (by linarith)
  have l := (abs_le.mp (lip θ 0 0 X' P d2 (by linarith)).2).1
  rw [eX]
  have x0 := norm_nonneg (X - P)
  have l2 : L * ‖X' - P‖ ≤ (L + 1) * (K₀ + 1) * (η + ‖X - P‖) := by
    calc L * ‖X' - P‖ ≤ (L + 1) * ((K₀ + 1) * (η + ‖X - P‖)) := mul_le_mul (by linarith) (d1.trans (by nlinarith [mul_nonneg hK₀.le x0])) (norm_nonneg _) (by linarith)
      _ = _ := by ring
  change 98 / 100 * (4 / 5 * H) ≤ _
  linarith


end Steklov.Realization.Nonlinear
