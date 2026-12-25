module

public import SteklovLean.Realization.Analytic.AuxiliaryConormalReference
public import SteklovLean.Realization.Analytic.HalfTube
public import SteklovLean.Realization.Analytic.NearIdentity
public import SteklovLean.Realization.Analytic.SheetTraceMaps

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the heights in the chart of a half cut.** At a half centre `(a, θ)` the flat coordinate of the sheet is that of the half collar: the point `r e^{ix}` is `markPoint c θ (r e^{ix})`.
Hence the traces of a height are the one-sided derivatives of `(ρ, φ) ↦ u (markPoint c θ (R e^{ρ + iφ}))`, and at the scale and the parameter of the stacking the map of
`CollarPiece.exists_height_trace_map` is the difference of its derivatives along the two auxiliary conormals (`CollarPiece.exists_conormal_perturbation`). -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_d393828c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The conformal factor at the flat side is `c`. -/
theorem filledDoublingScale_side {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) : filledDoublingScale d (filledDoublingA d) = filledDoublingC d := by
  rw [filledDoublingScale, filledDoubling_sech_eq hd0 hd, mul_assoc, inv_mul_cancel₀ (Real.cosh_pos _).ne', mul_one]

theorem re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
theorem im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

/-- **The flat coordinates agree** at a half centre. -/
theorem ray_eq_markPoint {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (θ x r : ℝ) :
    filledPhysicalRadialCurve (filledDoublingScale d (filledDoublingA d)) (filledDoublingA d, θ) (x : AddCircle (2 * Real.pi)) r =
      markPoint (filledDoublingC d) θ ((r : ℂ) * Complex.exp (Jets.planeC (0, x))) := by
  rw [filledDoublingScale_side hd0 hd]
  change (filledDoublingA d + r * 1 * circleCosine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / _, θ + r * 1 * circleSine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / _) = _
  rw [circleFirstCosine_real, circleFirstSine_real]
  have e : (r : ℂ) * Complex.exp (Jets.planeC (0, x)) = ((r * Real.cos x : ℝ) : ℂ) + ((r * Real.sin x : ℝ) : ℂ) * Complex.I := by
    rw [Jets.planeC_apply, Complex.mk_eq_add_mul_I]
    push_cast
    rw [zero_add, Complex.exp_mul_I]
    ring
  rw [e, markPoint, re_ofReal_add_mul_I, im_ofReal_add_mul_I, mul_one]
  rfl

/-- A height in the logarithmic polar chart of a half cut. -/
def chartHeight (c R θ : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := u (markPoint c θ ((R : ℂ) * Complex.exp (Jets.planeC x)))

theorem polar_scale (R ρ x : ℝ) : (R : ℂ) * Complex.exp (Jets.planeC (ρ, x)) = ((R * Real.exp ρ : ℝ) : ℂ) * Complex.exp (Jets.planeC (0, x)) := by
  rw [Jets.planeC_apply, Jets.planeC_apply, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  rw [zero_add, Complex.exp_add]
  ring

variable {T : ReferenceSheet} {R : ℝ} {α : ℝ≥0} {u : ℝ × ℝ → ℝ} {Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j} {W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j}

/-- **The derivative trace is `-∂_ρ u`** in the chart of the cut. -/
theorem ReferenceSheet.HasTraces.chart_radial (h : T.HasTraces R u Y W) (hR : 0 < R) (j : Fin T.β) (x : NeckHalfAngle) :
    HasDerivWithinAt (fun ρ => chartHeight (filledDoublingC T.d) R (T.θH j) u (ρ, x.val)) (-(halfDerivativeAt j W).val.val.1 x) (Ici 0) 0 := by
  have h1 := (h.differentiable (.inr j) x).hasDerivWithinAt
  have h2 : -R * derivWithin (fun r => u (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH j) (x.val : AddCircle (2 * Real.pi)) r)) (Ici R) R =
      (halfDerivativeAt j W).val.val.1 x := h.normal (.inr j) x
  have h3 : HasDerivWithinAt (fun r => u (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH j) (x.val : AddCircle (2 * Real.pi)) r))
      (derivWithin (fun r => u (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH j) (x.val : AddCircle (2 * Real.pi)) r)) (Ici R) R) (Ici R) (R * Real.exp 0) := by
    rw [Real.exp_zero, mul_one]
    exact h1
  have h4 : HasDerivWithinAt (fun ρ => R * Real.exp ρ) (R * Real.exp 0) (Ici 0) 0 := ((Real.hasDerivAt_exp 0).const_mul R).hasDerivWithinAt
  have h5 := h3.comp (0 : ℝ) h4 fun ρ (hρ : 0 ≤ ρ) => (le_mul_of_one_le_right hR.le (Real.one_le_exp hρ) : R ≤ R * Real.exp ρ)
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ρ => ?_) ?_
  · rw [← h2, Real.exp_zero]
    ring
  all_goals
    change u _ = u _
    rw [polar_scale, ← ray_eq_markPoint T.pole.le T.le_half]

/-- **The value trace** and its derivative in the chart of the cut. -/
theorem ReferenceSheet.HasTraces.chart_angular (h : T.HasTraces R u Y W) (j : Fin T.β) (x : NeckHalfAngle) :
    HasDerivWithinAt (fun φ => chartHeight (filledDoublingC T.d) R (T.θH j) u (0, φ)) ((halfValueAt j Y).val.val.2.1 x) HalfAngle x.val := by
  have key (φ : NeckHalfAngle) : chartHeight (filledDoublingC T.d) R (T.θH j) u (0, φ.val) = jetFunction (halfValueAt j Y).val φ.val := by
    have h1 : u (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH j) (φ.val : AddCircle (2 * Real.pi)) R) = (halfValueAt j Y).val.val.1 φ :=
      h.values (.inr j) φ
    rw [ray_eq_markPoint T.pole.le T.le_half] at h1
    exact h1.trans (intervalExtension_on_interval lt_halfAngle.le _ φ).symm
  exact (intervalJet_hasDerivWithinAt (halfValueAt j Y).val x).congr (fun φ hφ => key ⟨φ, hφ⟩) (key x)

theorem IsTraceDifference.apply {a₁ a₂ b₁ b₂ : ℝ → ℝ} {Y : HalfNeumannC2Jet α} {W N : HalfNeumannC1Jet α} (h : IsTraceDifference a₁ a₂ b₁ b₂ Y W N) (x : NeckHalfAngle) (hx : |x.val| < Real.pi / 2)
    {p q : ℝ} (hp : p = -W.val.val.1 x) (hq : q = Y.val.val.2.1 x) : N.val.val.1 x = (b₁ x.val * p + b₂ x.val * q) - (a₁ x.val * p + a₂ x.val * q) := by
  rw [h x hx, hp, hq]
  ring

/-- A trace difference in terms of the derivatives in the chart of the cut. -/
theorem SheetHeightData.conormal_apply (H : SheetHeightData) (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) {K R : ℝ} (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (hd : H.T.d = -(7 / 25)) (hR : R = H.R) (j : Fin H.T.β)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ → ℝ} {N : H.Space → HalfNeumannC1Jet H.α}
    (hN : ∀ v Y W, H.T.HasTraces H.R (H.toFun v) Y W → IsTraceDifference (fun φ => R * f₁ R φ) (fun φ => R * f₂ R φ) (fun φ => R * g₁ R φ) (fun φ => R * g₂ R φ) (halfValueAt j Y) (halfDerivativeAt j W) (N v))
    (v : H.Space) (x : NeckHalfAngle) (hx : |x.val| < Real.pi / 2) (p q : ℝ) (hp : HasDerivWithinAt (fun ρ => chartHeight (4 / 5) H.R (H.T.θH j) (H.toFun v) (ρ, x.val)) p (Ici 0) 0)
    (hq : HasDerivWithinAt (fun φ => chartHeight (4 / 5) H.R (H.T.θH j) (H.toFun v) (0, φ)) q HalfAngle x.val) :
    (N v).val.val.1 x = H.R * (g₁ H.R x.val * p + g₂ H.R x.val * q) - H.R * (f₁ H.R x.val * p + f₂ H.R x.val * q) := by
  subst hR
  obtain ⟨P, Q, h⟩ := H.exists_trace_maps hα hα1 hfar hr
  have hc : filledDoublingC H.T.d = 4 / 5 := by rw [hd, filledDoublingC_stacking]
  have h1 := (h v).1.chart_radial H.pos j x
  have h2 := (h v).1.chart_angular j x
  rw [hc] at h1 h2
  have e1 : p = -(halfDerivativeAt j (Q v)).val.val.1 x := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hp h1
  have e2 : q = (halfValueAt j (P v)).val.val.2.1 x := (uniqueDiffOn_Icc lt_halfAngle x.val x.property).eq_deriv _ hq h2
  refine ((hN v _ _ (h v).1).apply x hx e1 e2).trans ?_
  ring


end Steklov.Realization.Analytic
