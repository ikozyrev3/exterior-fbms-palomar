module

public import SteklovLean.Realization.Analytic.FilledFirstSourceIntegrability

@[expose] public section

/-! Actual first Green potential: closed-end derivatives, equation, C2 and
Robin boundary, with all source integrability derived from decay. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

def filledFirstPotentialDerivative (c a : ℝ) (q : ℝ → ℝ) : ℝ → ℝ :=
  filledFirstPrimitiveDerivative c a (∫ s : ℝ in Ioi a, firstField s*q s) q

theorem hasDerivWithinAt_filledFirstPotential {c δ A a t : ℝ}
    (hδ : 0≤δ) (hA : 0≤A) (htt : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledFirstPotential c a q)
      (filledFirstPotentialDerivative c a q t) (Ici a) t := by
  apply (hasDerivAt_filledFirstPrimitiveSolution c a _ hq t).hasDerivWithinAt.congr
  · intro r hr
    exact filledFirstPotential_eq_primitive_of_decay hδ hA hr hq hdecay
  · exact filledFirstPotential_eq_primitive_of_decay hδ hA htt hq hdecay

theorem hasDerivWithinAt_filledFirstPotentialDerivative {c δ A a t : ℝ}
    (hn : filledFirstDenominator c a≠0) (hδ : 0≤δ) (hA : 0≤A) (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledFirstPotentialDerivative c a q)
      (q t+(1-2*neckPotential t)*filledFirstPotential c a q t) (Ici a) t := by
  rw [filledFirstPotential_eq_primitive_of_decay hδ hA htt hq hdecay]
  exact (hasDerivAt_filledFirstPrimitiveDerivative hn _ hq t).hasDerivWithinAt

theorem contDiffOn_two_filledFirstPotential {c δ A a : ℝ}
    (hn : filledFirstDenominator c a≠0) (hδ : 0≤δ) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    ContDiffOn ℝ 2 (filledFirstPotential c a q) (Ici a) := by
  apply (contDiff_two_filledFirstPrimitiveSolution hn
    (∫ s : ℝ in Ioi a, firstField s*q s) hq).contDiffOn.congr
  intro r hr
  exact filledFirstPotential_eq_primitive_of_decay hδ hA hr hq hdecay

theorem hasDerivWithinAt_filledFirstPotential_robin {c δ A a : ℝ}
    (hδ : 0≤δ) (hA : 0≤A) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledFirstPotential c a q)
      (c*filledFirstPotential c a q a) (Ici a) a := by
  let J := ∫ s : ℝ in Ioi a, firstField s*q s
  apply ((hasDerivAt_filledFirstPrimitiveSolution c a J hq a).hasDerivWithinAt.congr
    (fun r hr => filledFirstPotential_eq_primitive_of_decay hδ hA hr hq hdecay)
    (filledFirstPotential_eq_primitive_of_decay hδ hA le_rfl hq hdecay)).congr_deriv
  rw [filledFirstPotential_eq_primitive_of_decay hδ hA le_rfl hq hdecay]
  have hr := filledFirstPrimitiveSolution_robin c a J hq
  rw [(hasDerivAt_filledFirstPrimitiveSolution c a J hq a).deriv] at hr
  linarith only [hr]

theorem modeJacobi_filledFirstPotential_of_decay {c δ A a t : ℝ}
    (hn : filledFirstDenominator c a≠0) (hδ : 0≤δ) (hA : 0≤A)
    (htt : a<t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    modeJacobi 1 (filledFirstPotential c a q) t=q t := by
  have he : filledFirstPotential c a q =ᶠ[nhds t]
      filledFirstPrimitiveSolution c a (∫ s : ℝ in Ioi a, firstField s*q s) q := by
    filter_upwards [eventually_gt_nhds htt] with r hr
    exact filledFirstPotential_eq_primitive_of_decay hδ hA hr.le hq hdecay
  unfold modeJacobi
  rw [he.deriv.deriv_eq,he.eq_of_nhds]
  exact modeJacobi_filledFirstPrimitiveSolution hn _ hq t

end Steklov.Realization.Analytic
