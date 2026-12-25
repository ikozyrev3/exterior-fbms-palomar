module

public import SteklovLean.Realization.Analytic.FilledZeroSourceIntegrability

@[expose] public section

/-! Actual one-sided derivatives, C2 regularity and Robin data of the
renormalized zero-mode candidate on the closed half-line. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set Neck

def filledZeroCandidateDerivative (c d t₀ : ℝ) (q : ℝ → ℝ) : ℝ → ℝ :=
  filledZeroPrimitiveDerivative c d t₀ (∫ s : ℝ in Ioi t₀, zeroField s*q s) q

theorem hasDerivWithinAt_filledZeroCandidate {c d δ A t₀ t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : t₀≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledZeroCandidate c d t₀ q)
      (filledZeroCandidateDerivative c d t₀ q t) (Ici t₀) t := by
  apply (hasDerivAt_filledZeroPrimitiveSolution c d t₀ _ hq t).hasDerivWithinAt.congr
  · intro s hs
    exact filledZeroCandidate_eq_primitive_of_decay hd hc hδ hA hs hq hdecay
  · exact filledZeroCandidate_eq_primitive_of_decay hd hc hδ hA htt hq hdecay

theorem hasDerivWithinAt_filledZeroCandidateDerivative {c d δ A t₀ t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : t₀≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledZeroCandidateDerivative c d t₀ q)
      (q t-2*neckPotential t*filledZeroCandidate c d t₀ q t) (Ici t₀) t := by
  rw [filledZeroCandidate_eq_primitive_of_decay hd hc hδ hA htt hq hdecay]
  exact (hasDerivAt_filledZeroPrimitiveDerivative hd c t₀ _ hq t).hasDerivWithinAt

theorem contDiffOn_two_filledZeroCandidate {c d δ A t₀ : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    ContDiffOn ℝ 2 (filledZeroCandidate c d t₀ q) (Ici t₀) := by
  apply (contDiff_two_filledZeroPrimitiveSolution hd c t₀
    (∫ s : ℝ in Ioi t₀, zeroField s*q s) hq).contDiffOn.congr
  intro s hs
  exact filledZeroCandidate_eq_primitive_of_decay hd hc hδ hA hs hq hdecay

theorem hasDerivWithinAt_filledZeroCandidate_robin {c d δ A t₀ : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A)
    (hw : zeroField t₀=c) (hcritical : d=1-2*c^2)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledZeroCandidate c d t₀ q)
      (c*filledZeroCandidate c d t₀ q t₀) (Ici t₀) t₀ := by
  have h := hasDerivWithinAt_filledZeroCandidate hd hc hδ hA le_rfl hq hdecay
  have hr := filledZeroPrimitiveSolution_robin hw hcritical
    (∫ s : ℝ in Ioi t₀, zeroField s*q s) hq
  rw [(hasDerivAt_filledZeroPrimitiveSolution c d t₀ _ hq t₀).deriv] at hr
  apply h.congr_deriv
  rw [filledZeroCandidate_eq_primitive_of_decay hd hc hδ hA le_rfl hq hdecay]
  change filledZeroPrimitiveDerivative c d t₀ _ q t₀=_
  linarith only [hr]


end Steklov.Realization.Analytic
