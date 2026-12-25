module

public import SteklovLean.Realization.Analytic.FilledGreenMeasurability
public import SteklovLean.Realization.Analytic.FilledZeroSourceIntegrability

@[expose] public section

/-! Identify the literal zero Green integral with the existing end-normalized
zero solution. Integrability is proved before splitting the integral. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set Neck

theorem integrableOn_filledZeroGreen_source {c d a t : ℝ} (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hW : IntegrableOn (fun s => zeroField s*q s) (Ioi a)) :
    IntegrableOn (fun s => filledZeroGreen c d a t s*q s) (Ioi a) := by
  have hc := (continuous_filledZeroGreen_source c d a t).mul hq
  have hf : IntegrableOn (fun s => filledZeroGreen c d a t s*q s) (Ioc a t) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht : IntegrableOn (fun s => filledZeroGreen c d a t s*q s) (Ioi t) := by
    have hw := (hW.mono_set (Ioi_subset_Ioi htt)).const_mul (filledRadialField c d a t/d)
    apply IntegrableOn.congr_fun hw _ measurableSet_Ioi
    intro s hs
    dsimp only
    rw [filledZeroGreen_eq_left hs.le]
    unfold filledZeroGreenLeft
    ring
  have he : Ioc a t∪Ioi t=Ioi a := by
    ext s
    constructor
    · rintro (hs|hs)
      · exact hs.1
      · exact lt_of_le_of_lt htt hs
    · intro hs
      by_cases hst : s≤t
      · exact Or.inl ⟨hs,hst⟩
      · exact Or.inr (lt_of_not_ge hst)
  rw [← he]
  exact hf.union ht

theorem integral_filledZeroGreen_eq_primitive {c d a t : ℝ} (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hW : IntegrableOn (fun s => zeroField s*q s) (Ioi a)) :
    (∫ s in Ioi a, filledZeroGreen c d a t s*q s)=
      filledZeroPrimitiveSolution c d a (∫ s in Ioi a, zeroField s*q s) q t := by
  have hG := integrableOn_filledZeroGreen_source (c := c) (d := d) htt hq hW
  have hsplit := intervalIntegral.integral_interval_add_Ioi hG (hG.mono_set (Ioi_subset_Ioi htt))
  have hWsplit := intervalIntegral.integral_interval_add_Ioi hW (hW.mono_set (Ioi_subset_Ioi htt))
  have hfinite : (∫ s in a..t, filledZeroGreen c d a t s*q s)=
      (zeroField t/d)*(∫ s in a..t, filledRadialField c d a s*q s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s∈Icc a t := by simpa only [uIcc_of_le htt] using hs
    dsimp only
    rw [filledZeroGreen_eq_right hs'.2]
    unfold filledZeroGreenRight
    ring
  have htail : (∫ s in Ioi t, filledZeroGreen c d a t s*q s)=
      (filledRadialField c d a t/d)*(∫ s in Ioi t, zeroField s*q s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [filledZeroGreen_eq_left hs.le]
    unfold filledZeroGreenLeft
    ring
  rw [hfinite,htail] at hsplit
  unfold filledZeroPrimitiveSolution
  rw [← hsplit,← hWsplit]
  ring

theorem integral_filledZeroGreen_eq_candidate {c d a t : ℝ} (hd : d≠0) (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hU : IntegrableOn (fun s => filledRadialField c d a s*q s) (Ioi a))
    (hW : IntegrableOn (fun s => zeroField s*q s) (Ioi a)) :
    (∫ s in Ioi a, filledZeroGreen c d a t s*q s)=filledZeroCandidate c d a q t := by
  rw [integral_filledZeroGreen_eq_primitive htt hq hW,
    filledZeroCandidate_eq_primitive hd htt hq hU hW]

theorem integral_filledZeroGreen_eq_candidate_of_decay {c d δ A a t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    (∫ s in Ioi a, filledZeroGreen c d a t s*q s)=filledZeroCandidate c d a q t :=
  integral_filledZeroGreen_eq_candidate hd htt hq
    (integrable_filledRadialField_source hd hc hδ hA hq hdecay)
    (integrable_zeroField_source hδ hA hq hdecay)

end Steklov.Realization.Analytic
