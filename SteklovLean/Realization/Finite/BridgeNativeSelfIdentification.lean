module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BridgeLogCorrectionHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

/-- The jointly estimated native self error and logarithmic correction are
exactly the first-order remainder of the actual regularized Green pole. -/
theorem selected_native_regular_remainder_eq {d a : ℝ}
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (w : ℝ × ℝ)
    (hs : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a)
    (ht : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d+a+w.1)
    (hφ : -Real.pi < w.2 ∧ w.2 ≤ Real.pi)
    (hne : Complex.exp (((realizationCriticalHeight d+a+w.1 : ℝ) : ℂ) +
      (w.2 : ℂ)*Complex.I) ≠ Complex.exp ((realizationCriticalHeight d+a : ℝ) : ℂ)) :
    interiorPoleRegularPartLift (realizationCriticalParameter d) (realizationCriticalHeight d+a)
      (realizationCriticalHeight d+a+w.1,w.2) -
        (selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+a) +
          (1+deriv (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d+a))/2*w.1) =
      smoothLogarithmicPoleCorrection w+nativeForceCentredError d a w := by
  have he := nativeRegularTwoPointError_eq hc hc1 hs ht hφ hne
  have he' : nativeCriticalTwoPointError d (nativeFixedSourceCoordinates a w) =
      interiorTwoPointError (realizationCriticalParameter d)
        (realizationCriticalHeight d+a+w.1) (realizationCriticalHeight d+a) w.2 := by
    simp [nativeCriticalTwoPointError,nativeFixedSourceCoordinates,add_assoc,sub_zero]
  unfold nativeRegularTwoPointError at he
  unfold nativeForceCentredError
  rw [he']
  change interiorPoleRegularPartLift _ _ _ - _ = _
  change interiorPoleRegularPartLift _ _ _ - (w.1/2+smoothLogarithmicPoleCorrection w) = _ at he
  linarith


/-- The joint bound applies to the actual regularized Green pole on any local patch satisfying the explicit native-domain conditions. -/
theorem forceBall_full_local_regular_pole_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < T ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          let τ := waist γ b r₀ d F
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          (∀ i j : ZMod γ, i ≠ j → ∀ θ t : ℝ, |θ| ≤ T →
            0 < articlePoleNativeChordSeparation
              (finitePoleTargetSourceCoordinates t ((A.fullPole j).1.1 : ℝ)
                (doublingAngle z.1 i+θ) ((A.fullPole j).1.2))) ∧
          ∀ i : ZMod γ, ∀ w : ℝ × ℝ,
            let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
            let p := (a,doublingAngle z.1 i)
            let r := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖
            0 < r → r ≤ T →
            let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
            (∀ x ∈ Metric.ball w δ,
              Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a ∧
              Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d+a+x.1 ∧
              (-Real.pi < x.2 ∧ x.2 ≤ Real.pi) ∧
              Complex.exp (((realizationCriticalHeight d+a+x.1 : ℝ) : ℂ)+(x.2 : ℂ)*Complex.I) ≠
                Complex.exp ((realizationCriticalHeight d+a : ℝ) : ℂ)) →
            let bg := fun x : ℝ × ℝ => τ*(A.background/d * upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x.1))
            let bd := fun x : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x
            let rest := finiteInteriorCylinderPolePullbackSumLift d
              (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
              (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
            let rem := fun f : (ℝ × ℝ → ℝ) => fun x => f x-f p-fderiv ℝ f p (x-p)
            let g := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+
              (τ*A.fullWeight i)*(interiorPoleRegularPartLift (realizationCriticalParameter d)
                (realizationCriticalHeight d+a) (realizationCriticalHeight d+a+x.1,x.2) -
                (selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+a) +
                (1+deriv (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d+a))/2*x.1))
            let D := Metric.ball w δ
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_local_with_log_correction γ b k hα hα1
  refine ⟨r₀,T,C,hr₀,hchosen,hT,hC,?_⟩
  filter_upwards [hbranch,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d hb hd hd1 F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ)),?_⟩
  intro i w a p r hr hrT δ hgeom bg bd rest rem g D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let f := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+
    (τ*A.fullWeight i)*nativeForceCentredError d a x+
      (τ*A.fullWeight i)*smoothLogarithmicPoleCorrection x
  have hf := hfull i w hr hrT
  have he : EqOn f g D := by
    intro x hx
    obtain ⟨hs,ht,hangle,hne⟩ := hgeom x hx
    have hh := selected_native_regular_remainder_eq hc.1 hc.2 x hs ht hangle hne
    dsimp [f,g]
    rw [hh]
    ring
  refine ⟨hf.1.congr he,?_⟩
  have hn : scaledHolderNorm D k α r f = scaledHolderNorm D k α r g := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr D k α r he]
  rw [← hn]
  exact hf.2

end SteklovLean.Realization.Finite.BridgeScale


