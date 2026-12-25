module

public import SteklovLean.Realization.Finite.BridgeSmoothTermsHolder
public import SteklovLean.Realization.Finite.NativeCentreBalls

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

/-- The complete selected Green self-error, including its reflected part,
has a uniform weighted scaled Holder bound on every puncture-centred patch
of a single balanced force branch. The radius is the original Euclidean
radial-angular distance from the source. -/
theorem forceBall_selected_self_scaled_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ T C₀ C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < T ∧ 0 < C₀ ∧ 0 < C ∧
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
          (∀ i : ZMod γ, ∀ r : ℝ, 0 < r → r ≤ T →
            let p := (((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d,doublingAngle z.1 i)
            let bg := fun x : ℝ × ℝ => τ*(A.background/d * upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x.1))
            let bd := fun x : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x
            let rest := finiteInteriorCylinderPolePullbackSumLift d
              (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
              (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
            let rem := fun f : (ℝ × ℝ → ℝ) => fun x => f x-f p-fderiv ℝ f p (x-p)
            let g := fun x => rem bg x+rem bd x+τ*rem rest x
            let D := Metric.ball p r
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
              C₀*(τ*A.fullWeight i)*r^2) ∧
          ∀ i : ZMod γ, ∀ w : ℝ × ℝ,
            let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
            let r := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖
            0 < r → r ≤ T →
            let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
            let D := Metric.ball w δ
            let g := fun x => (τ*A.fullWeight i)*nativeForceCentredError d a x
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,L,T₀,C₀,hr₀,hchosen,hL,hT₀,hC₀,hbranch⟩ := forceBall_smooth_terms_scaled_holder γ b k hα hα1
  obtain ⟨C,hC,hself⟩ := exists_nativeForceCentredError_ball_bound k 1 α (by norm_num) hα hα1
  let T := min T₀ (1/2)
  refine ⟨r₀,T,C₀,C,hr₀,hchosen,by dsimp [T]; positivity,hC₀,hC,?_⟩
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hbranch,hself,hgeometry 2 (by norm_num), realizationCriticalHeight_weighted_tendsto_zero.eventually_lt_const
    (by norm_num : (0:ℝ) < 1), nonreflectedCriticalParameters_eventually] with d hb hs hgeo hrate hpar F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hsmooth⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ.trans (min_le_left _ _))),?_,?_⟩
  · intro i r hr hrT
    exact hsmooth i r hr (hrT.trans (min_le_left _ _))
  ·
    intro i w a r hr hrT δ D g
    let A := criticalFiniteDoublingData d z.1 z.2.2.2
    let τ := waist γ b r₀ d F
    have hτ : 0 ≤ τ := (Real.exp_pos _).le
    have hwi : 0 ≤ A.fullWeight i := by have hh := hw i; linarith
    have hweight : 0 ≤ τ*A.fullWeight i := mul_nonneg hτ hwi
    have ha : |a| ≤ 1 := hpos i
    have hsource : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a := by
      have hh := (hgeo a (by linarith [abs_nonneg a])).1
      linarith
    have hheight : 0 < realizationCriticalHeight d+a := by
      have hh : 0 ≤ Real.artanh (realizationCriticalParameter d) :=
        Real.artanh_nonneg (Real.sqrt_nonneg _)
      linarith
    have h := hs a ha hheight hsource w hr (hrT.trans (min_le_right _ _))
    have hu : UniqueDiffOn ℝ D := Metric.isOpen_ball.uniqueDiffOn
    have hm : MemScaledHolder D k α r g := h.1.const_smul hu (τ*A.fullWeight i)
    refine ⟨hm,?_⟩
    have hn := h.2
    rw [show g = (τ*A.fullWeight i) • nativeForceCentredError d a by rfl,
      scaledHolderNorm_smul D hu h.1, Real.norm_eq_abs, abs_of_nonneg hweight]
    have hnonneg : 0 ≤ C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hrate.le hnonneg
    nlinarith
end SteklovLean.Realization.Finite.BridgeScale


