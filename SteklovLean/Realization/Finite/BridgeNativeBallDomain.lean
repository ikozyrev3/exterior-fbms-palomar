module

public import SteklovLean.Realization.Finite.BridgeNativeSelfIdentification

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

/-- Every point in the standard native puncture patch remains in the
cylinder, lies in the principal angle strip and differs from the source. -/
theorem native_selected_ball_domain {d a : ℝ} (w : ℝ × ℝ)
    (hs : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+a)
    (hr : 0 < ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖)
    (hr1 : ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖ ≤ 1/2) :
    let r := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖
    let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
    ∀ x ∈ Metric.ball w δ,
      Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a ∧
      Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d+a+x.1 ∧
      (-Real.pi < x.2 ∧ x.2 ≤ Real.pi) ∧
      Complex.exp (((realizationCriticalHeight d+a+x.1 : ℝ) : ℂ)+(x.2 : ℂ)*Complex.I) ≠
        Complex.exp ((realizationCriticalHeight d+a : ℝ) : ℂ) := by
  intro r δ x hx
  have hmap : nativeFixedSourceCoordinates a x ∈ Metric.ball (nativeFixedSourceCoordinates a w) δ := by
    change dist (nativeFixedSourceCoordinates a x) (nativeFixedSourceCoordinates a w) < δ
    rw [nativeFixedSource_dist_eq]
    exact hx
  obtain ⟨_,_,_,_,hsep⟩ := nativeCentre_ball_geometry a w r hr rfl
  obtain ⟨hlo,hhi⟩ := hsep _ hmap
  have hhi1 : ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a x)‖ ≤ 1 := by linarith
  have hn : ‖x‖ ≤ 1 := (nativeFixedSource_radius_bounds a x).1.trans hhi1
  have hx1 : |x.1| ≤ 1 := (by simpa [Real.norm_eq_abs] using norm_fst_le x : |x.1| ≤ ‖x‖).trans hn
  have hx2 : |x.2| ≤ 1 := (by simpa [Real.norm_eq_abs] using norm_snd_le x : |x.2| ≤ ‖x‖).trans hn
  have hexp := native_exp_ne_of_relativePlane (q := nativeFixedSourceCoordinates a x) (by linarith) hhi1
  have hexp' : Complex.exp (((a+x.1 : ℝ) : ℂ)+(x.2 : ℂ)*Complex.I) ≠ Complex.exp (a : ℂ) := by
    simpa [nativeFixedSourceCoordinates] using hexp
  have hexp'' := relativeComplexPoints_translate_ne (realizationCriticalHeight d) (a+x.1) a x.2 hexp'
  refine ⟨by linarith, by linarith [abs_le.mp hx1], ?_, ?_⟩
  · have hh := abs_le.mp hx2
    constructor <;> linarith [Real.pi_gt_three]
  · simpa only [add_assoc] using hexp''

/-- On each puncture patch, source separation alone supplies all native-domain conditions for the full local bound. -/
theorem forceBall_full_local_regular_pole_far_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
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
            Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+a →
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
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_local_regular_pole_holder γ b k hα hα1
  refine ⟨r₀,min T (1/2),C,hr₀,hchosen,by positivity,hC,?_⟩
  filter_upwards [hbranch] with d hb F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ.trans (min_le_left _ _))),?_⟩
  intro i w a p r hr hrT δ hs
  have hgeom := native_selected_ball_domain w hs hr (hrT.trans (min_le_right _ _))
  exact hfull i w hr (hrT.trans (min_le_left _ _)) hgeom

/-- The source separation is uniform for all poles on the actual balanced branch, with no extra patch assumptions. -/
theorem forceBall_full_local_regular_pole_uniform_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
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
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_local_regular_pole_far_holder γ b k hα hα1
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨r₀,T,C,hr₀,hchosen,hT,hC,?_⟩
  filter_upwards [hbranch,hgeometry 2 (by norm_num)] with d hb hgeo F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ)),?_⟩
  intro i w a p r hr hrT δ
  have ha : |a| ≤ 2 := by have hh := hpos i; linarith
  have hs := (hgeo a ha).1
  exact hfull i w hr hrT hs

end SteklovLean.Realization.Finite.BridgeScale


