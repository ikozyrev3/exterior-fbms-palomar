module

public import SteklovLean.Realization.Finite.BridgeNativeBallDomain
public import SteklovLean.Realization.Finite.ExactFullRegularPartChart

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
set_option backward.isDefEq.respectTransparency false

/-- The native selected-pole chart has the explicit genuine first jet and
its exact centred remainder is the one controlled by the local estimates. -/
theorem selected_chart_exact_regular_remainder
    {I J : Type*} [Fintype I] [Fintype J] (d : ℝ)
    (A : FiniteDoublingData (realizationCriticalParameter d) I J) (i : I)
    (β τ : ℝ) (w : ℝ × ℝ)
    (hβ : (A.fullPole i).1.2 = (β : AddCircle (2*Real.pi)))
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hcrit : criticality (realizationCriticalParameter d) ≠ 0)
    (hs : Real.artanh (realizationCriticalParameter d) < ((A.fullPole i).1.1 : ℝ))
    (ht : Real.artanh (realizationCriticalParameter d) ≤ ((A.fullPole i).1.1 : ℝ)+w.1)
    (hφ : |w.2| < Real.pi)
    (hne : Complex.exp (((((A.fullPole i).1.1 : ℝ)+w.1 : ℝ) : ℂ)+(w.2 : ℂ)*Complex.I) ≠
      Complex.exp (((A.fullPole i).1.1 : ℝ) : ℂ)) :
    let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
    let p := (a,β)
    let f := fun y => τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i y
    f (p+w)-f p-fderiv ℝ f p w =
      (τ*A.fullWeight i)*(smoothLogarithmicPoleCorrection w+nativeForceCentredError d a w) := by
  intro a p f
  let c := realizationCriticalParameter d
  let H := realizationCriticalHeight d
  let s : ℝ := ((A.fullPole i).1.1 : ℝ)
  let v := (H,-β)
  let raw := fun y : ℝ × ℝ => τ*A.fullWeight i*interiorPoleRegularPartLift c s y
  let g := fun y : ℝ × ℝ => raw (y+v)
  have ha : H+a = s := by dsimp [H,a,s]; ring
  have hp : p+v = (s,0) := by ext <;> simp [p,v,← ha,add_comm]
  have hαcast : (β : Real.Angle) = finitePoleCircleAngle (A.fullPole i).1.2 := by
    change (β : AddCircle (2*Real.pi)) = (A.fullPole i).1.2
    exact hβ.symm
  have hvalue (y : ℝ × ℝ) (hyfar : Real.artanh c ≤ H+y.1) (hyθ : |y.2-β| < Real.pi) : f y = g y := by
    have hangle : Real.Angle.toReal ((y.2 : Real.Angle)-finitePoleCircleAngle (A.fullPole i).1.2) = y.2-β := by
      rw [← hαcast, ← Real.Angle.coe_sub]
      exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hyθ).1,(abs_lt.mp hyθ).2.le⟩
    dsimp [f,finiteDoublingSelectedFullPoleRegularPartChartLift]
    rw [dif_pos hyfar,interiorCylinderPoleRegularPart_eq_lift]
    change τ*(A.fullWeight i*interiorPoleRegularPartLift c s
      (H+y.1,Real.Angle.toReal ((y.2 : Real.Angle)-finitePoleCircleAngle (A.fullPole i).1.2))) = _
    rw [hangle]
    have hv : y+v = (H+y.1,y.2-β) := by ext <;> simp [v] <;> ring
    dsimp [g,raw]
    rw [hv]
    ring
  have hlocal : f =ᶠ[𝓝 p] g := by
    have hopen : IsOpen {y : ℝ × ℝ | Real.artanh c < H+y.1 ∧ |y.2-β| < Real.pi} :=
      (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
        (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
    have hmem : p ∈ {y : ℝ × ℝ | Real.artanh c < H+y.1 ∧ |y.2-β| < Real.pi} := by
      simp only [Set.mem_setOf_eq,p,Prod.fst,Prod.snd,sub_self,abs_zero]
      exact ⟨by simpa [c,ha] using hs,Real.pi_pos⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact hvalue y hy.1.le hy.2
  have hraw := (interiorPoleRegularPartLift_hasFDerivAt_pole hc hc1 hcrit hs).const_mul (τ*A.fullWeight i)
  have hmap : HasFDerivAt (fun y : ℝ × ℝ => y+v) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
    simpa using (hasFDerivAt_id p).add_const v
  have hder := (show HasFDerivAt raw _ (p+v) from by rw [hp]; exact hraw).comp p hmap
  have hder' : fderiv ℝ g p w = (τ*A.fullWeight i)*((1+deriv (selfForceR1 c) s)/2*w.1) := by
    change fderiv ℝ (raw ∘ (fun y : ℝ × ℝ => y+v)) p w = _
    rw [hder.fderiv]
    simp [ContinuousLinearMap.comp_apply,c,s]
  have hpoint : f (p+w) = g (p+w) := by
    apply hvalue
    · change Real.artanh c ≤ H+(a+w.1)
      have hh : Real.artanh c ≤ s+w.1 := ht
      linarith
    · simpa [p] using hφ
  have ha' : realizationCriticalHeight d+a = s := ha
  have hs' : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a := by rw [ha']; exact hs
  have ht' : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d+a+w.1 := by rw [ha']; exact ht
  have hne' : Complex.exp (((realizationCriticalHeight d+a+w.1 : ℝ) : ℂ)+(w.2 : ℂ)*Complex.I) ≠
      Complex.exp ((realizationCriticalHeight d+a : ℝ) : ℂ) := by rw [ha']; exact hne
  have hreg := selected_native_regular_remainder_eq (d := d) (a := a) hc hc1 w hs' ht'
    ⟨(abs_lt.mp hφ).1,(abs_lt.mp hφ).2.le⟩ hne'
  rw [ha'] at hreg
  rw [hpoint,hlocal.eq_of_nhds,hlocal.fderiv_eq,hder']
  dsimp [g,raw]
  rw [hp]
  have hpw : p+w+v = (s+w.1,w.2) := by ext <;> simp [p,v,← ha] <;> ring
  rw [hpw]
  have hvalue0 : interiorPoleRegularPartLift c s (s,0) = selfForceR1 c s := by
    have hh := nativeRegularTwoPointError_at_zero hc hc1 hs
    have hz : smoothLogarithmicPoleCorrection (0 : ℝ × ℝ) = 0 := by
      change smoothLogarithmicPoleCorrection (0,0) = 0
      exact smoothLogarithmicPoleCorrection_zero
    simpa [nativeRegularTwoPointError,hz] using hh
  rw [hvalue0]
  change interiorPoleRegularPartLift c s (s+w.1,w.2) -
    (selfForceR1 c s + (1+deriv (selfForceR1 c) s)/2*w.1) = _ at hreg
  have hh := congrArg (fun t : ℝ => (τ*A.fullWeight i)*t) hreg
  nlinarith

/-- The local bound uses the actual selected chart and its genuine first derivative. -/
theorem forceBall_full_local_selected_chart_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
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
              (τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i (p+x) -
                τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i p -
                fderiv ℝ (fun y => τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i y) p x)
            let D := Metric.ball w δ
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_local_regular_pole_uniform_holder γ b k hα hα1
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨r₀,min T (1/2),C,hr₀,hchosen,by positivity,hC,?_⟩
  filter_upwards [hbranch,hgeometry 2 (by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hgeo hd hdhalf F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]
    exact hd.ne'
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ.trans (min_le_left _ _))),?_⟩
  intro i w a p r hr hrT δ bg bd rest rem g D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let f := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+
    (τ*A.fullWeight i)*(interiorPoleRegularPartLift (realizationCriticalParameter d)
      (realizationCriticalHeight d+a) (realizationCriticalHeight d+a+x.1,x.2) -
      (selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+a) +
      (1+deriv (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d+a))/2*x.1))
  have hβ : (A.fullPole i).1.2 = (p.2 : AddCircle (2*Real.pi)) := by
    simp [A,p,criticalFiniteDoublingData]
  have ha : |a| ≤ 2 := by have hh := hpos i; linarith
  have hsource := (hgeo a ha).1
  have hs : Real.artanh (realizationCriticalParameter d) < ((A.fullPole i).1.1 : ℝ) := by
    dsimp [a,A] at hsource
    linarith
  have hf := hfull i w hr (hrT.trans (min_le_left _ _))
  have hr1 : r ≤ 1/2 := hrT.trans (min_le_right _ _)
  have hgeom := native_selected_ball_domain w hsource hr hr1
  have he : EqOn f g D := by
    intro x hx
    obtain ⟨_,ht,hangle,hne⟩ := hgeom x hx
    have hmap : nativeFixedSourceCoordinates a x ∈ Metric.ball (nativeFixedSourceCoordinates a w) δ := by
      change dist (nativeFixedSourceCoordinates a x) (nativeFixedSourceCoordinates a w) < δ
      rw [nativeFixedSource_dist_eq]
      exact hx
    obtain ⟨_,_,_,_,hsep⟩ := nativeCentre_ball_geometry a w r hr rfl
    have hnorm : ‖x‖ ≤ 1 := (nativeFixedSource_radius_bounds a x).1.trans (by
      have hh := (hsep _ hmap).2
      linarith)
    have hx2 : |x.2| ≤ 1 := (by simpa [Real.norm_eq_abs] using norm_snd_le x : |x.2| ≤ ‖x‖).trans hnorm
    have hangle' : |x.2| < Real.pi := by linarith [Real.pi_gt_three]
    have hpole : ((A.fullPole i).1.1 : ℝ) = realizationCriticalHeight d+a := by dsimp [a,A]; ring
    have heq := selected_chart_exact_regular_remainder d A i p.2 τ x hβ hc.1 hc.2 hcrit hs
      (by simpa [hpole] using ht) hangle' (by simpa [hpole] using hne)
    have hreg := selected_native_regular_remainder_eq (d := d) (a := a) hc.1 hc.2 x
      (by linarith) ht hangle hne
    have hp : (((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d,p.2) = p := by
      change (a,p.2) = p
      dsimp [p]
    dsimp only at heq
    rw [hp] at heq
    dsimp [f,g]
    rw [heq, hreg]
  refine ⟨hf.1.congr he,?_⟩
  have hn : scaledHolderNorm D k α r f = scaledHolderNorm D k α r g := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr D k α r he]
  rw [← hn]
  exact hf.2

end SteklovLean.Realization.Finite.BridgeScale


