module

public import SteklovLean.Realization.Finite.BridgeNativeUniformForce
public import SteklovLean.Realization.Finite.BridgeScaledLogWideAnnulus
public import SteklovLean.Realization.Finite.BridgeUniformRegularization
public import SteklovLean.Realization.Finite.BridgeWideAmbientHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
set_option maxHeartbeats 3000000

/-- The actual balanced full-pole gap obeys one uniform quadratic-logarithmic
scaled C^{k,α} estimate on all annuli with a fixed radius ratio. -/
theorem forceBall_full_gap_uniform_wide_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    (Λ : ℝ) (hΛ : 1 < Λ)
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
            ∀ i : ZMod γ, ∀ R : ℝ, 0 < R → R ≤ T →
              let p := (A.fullPole i).1
              let a := τ*A.fullWeight i
              let cp := (((p.1 : ℝ)-realizationCriticalHeight d),doublingAngle z.1 i)
              let θ := Real.Angle.toReal p.2
              let G := physicalForceGradient (realizationCriticalParameter d) p.1 θ a
                (finiteDoublingFullRadialForce d A i) (finiteDoublingFullAngularForce d A i)
              let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
              let S : Set Plane := closedAnnulus R (Λ*R)
              let v := fun x : Plane =>
                let h := polePlaneCoordinates x
                let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
                  annulusPosition (realizationCriticalParameter d) p.1 θ
                f (cp+h)-f cp-inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z)-
                  a*(Real.log (1+physicalRadiusLogIncrement p.1 h)/2)
              MemScaledHolder S k α R v ∧
              scaledHolderNorm S k α R v ≤ C*a*(1+|Real.log R|)*R^2 ∧
              ∀ x ∈ S, ∀ q : HalfCylinder (Real.artanh (realizationCriticalParameter d)),
                q ≠ p → cylinderPoleCoordinates p q = polePlaneCoordinates x →
                let h := cylinderPoleCoordinates p q
                let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
                  annulusPosition (realizationCriticalParameter d) p.1 θ
                v x = finiteDoublingField τ d A q-articleCatenoidLogTail a (projectedRadius p q)-
                  inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z) := by
  obtain ⟨r₀,T₀,C,hr₀,hchosen,hT₀,hC,hbranch⟩ := forceBall_full_chart_ambient_force_wide_holder γ b k Λ hΛ hα hα1
  obtain ⟨δ₀,D,hδ₀,hD,hgeom⟩ := physical_radius_log_wide_annulus_holder_quadratic k Λ hΛ hα hα1
  obtain ⟨δ₁,hδ₁,hreg⟩ := Metric.mem_nhds_iff.mp finiteDoublingField_uniform_gap_regularization
  have hΛpos : 0 < Λ := by linarith
  let T := min T₀ (min δ₀ (δ₁/(2*Λ)))
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨r₀,T,C+D,hr₀,hchosen,hT,by positivity,?_⟩
  filter_upwards [hbranch,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hd hdhalf F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨z,hz,hres,hscale,hw,hpos,_,_,_,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,?_⟩
  intro i R hR hRT p a cp θ G f S v
  have hRT₀ : R ≤ T₀ := hRT.trans (min_le_left _ _)
  have hRδ₀ : R ≤ δ₀ := hRT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRδ₁ : Λ*R < δ₁ := by
    have hh := hRT.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*Λ)).mp hh
    nlinarith [mul_pos hΛpos hR]
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let old := fun x : Plane =>
    let h := polePlaneCoordinates x
    let Z := annulusPosition (realizationCriticalParameter d) (p.1+h.1) (θ+h.2)-
      annulusPosition (realizationCriticalParameter d) p.1 θ
    f (cp+h)-f cp-inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) p.1 θ Z)-
      a*(Real.tanh p.1/2*h.1)
  let w := fun x : Plane => Real.log (1+physicalRadiusLogIncrement p.1 (polePlaneCoordinates x))/2-
    Real.tanh p.1/2*(polePlaneCoordinates x).1
  have hq : 0 ≤ a := by dsimp [a,τ]; have hh := hw i; exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hu : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn hR (by nlinarith [mul_pos (sub_pos.mpr hΛ) hR])
  have hold := hfull i R hR hRT₀
  have hwgeom := hgeom p.1 R hR hRδ₀
  have hcor := hwgeom.1.const_smul hu a
  have hcorbound : scaledHolderNorm S k α R (a • w) ≤ a*(D*R^2) := by
    rw [scaledHolderNorm_smul S hu hwgeom.1,Real.norm_eq_abs,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left hwgeom.2 hq
  have he : v = fun x => old x-(a • w) x := by funext x; dsimp [v,old,w]; ring
  have hnorm : MemScaledHolder S k α R v := by rw [he]; exact hold.1.sub hu hcor
  refine ⟨hnorm,?_,?_⟩
  · rw [he]
    calc
      _ ≤ scaledHolderNorm S k α R old+scaledHolderNorm S k α R (a • w) := scaledHolderNorm_sub_le hu hold.1 hcor
      _ ≤ C*a*(1+|Real.log R|)*R^2+a*(D*R^2) := add_le_add hold.2 hcorbound
      _ ≤ (C+D)*a*(1+|Real.log R|)*R^2 := by
        have hlog : 0 ≤ |Real.log R| := abs_nonneg _
        nlinarith [mul_nonneg (mul_nonneg hq hD.le) (mul_nonneg hlog (sq_nonneg R))]
  · intro x hx q hneq hcoords h Z
    have hxnorm : ‖polePlaneCoordinates x‖ ≤ ‖x‖ := by
      have hh := (physicalRadiusFlatDisplacement_norm_bounds (polePlaneCoordinates x)).1
      have he : physicalRadiusFlatDisplacement (polePlaneCoordinates x) = ‖x‖ := polePlaneCoordinates_norm x
      rw [he] at hh
      exact hh
    have hxball : polePlaneCoordinates x ∈ Metric.ball ((0,0):ℝ × ℝ) δ₁ := by
      have hh : ‖polePlaneCoordinates x‖ < δ₁ := lt_of_le_of_lt (hxnorm.trans hx.2) hRδ₁
      simpa [Metric.mem_ball,show ((0,0):ℝ × ℝ)=0 from rfl,dist_zero_right] using hh
    have hτ : 0 < τ := Real.exp_pos _
    have hwi : 0 < A.fullWeight i := by have hh := hw i; linarith
    have hτid : τ = finiteDoublingWaistScale (doublingVarsigma z.1) d := by
      unfold τ waist
      exact congrArg (fun w => finiteDoublingWaistScale (doublingVarsigma w) d) hz.symm
    have hlog : d*Real.log τ = doublingVarsigma z.1 := by
      rw [hτid]
      exact finiteDoublingWaistScale_scaled_log _ hd.ne'
    have href := criticalFiniteDoublingData_reflected d z.1 z.2.2.2 z.2.2.1.2.2.1
    have hH : (fun j : EvenReflectionIndex γ => finiteDoublingFullHeightResidual (doublingVarsigma z.1) d A j.1) = 0 :=
      congrArg (fun v => v.1) hres
    have hheight := (evenReflection_zero_iff _ (finiteDoublingFullHeightResidual_reflection
      (doublingVarsigma z.1) d A href)).mp (fun j => congrFun hH j) i
    rw [← hlog] at hheight
    have hgap := hreg hxball (realizationCriticalParameter d) hc.1 hc.2 τ d hτ hd.ne' A i hwi hheight q hcoords hneq
    have hα : (A.fullPole i).1.2 = ((doublingAngle z.1 i) : AddCircle (2*Real.pi)) := by
      simp [A,criticalFiniteDoublingData]
    have hfq := full_chart_eq_native_coordinates d A i (doublingAngle z.1 i) hα q
    have hfp := full_chart_eq_native_coordinates d A i (doublingAngle z.1 i) hα p
    have hfp' : f cp = τ*finiteDoublingFullRegularPart d A i p := by
      change τ*finiteDoublingFullRegularPartChartLift d A i
        (((p.1 : ℝ)-realizationCriticalHeight d),doublingAngle z.1 i) = _
      have hh := hfp
      change finiteDoublingFullRegularPartChartLift d A i
        (((p.1 : ℝ)-realizationCriticalHeight d)+(cylinderPoleCoordinates p p).1,
          doublingAngle z.1 i+(cylinderPoleCoordinates p p).2) = _ at hh
      rw [cylinderPoleCoordinates_self] at hh
      simp only [Prod.fst,Prod.snd,add_zero] at hh
      rw [hh]
    have hfq' : f (cp+polePlaneCoordinates x) = τ*finiteDoublingFullRegularPart d A i q := by
      change τ*finiteDoublingFullRegularPartChartLift d A i
        (((p.1 : ℝ)-realizationCriticalHeight d)+(polePlaneCoordinates x).1,
          doublingAngle z.1 i+(polePlaneCoordinates x).2) = _
      have hh := hfq
      change finiteDoublingFullRegularPartChartLift d A i
        (((p.1 : ℝ)-realizationCriticalHeight d)+(cylinderPoleCoordinates p q).1,
          doublingAngle z.1 i+(cylinderPoleCoordinates p q).2) = _ at hh
      rw [hcoords] at hh
      rw [hh]
    change finiteDoublingField τ d A q-articleCatenoidLogTail a (projectedRadius p q) =
      τ*(finiteDoublingFullRegularPart d A i q-finiteDoublingFullRegularPart d A i p)-
        a*(Real.log (1+physicalRadiusLogIncrement p.1 (polePlaneCoordinates x))/2) at hgap
    dsimp [v,Z,h]
    rw [hfq',hfp',← hcoords]
    rw [← hcoords] at hgap
    linarith


end SteklovLean.Realization.Finite.BridgeScale


