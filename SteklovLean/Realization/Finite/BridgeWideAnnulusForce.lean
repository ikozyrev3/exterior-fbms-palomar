module

public import SteklovLean.Realization.Finite.BridgeForceBallBounds
public import SteklovLean.Realization.Finite.BridgeRegularGradient
public import SteklovLean.Realization.Finite.BridgeRegularOtherSmooth
public import SteklovLean.Realization.Finite.BridgeWideAnnulusHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual force-jet form of the full chart estimate on a fixed-ratio annulus. -/
theorem forceBall_full_chart_force_wide_annulus_holder (γ b k : ℕ) [NeZero γ] [NeZero b] (Λ : ℝ) (hΛ : 1 < Λ)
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
          (∀ i, |finiteDoublingFullRadialForce d A i| ≤ d^2) ∧
          (∀ i, |finiteDoublingFullAngularForce d A i| ≤ d^2) ∧
          (∀ j, |finiteDoublingBoundaryForce d A j| ≤ d^2) ∧
          ∀ i : ZMod γ, ∀ R : ℝ, 0 < R → R ≤ T →
            let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
            let p := (a,doublingAngle z.1 i)
            let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
            let u := fun x : Plane =>
              let v := polePlaneCoordinates x
              f (p+v)-f p-τ*A.fullWeight i*((finiteDoublingFullRadialForce d A i+
                Real.tanh (A.fullPole i).1.1/2)*v.1+finiteDoublingFullAngularForce d A i*v.2)
            let S : Set Plane := closedAnnulus R (Λ*R)
            MemScaledHolder S k α R u ∧ scaledHolderNorm S k α R u ≤
              C*(τ*A.fullWeight i)*(1+|Real.log R|)*R^2 := by
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_chart_wide_annulus_scaled_holder γ b k Λ hΛ hα hα1
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  obtain ⟨_,_,hselected⟩ := selected_full_chart_weighted_uniform_taylor (I := ZMod γ) (J := ZMod b) 2 (by norm_num)
  refine ⟨r₀,T,C,hr₀,hchosen,hT,hC,?_⟩
  filter_upwards [hbranch,hgeometry 2 (by norm_num),hselected,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hgeo hsel hd hdhalf F hF
  change 0 < d at hd
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  have href := criticalFiniteDoublingData_reflected d z.1 z.2.2.2 z.2.2.1.2.2.1
  have heq : independentFiniteDoublingForces d A = F := congrArg (fun v => v.2.2) hres
  have hforces := reflected_full_forces_le_independent_norm A href F heq (d^2) hF
  refine ⟨z,hz,hres,hscale,hw,hpos,hforces.1,hforces.2.1,hforces.2.2,?_⟩
  intro i R hR hRT a p f u S
  let τ := waist γ b r₀ d F
  let σ := min T 1
  let U := Metric.ball p σ
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσT : σ ≤ T := min_le_left _ _
  have hσ1 : σ ≤ 1 := min_le_right _ _
  have hp : p ∈ U := Metric.mem_ball_self hσ
  have hfar (y : ℝ × ℝ) (hy : y ∈ U) :
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+y.1 := by
    have hn : ‖y-p‖ < σ := by simpa [U,Metric.mem_ball,dist_eq_norm] using hy
    have hfst : |y.1-a| ≤ σ := (by simpa [p,Real.norm_eq_abs] using norm_fst_le (y-p) : |y.1-a| ≤ ‖y-p‖).trans hn.le
    have ha : |a| ≤ 1 := hpos i
    have hy1 : |y.1| ≤ 2 := by
      have hh := abs_add_le (y.1-a) a
      have he : y.1-a+a = y.1 := by ring
      rw [he] at hh
      linarith
    exact (hgeo y.1 hy1).1
  have hsource (j : ZMod γ) : Real.artanh (realizationCriticalParameter d)+1 < ((A.fullPole j).1.1 : ℝ) := by
    have hh := (hgeo (((A.fullPole j).1.1 : ℝ)-realizationCriticalHeight d) (by
      have hj := hpos j
      linarith)).1
    linarith
  have hsep (y : ℝ × ℝ) (hy : y ∈ U) (j : ZMod γ) (hji : j ≠ i) :
      0 < articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+y.1)
          ((A.fullPole j).1.1 : ℝ) y.2 ((A.fullPole j).1.2)) := by
    have hn : ‖y-p‖ < σ := by simpa [U,Metric.mem_ball,dist_eq_norm] using hy
    have hsnd : |y.2-p.2| ≤ T := ((by simpa [Real.norm_eq_abs] using norm_snd_le (y-p) : |y.2-p.2| ≤ ‖y-p‖).trans hn.le).trans hσT
    have hh := hgap i j (Ne.symm hji) (y.2-p.2) (realizationCriticalHeight d+y.1) hsnd
    have he : p.2+(y.2-p.2) = y.2 := by ring
    change 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates _ _ (p.2+(y.2-p.2)) _) at hh
    rw [he] at hh
    exact hh
  have hother := full_chart_minus_self_smooth d A i p hd hdhalf Metric.isOpen_ball hp hfar hsource hsep
  have hβ : (A.fullPole i).1.2 = (p.2 : AddCircle (2*Real.pi)) := by simp [A,p,criticalFiniteDoublingData]
  have ha : |a| ≤ 2 := by have hh := hpos i; linarith
  have hs := hsel A i p.2 1 a 0 0 hβ (by norm_num) (by have hh := hw i; linarith) ha ha
    (by simp [a,A]) (by simp) (by norm_num)
  have hselectedDiff : DifferentiableAt ℝ (finiteDoublingSelectedFullPoleRegularPartChartLift d A i) p := by
    simpa [p,a,A] using hs.1
  have hfullDiff : DifferentiableAt ℝ (finiteDoublingFullRegularPartChartLift d A i) p := by
    have hh := (hother.differentiableAt (by simp)).add hselectedDiff
    have he : (fun y => finiteDoublingFullRegularPartChartLift d A i y -
        finiteDoublingSelectedFullPoleRegularPartChartLift d A i y +
        finiteDoublingSelectedFullPoleRegularPartChartLift d A i y) =
        finiteDoublingFullRegularPartChartLift d A i := by funext y; ring
    change DifferentiableAt ℝ (fun y => finiteDoublingFullRegularPartChartLift d A i y -
      finiteDoublingSelectedFullPoleRegularPartChartLift d A i y +
      finiteDoublingSelectedFullPoleRegularPartChartLift d A i y) p at hh
    rw [he] at hh
    exact hh
  have hheight : ((A.fullPole i).1.1 : ℝ) = realizationCriticalHeight d+p.1 := by dsimp [p,a,A]; ring
  have hweight : A.fullWeight i ≠ 0 := by have hh := hw i; linarith
  have hder (v : ℝ × ℝ) : fderiv ℝ f p v = τ*A.fullWeight i*
      ((finiteDoublingFullRadialForce d A i+Real.tanh (A.fullPole i).1.1/2)*v.1+
        finiteDoublingFullAngularForce d A i*v.2) := by
    dsimp [f]
    rw [fderiv_const_mul hfullDiff τ,smul_apply]
    exact full_chart_derivative_force A i p hβ hheight hfullDiff hweight v
  have hh := hfull i R hR hRT
  have he : u = (fun x : Plane => f (p+polePlaneCoordinates x)-f p-
      fderiv ℝ f p (polePlaneCoordinates x)) := by
    funext x
    dsimp [u]
    rw [hder]
  rw [he]
  exact hh

end SteklovLean.Realization.Finite.BridgeScale


