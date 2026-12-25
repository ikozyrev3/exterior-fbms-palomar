module

public import SteklovLean.Realization.Finite.BridgeAmbientAnnulusForce
public import SteklovLean.Realization.Finite.BridgeWideProjectionHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The full ambient force is controlled on any fixed-ratio native annulus. -/
theorem forceBall_full_chart_ambient_force_wide_holder (γ b k : ℕ) [NeZero γ] [NeZero b] (Λ : ℝ) (hΛ : 1 < Λ)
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
            let θ := Real.Angle.toReal (A.fullPole i).1.2
            let G := physicalForceGradient (realizationCriticalParameter d) (A.fullPole i).1.1 θ
              (τ*A.fullWeight i) (finiteDoublingFullRadialForce d A i) (finiteDoublingFullAngularForce d A i)
            let u := fun x : Plane =>
              let v := polePlaneCoordinates x
              let Z := annulusPosition (realizationCriticalParameter d) ((A.fullPole i).1.1+v.1) (θ+v.2)-
                annulusPosition (realizationCriticalParameter d) (A.fullPole i).1.1 θ
              f (p+v)-f p-inner ℝ G (physicalRadiusProjection (realizationCriticalParameter d) (A.fullPole i).1.1 θ Z)-
                (τ*A.fullWeight i)*(Real.tanh (A.fullPole i).1.1/2*v.1)
            let S : Set Plane := closedAnnulus R (Λ*R)
            MemScaledHolder S k α R u ∧ scaledHolderNorm S k α R u ≤
              C*(τ*A.fullWeight i)*(1+|Real.log R|)*R^2 := by
  obtain ⟨r₀,T₀,C,hr₀,hchosen,hT₀,hC,hbranch⟩ := forceBall_full_chart_projected_force_wide_holder γ b k Λ hΛ hα hα1
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨r₀,min T₀ (1/(2*Λ)),C,hr₀,hchosen,by positivity,hC,?_⟩
  filter_upwards [hbranch,hgeometry 2 (by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d hb hgeo hd hd1 F hF
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  obtain ⟨z,hz,hres,hscale,hw,hpos,hrforce,haforce,hbforce,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,hrforce,haforce,hbforce,?_⟩
  intro i R hR hRT a p f θ G u S
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let q := τ*A.fullWeight i
  let pp := (A.fullPole i).1
  let old := fun x : Plane =>
    let v := polePlaneCoordinates x
    f (p+v)-f p-q*(finiteDoublingFullRadialForce d A i*(physicalRadiusNormalizedCoordinates pp.1 v).1+
      finiteDoublingFullAngularForce d A i*(physicalRadiusNormalizedCoordinates pp.1 v).2+
      Real.tanh pp.1/2*v.1)
  have hh := hfull i R hR (hRT.trans (min_le_left _ _))
  have hsource := (hgeo a (by have ha := hpos i; linarith)).1
  have hpp : (pp.1 : ℝ) = realizationCriticalHeight d+a := by dsimp [pp,a,A]; ring
  have he : EqOn old u S := by
    intro x hx
    let v := polePlaneCoordinates x
    have hxR : ‖x‖ ≤ Λ*R := hx.2
    have hvnorm : ‖v‖ ≤ ‖x‖ := by
      have hh := (nativeFixedSource_radius_bounds 0 v).1
      have heq : ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates 0 v)‖ = ‖x‖ := by
        rw [← polePlaneCoordinates_norm (articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates 0 v)),
          nativeFixedSourceCoordinates_relative,polePlaneCoordinates_norm]
      simpa only [heq] using hh
    have hv1 : |v.1| ≤ 1 := (by simpa [Real.norm_eq_abs] using norm_fst_le v : |v.1| ≤ ‖v‖).trans (by
      have hr := hRT.trans (min_le_right T₀ (1/(2*Λ)))
      have hr' := (le_div_iff₀ (by positivity : 0 < 2*Λ)).mp hr
      nlinarith)
    have hv2 : |v.2| ≤ 1 := (by simpa [Real.norm_eq_abs] using norm_snd_le v : |v.2| ≤ ‖v‖).trans (by
      have hr := hRT.trans (min_le_right T₀ (1/(2*Λ)))
      have hr' := (le_div_iff₀ (by positivity : 0 < 2*Λ)).mp hr
      nlinarith)
    have ht : Real.artanh (realizationCriticalParameter d) ≤ (pp.1 : ℝ)+v.1 := by
      rw [hpp]
      linarith [(abs_le.mp hv1).1]
    have hangle : -Real.pi < v.2 ∧ v.2 ≤ Real.pi := by
      have hh := abs_le.mp hv2
      constructor <;> linarith [Real.pi_gt_three]
    have hpair := physical_force_pairing_native_displacement hc.1 hc.2 pp q
      (finiteDoublingFullRadialForce d A i) (finiteDoublingFullAngularForce d A i) v ht hangle
    dsimp only at hpair
    dsimp [old,u,G,θ,pp,q,v]
    rw [hpair]
    ring
  refine ⟨hh.1.congr he,?_⟩
  have hn : scaledHolderNorm S k α R old = scaledHolderNorm S k α R u := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr S k α R he]
  rw [← hn]
  exact hh.2


end SteklovLean.Realization.Finite.BridgeScale


