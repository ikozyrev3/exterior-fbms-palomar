module

public import SteklovLean.Realization.Finite.BridgeFullChartExact
public import SteklovLean.Realization.Finite.BridgeSelectedChartUniform

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
set_option backward.isDefEq.respectTransparency false

theorem forceBall_full_chart_local_holder_of_geometric_separation (γ b k : ℕ) [NeZero γ] [NeZero b]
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
            let sel := fun y : ℝ × ℝ => τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i y
            ∀ U : Set (ℝ × ℝ), IsOpen U → p ∈ U →
              (∀ x ∈ Metric.ball w δ, p+x ∈ U) →
              (∀ y ∈ U, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+y.1) →
              (∀ y ∈ U, ∀ j : ZMod γ, j ≠ i → 0 < articlePoleNativeChordSeparation
                (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+y.1)
                  ((A.fullPole j).1.1 : ℝ) y.2 ((A.fullPole j).1.2))) →
            let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
            let R := fun x => f (p+x)-f p-fderiv ℝ f p x
            let D := Metric.ball w δ
            MemScaledHolder D k α r R ∧ scaledHolderNorm D k α r R ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_chart_local_holder_of_separation γ b k hα hα1
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  obtain ⟨_,_,hselected⟩ := selected_full_chart_weighted_uniform_taylor (I := ZMod γ) (J := ZMod b) 2 (by norm_num)
  refine ⟨r₀,T,C,hr₀,hchosen,hT,hC,?_⟩
  filter_upwards [hbranch,hgeometry 2 (by norm_num),hselected,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hgeo hsel hd hdhalf F hF
  change 0 < d at hd
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ)),?_⟩
  intro i w a p r hr hrT δ U hU hp hmap hfar hgap f R D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let bg := fun y : ℝ × ℝ => τ*(A.background/d*upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+y.1))
  let bd := fun y : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight y
  let rest := finiteInteriorCylinderPolePullbackSumLift d
    (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
    (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
  let sel := fun y : ℝ × ℝ => τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i y
  have hbg : DifferentiableAt ℝ bg p := by
    have hh : ContDiffAt ℝ ∞ bg p := by dsimp [bg,upsilon]; fun_prop
    exact hh.differentiableAt (by simp)
  have hbd : DifferentiableAt ℝ bd p := by
    have hh := finiteBoundaryPoleSumLift_contDiffAt_far d A.boundaryAngle A.boundaryWeight p hd hdhalf (hfar p hp)
    exact (hh.differentiableAt (by simp)).const_mul τ
  have hsource : ∀ j : {j : ZMod γ // j ≠ i},
      Real.artanh (realizationCriticalParameter d)+1 <
        realizationCriticalHeight d+(((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d) := by
    intro j
    exact (hgeo _ (by have hh := hpos j.1; linarith)).1
  have hsep : ∀ j : {j : ZMod γ // j ≠ i}, 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+p.1)
        (realizationCriticalHeight d+(((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d))
        p.2 ((A.fullPole j.1).1.2)) := by
    intro j
    simpa using hgap p hp j.1 j.2
  have hrest : DifferentiableAt ℝ rest p := by
    have hh := finiteInteriorPoleSumLift_contDiffAt_separated d
      (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
      (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1) p hd hdhalf (hfar p hp) hsource hsep
    exact hh.differentiableAt (by simp)
  have hβ : (A.fullPole i).1.2 = (p.2 : AddCircle (2*Real.pi)) := by simp [A,p,criticalFiniteDoublingData]
  have ha : |a| ≤ 2 := by have hh := hpos i; linarith
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  have hweight : 0 ≤ A.fullWeight i := by have hh := hw i; linarith
  have hs := hsel A i p.2 τ a 0 0 hβ hτ hweight ha ha (by simp [a,A]) (by simp) (by norm_num)
  have hsel' : DifferentiableAt ℝ sel p := by simpa [p,sel,A,τ,a] using hs.1
  exact hfull i w hr hrT U hU hp hmap hfar hgap hbg hbd hrest hsel'

end SteklovLean.Realization.Finite.BridgeScale


