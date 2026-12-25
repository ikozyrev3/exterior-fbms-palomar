module

public import SteklovLean.Realization.Finite.BridgeSelectedChartExact

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
set_option backward.isDefEq.respectTransparency false

/-- On a separated native chart the exact first-order remainder of the
full regular field is the sum of the remainders of its four literal terms. -/
theorem full_chart_exact_component_remainder
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (i : I) (τ : ℝ) (p w : ℝ × ℝ) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hp : p ∈ U) (hq : p+w ∈ U)
    (hfar : ∀ y ∈ U, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+y.1)
    (hgap : ∀ y ∈ U, ∀ j : I, j ≠ i → 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+y.1)
        ((A.fullPole j).1.1 : ℝ) y.2 ((A.fullPole j).1.2))) :
    let bg := fun y : ℝ × ℝ => τ*(A.background/d*upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+y.1))
    let bd := fun y : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight y
    let rest := finiteInteriorCylinderPolePullbackSumLift d
      (fun j : {j : I // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
      (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
    let sel := fun y : ℝ × ℝ => τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i y
    DifferentiableAt ℝ bg p → DifferentiableAt ℝ bd p → DifferentiableAt ℝ rest p → DifferentiableAt ℝ sel p →
    let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
    let rem := fun g : (ℝ × ℝ → ℝ) => fun y => g y-g p-fderiv ℝ g p (y-p)
    f (p+w)-f p-fderiv ℝ f p w = rem bg (p+w)+rem bd (p+w)+τ*rem rest (p+w)+rem sel (p+w) := by
  intro bg bd rest sel hbg hbd hrest hsel f rem
  let weightedRest := fun y => τ*rest y
  have hwr : DifferentiableAt ℝ weightedRest p := hrest.const_mul τ
  have hcomponents (y : ℝ × ℝ) (hy : y ∈ U) : f y = bg y+bd y+weightedRest y+sel y := by
    have hh := finiteDoublingFullRegularPartChartLift_eq_components d A i y (hfar y hy) (hgap y hy)
    dsimp [f,bg,bd,weightedRest,rest,sel] at *
    rw [hh]
    ring
  have hloc : f =ᶠ[𝓝 p] (fun y => bg y+bd y+weightedRest y+sel y) := by
    filter_upwards [hU.mem_nhds hp] with y hy
    exact hcomponents y hy
  have htarget := hcomponents (p+w) hq
  have hcentre := hloc.eq_of_nhds
  have hder : fderiv ℝ f p = fderiv ℝ (fun y => bg y+bd y+weightedRest y+sel y) p := hloc.fderiv_eq
  rw [htarget,hcentre,hder]
  change bg (p+w)+bd (p+w)+weightedRest (p+w)+sel (p+w)-
    (bg p+bd p+weightedRest p+sel p)-
    fderiv ℝ (bg+bd+weightedRest+sel) p w = _
  rw [fderiv_add ((hbg.add hbd).add hwr) hsel,
    fderiv_add (hbg.add hbd) hwr,fderiv_add hbg hbd,
    fderiv_const_mul hrest τ]
  simp only [ContinuousLinearMap.add_apply,smul_apply]
  dsimp [rem,weightedRest]
  simp only [add_sub_cancel_left]
  ring

/-- Transfer a bound for the literal component remainders to the actual
full-field remainder on an open patch contained in the separated chart. -/
theorem full_chart_component_holder_transfer
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (i : I) (τ : ℝ) (p : ℝ × ℝ) {U D : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hp : p ∈ U) (hmap : ∀ x ∈ D, p+x ∈ U)
    (hfar : ∀ y ∈ U, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+y.1)
    (hgap : ∀ y ∈ U, ∀ j : I, j ≠ i → 0 < articlePoleNativeChordSeparation
      (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+y.1)
        ((A.fullPole j).1.1 : ℝ) y.2 ((A.fullPole j).1.2)))
    {k : ℕ} {α r B : ℝ} :
    let bg := fun y : ℝ × ℝ => τ*(A.background/d*upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+y.1))
    let bd := fun y : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight y
    let rest := finiteInteriorCylinderPolePullbackSumLift d
      (fun j : {j : I // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
      (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
    let sel := fun y : ℝ × ℝ => τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i y
    DifferentiableAt ℝ bg p → DifferentiableAt ℝ bd p → DifferentiableAt ℝ rest p → DifferentiableAt ℝ sel p →
    let rem := fun g : (ℝ × ℝ → ℝ) => fun y => g y-g p-fderiv ℝ g p (y-p)
    let g := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+rem sel (p+x)
    MemScaledHolder D k α r g → scaledHolderNorm D k α r g ≤ B →
    let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
    let R := fun x => f (p+x)-f p-fderiv ℝ f p x
    MemScaledHolder D k α r R ∧ scaledHolderNorm D k α r R ≤ B := by
  intro bg bd rest sel hbg hbd hrest hsel rem g hg hB f R
  have he : EqOn g R D := by
    intro x hx
    have hh := full_chart_exact_component_remainder d A i τ p x hU hp (hmap x hx) hfar hgap
      hbg hbd hrest hsel
    exact hh.symm
  refine ⟨hg.congr he,?_⟩
  have hn : scaledHolderNorm D k α r g = scaledHolderNorm D k α r R := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr D k α r he]
  rw [← hn]
  exact hB

/-- The balanced-branch estimate transfers to the actual full chart on any explicitly separated patch. -/
theorem forceBall_full_chart_local_holder_of_separation (γ b k : ℕ) [NeZero γ] [NeZero b]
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
              DifferentiableAt ℝ bg p → DifferentiableAt ℝ bd p →
              DifferentiableAt ℝ rest p → DifferentiableAt ℝ sel p →
            let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
            let R := fun x => f (p+x)-f p-fderiv ℝ f p x
            let D := Metric.ball w δ
            MemScaledHolder D k α r R ∧ scaledHolderNorm D k α r R ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,T,C,hr₀,hchosen,hT,hC,hbranch⟩ := forceBall_full_local_selected_chart_holder γ b k hα hα1
  refine ⟨r₀,T,C,hr₀,hchosen,hT,hC,?_⟩
  filter_upwards [hbranch] with d hb F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ)),?_⟩
  intro i w a p r hr hrT δ bg bd rest sel U hU hp hmap hfar hgap hbg hbd hrest hsel f R D
  let rem := fun g : (ℝ × ℝ → ℝ) => fun y => g y-g p-fderiv ℝ g p (y-p)
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  have hh := hfull i w hr hrT
  let g := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+rem sel (p+x)
  have hg : MemScaledHolder D k α r g := by
    have he : g = (fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+
        (sel (p+x)-sel p-fderiv ℝ sel p x)) := by
      funext x
      dsimp [g,rem]
      simp
    rw [he]
    exact hh.1
  have hB : scaledHolderNorm D k α r g ≤ C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
    have he : g = (fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+
        (sel (p+x)-sel p-fderiv ℝ sel p x)) := by
      funext x
      dsimp [g,rem]
      simp
    rw [he]
    exact hh.2
  exact full_chart_component_holder_transfer d A i τ p hU hp hmap hfar hgap hbg hbd hrest hsel hg hB

end SteklovLean.Realization.Finite.BridgeScale


