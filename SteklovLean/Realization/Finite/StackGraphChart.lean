module

public import SteklovLean.Realization.Finite.StackBridgeCore

@[expose] public section

/-!
# Height graphs in the chart of a half bridge

Where the surface is a graph of a height over the plane of the sphere chart, its mean curvature is, up to one
sign, the quantity `graphCurv` for which the ring estimates of the tails and of the matching annuli are stated.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The complex coordinate of a point of the plane. -/
def planeC : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

theorem planeC_apply (y : Plane) : planeC y = ⟨y.1,y.2⟩ := rfl

/-- The graph of the height `f` in the sphere chart. -/
def graphMap (f : ℂ → ℝ) (y : Plane) : ExteriorAmbient := sphereChart (horizontalEndGraphPoint f (planeC y))

/-- The reference normal of the graph. -/
def graphNormal (f : ℂ → ℝ) (y : Plane) : ExteriorAmbient :=
  fderiv ℝ sphereChart (horizontalEndGraphPoint f (planeC y)) (heightGraphUnitNormal (fderiv ℝ f (planeC y)))

theorem graphMap_regular {f : ℂ → ℝ} {y : Plane} (hf : ContDiffAt ℝ 2 f (planeC y))
    (hd : 0 < sphereChartDenom (horizontalEndGraphPoint f (planeC y))) :
    ContDiffAt ℝ 2 (graphMap f) y ∧
      0 < detJet (jet (graphNormal f y) (graphMap f) y.1 y.2 1) ∧
      0 < inner ℝ (oriented (jet (graphNormal f y) (graphMap f) y.1 y.2 1)) (graphNormal f y) ∧
      jetTrace (jet (graphNormal f y) (graphMap f) y.1 y.2 1) = BridgeTail.graphCurv true f (planeC y) := by
  set z := planeC y with hz
  set Y := horizontalEndGraphPoint f z with hY
  set D := fderiv ℝ f z with hD
  set d := sphereChartDenom Y with hdd
  have hfd := hf.differentiableAt (by simp)
  have dY := horizontalEndGraphPoint_hasFDerivAt hfd
  have sG : ContDiffAt ℝ 2 (horizontalEndGraphPoint f) z := by
    refine contDiffAt_euclidean.mpr fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.contDiffAt
    · exact Complex.imCLM.contDiff.contDiffAt
    · exact hf
  have sC : ContDiffAt ℝ 2 sphereChart Y := (sphereChart_contDiffAt_of_denom_ne Y hd.ne').of_le (by simp)
  have sP : ContDiffAt ℝ 2 (graphMap f) y :=
    (sC.comp z sG).comp y (f := fun y => planeC y) planeC.contDiff.contDiffAt
  have dP : HasFDerivAt (graphMap f) (((fderiv ℝ sphereChart Y).comp (heightGraphDifferential D)).comp
      (planeC : Plane →L[ℝ] ℂ)) y :=
    HasFDerivAt.comp y (g := fun z => sphereChart (horizontalEndGraphPoint f z)) (f := fun y => planeC y)
      (HasFDerivAt.comp z (g := sphereChart) (f := horizontalEndGraphPoint f)
        (sC.differentiableAt (by simp)).hasFDerivAt dY) planeC.hasFDerivAt
  let N := graphNormal f y
  have fr (v : Plane) : fderiv ℝ (graphMap f) y v = fderiv ℝ sphereChart Y (heightGraphDifferential D (planeC v)) := by
    rw [dP.fderiv]; rfl
  have g (u v : Plane) : inner ℝ (fderiv ℝ (graphMap f) y u) (fderiv ℝ (graphMap f) y v) =
      (inner ℝ (planeC u) (planeC v)+D (planeC u)*D (planeC v))/d^2 := by
    rw [fr,fr,sphereChart_fderiv_inner Y _ _ hd.ne',heightGraphDifferential_inner]
  have NN : inner ℝ N N = 1/d^2 := by
    refine (sphereChart_fderiv_inner Y _ _ hd.ne').trans ?_
    rw [real_inner_self_eq_norm_sq,heightGraphUnitNormal_unit,one_pow]
  have Nv (v : Plane) : inner ℝ N (fderiv ℝ (graphMap f) y v) = 0 := by
    rw [fr]
    refine (sphereChart_fderiv_inner Y _ _ hd.ne').trans ?_
    have k := heightGraphUnitNormal_orthogonal_actual_derivative hfd (planeC v)
    rw [dY.fderiv] at k
    exact (congrArg (· / d^2) k).trans (zero_div _)
  have je := jet_eq (t := y.1) (θ := y.2) sP N 1
  have e₁ : planeC (1,0) = 1 := by rw [planeC_apply]; rfl
  have e₂ : planeC (0,1) = Complex.I := by rw [planeC_apply]; rfl
  have det : 0 < detJet (jet N (graphMap f) y.1 y.2 1) := by
    rw [je]
    change 0 < inner ℝ (fderiv ℝ (graphMap f) y (1,0)) (fderiv ℝ (graphMap f) y (1,0))*
      inner ℝ (fderiv ℝ (graphMap f) y (0,1)) (fderiv ℝ (graphMap f) y (0,1))-
        inner ℝ (fderiv ℝ (graphMap f) y (1,0)) (fderiv ℝ (graphMap f) y (0,1))^2
    rw [g,g,g,e₁,e₂]
    have i₁ : inner ℝ (1:ℂ) (1:ℂ) = (1:ℝ) := by simp
    have i₂ : inner ℝ Complex.I Complex.I = (1:ℝ) := by simp
    have i₃ : inner ℝ (1:ℂ) Complex.I = (0:ℝ) := by simp [Complex.inner]
    rw [i₁,i₂,i₃]
    have e : (1+D 1*D 1)/d^2*((1+D Complex.I*D Complex.I)/d^2)-((0+D 1*D Complex.I)/d^2)^2 =
        (1+D 1^2+D Complex.I^2)/d^4 := by
      field_simp
      ring
    rw [e]
    positivity
  have or : oriented (jet N (graphMap f) y.1 y.2 1) = d • N := by
    refine oriented_unique ?_ ?_ ?_ ?_ det
    · have k : ‖d • N‖^2 = 1 := by
        rw [norm_smul,mul_pow,← real_inner_self_eq_norm_sq N,NN,Real.norm_eq_abs,sq_abs]
        exact mul_one_div_cancel (pow_ne_zero 2 hd.ne')
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp k
    · rw [je]
      change inner ℝ (d • N) (fderiv ℝ (graphMap f) y (1,0)) = 0
      rw [real_inner_smul_left,Nv,mul_zero]
    · rw [je]
      change inner ℝ (d • N) (fderiv ℝ (graphMap f) y (0,1)) = 0
      rw [real_inner_smul_left,Nv,mul_zero]
    · change 0 < inner ℝ N (d • N)
      rw [real_inner_smul_right,NN]
      positivity
  refine ⟨sP,det,?_,?_⟩
  · change 0 < inner ℝ (oriented (jet N (graphMap f) y.1 y.2 1)) N
    rw [or,real_inner_smul_left,NN]
    positivity
  · have hq : planeC.symm z = y := planeC.symm_apply_apply y
    have t := graph_trace_sphere (P := graphMap f) (f := f) (q := fun w => planeC.symm w) (z := z) (n := N) hf
      (by rw [hq]; exact sP) planeC.symm.contDiff.contDiffAt hd
      (Eventually.of_forall fun w => by
        change sphereChart (horizontalEndGraphPoint f w) =
          sphereChart (horizontalEndGraphPoint f (planeC (planeC.symm w)))
        rw [planeC.apply_symm_apply])
      (by rw [hq]; exact det)
      (by
        change 0 < inner ℝ N N
        rw [NN]
        positivity)
    rw [hq] at t
    exact t.symm

/-- **The mean curvature of a graph part of the surface**, up to one sign on a connected set of parameters. -/
theorem graph_curvature {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {f : ℂ → ℝ} {T : Set Plane} (hT : IsPreconnected T)
    (hf : ∀ y ∈ T, ContDiffAt ℝ 2 f (planeC y))
    (hd : ∀ y ∈ T, 0 < sphereChartDenom (horizontalEndGraphPoint f (planeC y)))
    (nh : ∀ y ∈ T, map (fun y => L (graphMap f y)) (𝓝 y) = 𝓝[M] (L (graphMap f y))) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ y ∈ T, H (L (graphMap f y)) = σ*BridgeTail.graphCurv true f (planeC y) := by
  have side₁ : ContinuousOn (fun y => L (graphNormal f y)) T := by
    intro y hy
    have cY : ContinuousAt (fun y => horizontalEndGraphPoint f (planeC y)) y :=
      ((horizontalEndGraphPoint_hasFDerivAt ((hf y hy).differentiableAt (by simp))).continuousAt).comp
        (f := fun y => planeC y) planeC.continuous.continuousAt
    have cD : ContinuousAt (fun y => fderiv ℝ f (planeC y)) y :=
      ((hf y hy).fderiv_right (m := 1) (by norm_num)).continuousAt.comp
        (f := fun y => planeC y) planeC.continuous.continuousAt
    have cN : ContinuousAt heightGraphUnitNormal (fderiv ℝ f (planeC y)) :=
      (((continuous_heightGraphNormal.norm).continuousAt).inv₀
        (norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero _))).smul continuous_heightGraphNormal.continuousAt
    have cC : ContinuousAt (fderiv ℝ sphereChart) (horizontalEndGraphPoint f (planeC y)) :=
      ((sphereChart_contDiffAt_of_denom_ne _ (hd y hy).ne').fderiv_right (m := 1) (by simp)).continuousAt
    have c₁ : ContinuousAt (fun y => fderiv ℝ sphereChart (horizontalEndGraphPoint f (planeC y))) y :=
      cC.comp (f := fun y => horizontalEndGraphPoint f (planeC y)) cY
    have c₂ : ContinuousAt (fun y => heightGraphUnitNormal (fderiv ℝ f (planeC y))) y :=
      cN.comp (f := fun y => fderiv ℝ f (planeC y)) cD
    exact (L.continuous.continuousAt.comp (c₁.clm_apply c₂)).continuousWithinAt
  have side₂ : ∀ y ∈ T, ContDiffAt ℝ 2 (fun y => L (graphMap f y)) y ∧
      Function.Injective (fderiv ℝ (fun y => L (graphMap f y)) y) ∧
      0 < detJet (jet (L (graphNormal f y)) (fun y => L (graphMap f y)) y.1 y.2 1) ∧
      0 < inner ℝ (oriented (jet (L (graphNormal f y)) (fun y => L (graphMap f y)) y.1 y.2 1))
        (L (graphNormal f y)) := by
    intro y hy
    obtain ⟨r₁,r₂,r₃,_⟩ := graphMap_regular (hf y hy) (hd y hy)
    obtain ⟨j₁,j₂,_⟩ := jet_isometry L (graphNormal f y) (graphMap f) y
    have s : ContDiffAt ℝ 2 (fun y => L (graphMap f y)) y :=
      L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y r₁
    have dp := r₂
    rw [← j₁] at dp
    refine ⟨s,injective_of_detJet s dp,dp,?_⟩
    rw [j₂,L.inner_map_map]
    exact r₃
  obtain ⟨σ,hσ,h⟩ := curvature_in_chart hν hH (Φ := fun y => L (graphMap f y))
    (n := fun y => L (graphNormal f y)) (D := univ) (T := T) convex_univ (by simp) hT (subset_univ T) side₁ side₂
    (fun y hy => by rw [nhdsWithin_univ]; exact nh y hy)
  · refine ⟨σ,hσ,fun y hy => ?_⟩
    rw [h y hy,(jet_isometry L (graphNormal f y) (graphMap f) y).2.2,
      (graphMap_regular (hf y hy) (hd y hy)).2.2.2]

end SteklovLean.Realization.Finite.StackOuter
