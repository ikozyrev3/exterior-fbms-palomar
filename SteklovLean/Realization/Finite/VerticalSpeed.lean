module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.ArticleStackingVerticalJet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Normal speed of the vertical lift

The vertical height of the midpoint field over the annulus is the field multiplied by the factor
`stackGraphDenom * stackGraphArea`. With this factor the normal speed of the lifted surface in the
exterior is, up to a constant sign, the field itself, hence a Jacobi field.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem jetTrace_neg (n u v p q r : ExteriorAmbient) :
    jetTrace (-n,u,v,p,q,r) = -jetTrace (n,u,v,p,q,r) := by
  have hp : AnnulusGraph.projected (-n,u,v,p,q,r) = -AnnulusGraph.projected (n,u,v,p,q,r) := by
    simp only [AnnulusGraph.projected,detJet,inner_neg_left]
    module
  have ho : oriented (-n,u,v,p,q,r) = -oriented (n,u,v,p,q,r) := by
    unfold oriented
    rw [hp,norm_neg,smul_neg]
  unfold jetTrace traceForm
  rw [ho]
  simp only [inner_neg_left]
  ring

theorem detJet_isometry (U : ExteriorAmbient →ₗᵢ[ℝ] ExteriorAmbient) (n u v p q r : ExteriorAmbient) :
    detJet (U n,U u,U v,U p,U q,U r) = detJet (n,u,v,p,q,r) := by
  simp only [detJet,U.inner_map_map]

theorem jetTrace_isometry (U : ExteriorAmbient →ₗᵢ[ℝ] ExteriorAmbient) (n u v p q r : ExteriorAmbient) :
    jetTrace (U n,U u,U v,U p,U q,U r) = jetTrace (n,u,v,p,q,r) := by
  have hp : AnnulusGraph.projected (U n,U u,U v,U p,U q,U r) = U (AnnulusGraph.projected (n,u,v,p,q,r)) := by
    simp only [AnnulusGraph.projected,detJet,U.inner_map_map,map_sub,map_smul]
  have ho : oriented (U n,U u,U v,U p,U q,U r) = U (oriented (n,u,v,p,q,r)) := by
    unfold oriented
    rw [hp,U.norm_map,map_smul]
  unfold jetTrace
  rw [ho]
  simp only [U.inner_map_map]

/-- The jet of a surface moved by a linear isometry. -/
theorem jet_isometry (U : ExteriorAmbient →ₗᵢ[ℝ] ExteriorAmbient) {X : Plane → ExteriorAmbient}
    {p : Plane} (hX : ContDiffAt ℝ 2 X p) (n : ExteriorAmbient) :
    jetTrace (jet (U n) (fun y => U (X y)) p.1 p.2 1) = jetTrace (jet n X p.1 p.2 1) ∧
    detJet (jet (U n) (fun y => U (X y)) p.1 p.2 1) = detJet (jet n X p.1 p.2 1) := by
  let L : ExteriorAmbient →L[ℝ] ExteriorAmbient := U.toContinuousLinearMap
  have hU : ContDiffAt ℝ 2 (fun y => U (X y)) p := L.contDiff.contDiffAt.comp p hX
  have e1 : fderiv ℝ (fun y => U (X y)) =ᶠ[𝓝 p] fun y => L.comp (fderiv ℝ X y) := by
    filter_upwards [hX.eventually (by simp)] with y hy
    exact (L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have e2 (v w : Plane) : fderiv ℝ (fderiv ℝ (fun y => U (X y))) p v w =
      U (fderiv ℝ (fderiv ℝ X) p v w) := by
    rw [e1.fderiv_eq]
    have d := ((hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have k := ((hasFDerivAt_const L p).clm_comp d).fderiv
    rw [k]
    simp [L]
  have e0 (v : Plane) : fderiv ℝ (fun y => U (X y)) p v = U (fderiv ℝ X p v) := by
    rw [e1.self_of_nhds]; rfl
  rw [jet_eq (t := p.1) (θ := p.2) hU,jet_eq (t := p.1) (θ := p.2) hX]
  change jetTrace (linearJet _ _ (fderiv ℝ (fun y => U (X y)) p) (fderiv ℝ (fderiv ℝ (fun y => U (X y))) p)) =
      jetTrace (linearJet _ _ (fderiv ℝ X p) (fderiv ℝ (fderiv ℝ X) p)) ∧
    detJet (linearJet _ _ (fderiv ℝ (fun y => U (X y)) p) (fderiv ℝ (fderiv ℝ (fun y => U (X y))) p)) =
      detJet (linearJet _ _ (fderiv ℝ X p) (fderiv ℝ (fderiv ℝ X) p))
  unfold linearJet
  simp only [e0,e2,one_smul]
  exact ⟨jetTrace_isometry U _ _ _ _ _ _,detJet_isometry U _ _ _ _ _ _⟩

theorem e₃_inner (v : ExteriorAmbient) : ⟪EuclideanSpace.single 2 1,v⟫ = v.ofLp 2 := by
  simp [EuclideanSpace.inner_single_left]

/-- **Vertical speed.** If a surface `X` in the sphere is, in the sphere chart, the graph of `B`,
then the unit normal `N` of the surface has vertical speed `±1/(stackGraphDenom * stackGraphArea)`. -/
theorem vertical_speed {B : Plane → ℝ} {x : Plane} {N : ExteriorAmbient}
    (hd : 0 < stackGraphDenom B x) (hN : ⟪N,N⟫ = 1)
    (ho : ∀ v : Plane, ⟪N,fderiv ℝ sphereChart (articleVerticalProductCLM (x,B x))
      (articleVerticalProductCLM (v,fderiv ℝ B x v))⟫ = 0) :
    (stackGraphDenom B x*stackGraphArea B x*⟪fderiv ℝ sphereChart (articleVerticalProductCLM (x,B x))
      (EuclideanSpace.single 2 1),N⟫)^2 = 1 := by
  let Y := articleVerticalProductCLM (x,B x)
  let A := fderiv ℝ sphereChart Y
  have hd' : 0 < sphereChartDenom Y := hd
  set d := sphereChartDenom Y with hdd
  have inn (v w : ExteriorAmbient) : ⟪A v,A w⟫ = ⟪v,w⟫/d^2 := sphereChart_fderiv_inner Y v w hd'.ne'
  have inj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := inn v v
    rw [show A v = 0 from hv,inner_zero_left] at h
    have : ⟪v,v⟫ = 0 := by
      rcases div_eq_zero_iff.mp h.symm with k | k
      · exact k
      · exact absurd k (pow_ne_zero 2 hd'.ne')
    exact inner_self_eq_zero.mp this
  obtain ⟨m,hm⟩ := (LinearMap.injective_iff_surjective.mp inj) N
  replace hm : A m = N := hm
  have mm : ⟪m,m⟫ = d^2 := by
    have h := inn m m
    rw [hm,hN,eq_div_iff (pow_ne_zero 2 hd'.ne'),one_mul] at h
    exact h.symm
  have mo (v : Plane) : ⟪m,articleVerticalProductCLM (v,fderiv ℝ B x v)⟫ = 0 := by
    have h := ho v
    change ⟪N,A _⟫ = 0 at h
    rw [← hm,inn] at h
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hd'.ne')
  have co (v w : ExteriorAmbient) : ⟪v,w⟫ = v.ofLp 0*w.ofLp 0+v.ofLp 1*w.ofLp 1+v.ofLp 2*w.ofLp 2 := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,mul_comm]
  have m0 := mo (1,0)
  have m1 := mo (0,1)
  rw [co] at m0 m1 mm
  simp [articleVerticalProductCLM] at m0 m1
  have e : ⟪A (EuclideanSpace.single 2 1),N⟫ = m.ofLp 2/d^2 := by rw [← hm,inn,e₃_inner]
  have ha : stackGraphArea B x^2 = 1+(fderiv ℝ B x (1,0))^2+(fderiv ℝ B x (0,1))^2 := by
    unfold stackGraphArea
    rw [Real.sq_sqrt (by positivity)]
  change (d*stackGraphArea B x*⟪A (EuclideanSpace.single 2 1),N⟫)^2 = 1
  rw [e,mul_pow,mul_pow,ha,div_pow]
  have key : (1+(fderiv ℝ B x (1,0))^2+(fderiv ℝ B x (0,1))^2)*m.ofLp 2^2 = d^2 := by
    rw [← mm,show m.ofLp 0 = -(m.ofLp 2*fderiv ℝ B x (1,0)) by linarith,
      show m.ofLp 1 = -(m.ofLp 2*fderiv ℝ B x (0,1)) by linarith]
    ring
  have d0 := hd'.ne'
  field_simp
  linear_combination key

end SteklovLean.Realization.Finite.InitialError
