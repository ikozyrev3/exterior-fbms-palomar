module

public import SteklovLean.Realization.Finite.ArticleDoublingFramed
public import SteklovLean.Realization.Finite.ArticleFullTailNormal
public import SteklovLean.Realization.Flux.FullCap
public import SteklovLean.Realization.Flux.HalfCap

@[expose] public section

/-!
# The flux of a Killing field through a cut of a surface

`cutFlux K Φ D R α β` is `∫ ⟨K,η⟩ ds` over the curve `θ ↦ Φ(R cos θ, R sin θ)`, `α ≤ θ ≤ β`, of the surface parametrized by
`Φ` on `D`. The conormal `η` points away from the cap `{r ≤ R}`: `η ds = T × N dθ`, where `T` is the velocity of the curve and
`N` the unit normal of the parametrization. The value does not depend on the sign of the unit normal of the surface.

* `cutFlux_half`: for the image under an isometry of a graph in the sphere chart it is the integral of `halfDensity`;
* `cutFlux_full`: for the image of a vertical graph and a translation it is the integral of the flat density;
* `rotation_halfFrame`: the rotation field `c⁻¹ e₃ × X` in the frame of a half centre of the doubling.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open Steklov.Realization.Analytic (fullCentreVectorGraphFlux fullCentreGraphFluxDensity)
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-- The rotation about the vertical axis, divided by the boundary radius `c`. -/
def rotationField (c : ℝ) (X : E3) : E3 := c⁻¹ • cross (vec3 0 0 1) X

/-- The velocity of the circle of radius `R`. -/
def cutVelocity (R θ : ℝ) : Plane := R • (-Real.sin θ,Real.cos θ)

/-- The density of the flux: `⟨K,T × N⟩`. -/
def cutDensity (K : E3 → E3) (Φ : Plane → E3) (D : Set Plane) (R θ : ℝ) : ℝ :=
  ⟪K (Φ (R • cutNormal θ)),cross (fderivWithin ℝ Φ D (R • cutNormal θ) (cutVelocity R θ))
    (unitCross (fderivWithin ℝ Φ D (R • cutNormal θ)))⟫

/-- **The flux of `K` through a cut**, with the conormal that points away from the cap. -/
def cutFlux (K : E3 → E3) (Φ : Plane → E3) (D : Set Plane) (R α β : ℝ) : ℝ := ∫ θ in α..β, cutDensity K Φ D R θ

/-- The height and the gradient of a function on `D`. -/
def heightJet (f : Plane → ℝ) (D : Set Plane) (y : Plane) : ℝ × Plane :=
  (f y,(fderivWithin ℝ f D y (1,0),fderivWithin ℝ f D y (0,1)))

theorem cross_smul_left (r : ℝ) (u v : E3) : cross (r • u) v = r • cross u v := by
  rw [cross_eq,cross_eq]
  ext i
  fin_cases i <;> simp [vec3] <;> ring

theorem cross_norm_sq (u v : E3) : ‖cross u v‖^2 = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  rw [cross_eq,inner_eq,inner_eq,inner_eq,inner_eq]
  simp
  ring

/-- A linear isometry preserves the cross product up to a sign. -/
theorem cross_isometry (L : E3 ≃ₗᵢ[ℝ] E3) : ∃ s : ℝ, s*s = 1 ∧ ∀ u v, cross (L u) (L v) = s • L (cross u v) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let s := LinearMap.det (L.toLinearEquiv : E3 →ₗ[ℝ] E3)
  have triple (w u v : E3) : ⟪w,cross u v⟫ = b.det ![w,u,v] := by
    rw [Module.Basis.det_apply,Matrix.det_fin_three]
    simp [b,articleAmbientCross,Module.Basis.toMatrix_apply,cross_apply,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  have key (u v : E3) : cross (L u) (L v) = s • L (cross u v) := by
    refine ext_inner_left ℝ fun x => ?_
    obtain ⟨w,rfl⟩ := L.surjective x
    rw [inner_smul_right,L.inner_map_map,triple w,triple]
    have := Module.Basis.det_comp b (L.toLinearEquiv : E3 →ₗ[ℝ] E3) ![w,u,v]
    rw [← this]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨s,?_,key⟩
  have h := congrArg (fun v => ‖v‖^2) (key (vec3 1 0 0) (vec3 0 1 0))
  simp only [cross_norm_sq,L.norm_map,L.inner_map_map,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
  have e₁ : ‖vec3 1 0 0‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq,inner_eq]; simp
  have e₂ : ‖vec3 0 1 0‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq,inner_eq]; simp
  have e₃ : ⟪vec3 1 0 0,vec3 0 1 0⟫ = 0 := by rw [inner_eq]; simp
  rw [e₁,e₂,e₃] at h
  linarith

theorem graphPoint_eq (f : Plane → ℝ) (y : Plane) : articlePregluingVerticalGraphPoint f y = vec3 y.1 y.2 (f y) := by
  ext i
  fin_cases i <;> simp [articlePregluingVerticalGraphPoint,vec3,PiLp.single_apply]

/-- The derivative of a vertical graph. -/
theorem graphPoint_deriv {f : Plane → ℝ} {D : Set Plane} {y : Plane} (hf : DifferentiableWithinAt ℝ f D y) :
    ∃ G : Plane →L[ℝ] E3, HasFDerivWithinAt (articlePregluingVerticalGraphPoint f) G D y ∧
      ∀ v, G v = vec3 v.1 v.2 (fderivWithin ℝ f D y v) := by
  have h₁ : HasFDerivWithinAt (fun p : Plane => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) D y := hasFDerivWithinAt_fst
  have h₂ : HasFDerivWithinAt (fun p : Plane => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) D y := hasFDerivWithinAt_snd
  refine ⟨_,((h₁.smul_const (EuclideanSpace.single 0 1 : E3)).add (h₂.smul_const (EuclideanSpace.single 1 1 : E3))).add
    (hf.hasFDerivWithinAt.smul_const (EuclideanSpace.single 2 1 : E3)),fun v => ?_⟩
  ext i
  fin_cases i <;> simp [vec3,PiLp.single_apply]

theorem velocity_split (G : Plane →L[ℝ] E3) (R θ : ℝ) :
    G (cutVelocity R θ) = R • ((-Real.sin θ) • G (1,0)+Real.cos θ • G (0,1)) := by
  rw [← map_smul,← map_smul,← map_add,← map_smul]
  congr 1
  simp [cutVelocity]

/-- **The flux density at a half centre.** -/
theorem cutDensity_half {K : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3} (hK : ∀ X, K (L X) = L (cross ax X)) {f : Plane → ℝ}
    {D : Set Plane} {R θ : ℝ} (hf : DifferentiableWithinAt ℝ f D (R • cutNormal θ))
    (hD : UniqueDiffWithinAt ℝ D (R • cutNormal θ))
    (hd : sphereChartDenom (articlePregluingVerticalGraphPoint f (R • cutNormal θ)) ≠ 0) :
    cutDensity K (fun y => L (chartGraph f y)) D R θ = R*halfDensity (cutJet R ax (heightJet f D (R • cutNormal θ)) θ) := by
  set y := R • cutNormal θ with hy
  obtain ⟨G,hG,eG⟩ := graphPoint_deriv hf
  let x := cutJet R ax (heightJet f D y) θ
  have P : jetPoint x = articlePregluingVerticalGraphPoint f y := by rw [graphPoint_eq]; rfl
  have h₁ : HasFDerivWithinAt (chartGraph f) ((sphereChartDerivative (jetPoint x)).comp G) D y := by
    rw [P]
    exact (sphereChart_hasFDerivAt _ hd).comp_hasFDerivWithinAt y hG
  have h₂ : HasFDerivWithinAt (fun y => L (chartGraph f y))
      ((L.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp ((sphereChartDerivative (jetPoint x)).comp G)) D y :=
    (L.toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt.comp_hasFDerivWithinAt y h₁
  obtain ⟨s,ss,hs⟩ := cross_isometry L
  set A := (L.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp ((sphereChartDerivative (jetPoint x)).comp G) with hA
  have a₁ : A (1,0) = L (tangent₁ x) := by
    change L (sphereChartDerivative (jetPoint x) (G (1,0))) = _
    rw [eG]
    rfl
  have a₂ : A (0,1) = L (tangent₂ x) := by
    change L (sphereChartDerivative (jetPoint x) (G (0,1))) = _
    rw [eG]
    rfl
  have T : A (cutVelocity R θ) = R • L (jetTangent x) := by
    rw [velocity_split,a₁,a₂,← map_smul,← map_smul,← map_add]
    rfl
  have abs1 : |s| = 1 := by
    have : |s| * |s| = 1 := by rw [← abs_mul,ss,abs_one]
    nlinarith [abs_nonneg s]
  have N : unitCross A = s • L (‖jetNormal x‖⁻¹ • jetNormal x) := by
    unfold unitCross crossOf
    rw [a₁,a₂,hs]
    change ‖s • L (jetNormal x)‖⁻¹ • s • L (jetNormal x) = _
    rw [norm_smul,L.norm_map,Real.norm_eq_abs,abs1,one_mul,map_smul,smul_comm]
  unfold cutDensity
  rw [← hy,h₂.fderivWithin hD,T,N,cross_smul_left,cross_smul_right,hs,smul_smul s,ss,one_smul]
  change ⟪K (L (sphereChart (articlePregluingVerticalGraphPoint f y))),_⟫ = _
  rw [hK,inner_smul_right,L.inner_map_map,← P]
  rfl

/-- **The flux density at a full centre**, for the translation `L (k₀,k₁,0)`. -/
theorem cutDensity_full {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} (k : EuclideanSpace ℝ (Fin 2)) {f : Plane → ℝ}
    {D : Set Plane} {R θ : ℝ} (hf : DifferentiableWithinAt ℝ f D (R • cutNormal θ))
    (hD : UniqueDiffWithinAt ℝ D (R • cutNormal θ)) :
    cutDensity (fun _ => L (vec3 (k.ofLp 0) (k.ofLp 1) 0)) (fun y => p+L (flatGraph f y)) D R θ =
      R*fullCentreVectorGraphFlux !₂[(heightJet f D (R • cutNormal θ)).2.1,(heightJet f D (R • cutNormal θ)).2.2] k
        (circleNormal θ) := by
  set y := R • cutNormal θ with hy
  obtain ⟨G,hG,eG⟩ := graphPoint_deriv hf
  have h₂ : HasFDerivWithinAt (fun y => p+L (flatGraph f y)) ((L.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp G) D y :=
    ((L.toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt.comp_hasFDerivWithinAt y hG).const_add p
  obtain ⟨s,ss,hs⟩ := cross_isometry L
  set A := (L.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp G with hA
  set q := (heightJet f D y).2 with hq
  have a₁ : A (1,0) = L (vec3 1 0 q.1) := by
    change L (G (1,0)) = _
    rw [eG]
    rfl
  have a₂ : A (0,1) = L (vec3 0 1 q.2) := by
    change L (G (0,1)) = _
    rw [eG]
    rfl
  have T : A (cutVelocity R θ) = R • L (vec3 (-Real.sin θ) (Real.cos θ) (-Real.sin θ*q.1+Real.cos θ*q.2)) := by
    rw [velocity_split,a₁,a₂,← map_smul,← map_smul,← map_add]
    congr 2
    ext i
    fin_cases i <;> simp [vec3]
  have abs1 : |s| = 1 := by
    have : |s| * |s| = 1 := by rw [← abs_mul,ss,abs_one]
    nlinarith [abs_nonneg s]
  have C : cross (vec3 1 0 q.1) (vec3 0 1 q.2) = vec3 (-q.1) (-q.2) 1 := by rw [cross_eq]; simp
  have w : ‖vec3 (-q.1) (-q.2) 1‖ = Real.sqrt (1+(q.1^2+q.2^2)) := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    congr 1
    simp
    ring
  have N : unitCross A = s • L ((Real.sqrt (1+(q.1^2+q.2^2)))⁻¹ • vec3 (-q.1) (-q.2) 1) := by
    unfold unitCross crossOf
    rw [a₁,a₂,hs,C,norm_smul,L.norm_map,Real.norm_eq_abs,abs1,one_mul,w,map_smul,smul_comm]
  unfold cutDensity
  rw [← hy,h₂.fderivWithin hD,T,N,cross_smul_left,cross_smul_right,hs,smul_smul s,ss,one_smul,inner_smul_right,
    L.inner_map_map]
  congr 1
  have nq : ‖(!₂[q.1,q.2] : EuclideanSpace ℝ (Fin 2))‖^2 = q.1^2+q.2^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp
  have pos : 0 < 1+(q.1^2+q.2^2) := by positivity
  have sq := Real.sq_sqrt pos.le
  have W0 : 0 < Real.sqrt (1+(q.1^2+q.2^2)) := Real.sqrt_pos.mpr pos
  unfold fullCentreVectorGraphFlux fullCentreGraphFluxDensity
  rw [nq,circle_inner,circle_inner,cross_eq,inner_eq,PiLp.inner_apply,Fin.sum_univ_two]
  set W := Real.sqrt (1+(q.1^2+q.2^2))
  simp
  field_simp
  linear_combination (-(k.ofLp 0*Real.cos θ+k.ofLp 1*Real.sin θ))*sq

/-- The flux through a half cut of a graph in the sphere chart. -/
theorem cutFlux_half {K : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3} (hK : ∀ X, K (L X) = L (cross ax X)) {f : Plane → ℝ}
    {D : Set Plane} {R : ℝ} (hf : ∀ θ ∈ halfAngles, DifferentiableWithinAt ℝ f D (R • cutNormal θ) ∧
      UniqueDiffWithinAt ℝ D (R • cutNormal θ) ∧
      sphereChartDenom (articlePregluingVerticalGraphPoint f (R • cutNormal θ)) ≠ 0) :
    cutFlux K (fun y => L (chartGraph f y)) D R (-(Real.pi/2)) (Real.pi/2) =
      R*∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R ax (heightJet f D (R • cutNormal θ)) θ) := by
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ hθ => ?_
  rw [uIcc_of_le (by linarith [symm_cube])] at hθ
  obtain ⟨h₁,h₂,h₃⟩ := hf θ hθ
  exact cutDensity_half hK h₁ h₂ h₃

/-- The flux through a full cut of a vertical graph. -/
theorem cutFlux_full {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} (k : EuclideanSpace ℝ (Fin 2)) {f : Plane → ℝ} {R : ℝ}
    (hf : ∀ θ ∈ fullAngles, DifferentiableAt ℝ f (R • cutNormal θ)) :
    cutFlux (fun _ => L (vec3 (k.ofLp 0) (k.ofLp 1) 0)) (fun y => p+L (flatGraph f y)) univ R (-Real.pi) Real.pi =
      R*∫ θ in -Real.pi..Real.pi, fullCentreVectorGraphFlux
        !₂[(heightJet f univ (R • cutNormal θ)).2.1,(heightJet f univ (R • cutNormal θ)).2.2] k (circleNormal θ) := by
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ hθ => ?_
  rw [full_uIcc] at hθ
  exact cutDensity_full k (hf θ hθ).differentiableWithinAt uniqueDiffWithinAt_univ

/-! ### The rotation field in the frame of a half centre -/

theorem frame_columns (m p : ℝ) (X : E3) : (articleHalfRecenteringQTransposeLinearIsometryEquiv m p).symm X =
    X.ofLp 0 • articleHalfRecenteringQColumn0 m+X.ofLp 1 • articleHalfRecenteringQColumn1 m p+
      X.ofLp 2 • articleHalfRecenteringQColumn2 m p := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  obtain ⟨h₀,h₁,h₂⟩ := articleHalfRecenteringQTranspose_inverse_on_columns m p
  have a (Y : E3) : articleHalfRecenteringQTransposeLinearIsometryEquiv m p Y = articleHalfRecenteringQTranspose m p Y := rfl
  rw [map_add,map_add,map_smul,map_smul,map_smul,a,a,a,h₀,h₁,h₂]
  ext i
  fin_cases i <;> simp [PiLp.single_apply]

theorem boundary_coefficients {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    articleHalfRecenteringCandidateFirst (articleAnnulusBoundaryChartDisplacement c) = c ∧
      articleHalfRecenteringCandidateSine (articleAnnulusBoundaryChartDisplacement c) = Real.sqrt (1-c^2) := by
  have s : Real.sqrt (1-c^2)^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  unfold articleHalfRecenteringCandidateFirst articleHalfRecenteringCandidateSine articleAnnulusBoundaryChartDisplacement
  have h : (1+c) ≠ 0 := by positivity
  constructor
  · field_simp
    nlinarith
  · field_simp
    first
    | linear_combination (-4*Real.sqrt (1-c^2))*s
    | linear_combination (4*Real.sqrt (1-c^2))*s

/-- **The rotation field in the frame of a half centre of the doubling.** -/
theorem rotation_halfFrame {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : Real.Angle) (X : E3) :
    rotationField c (halfFrame c θ X) = halfFrame c θ (cross (vec3 (Real.sqrt (1-c^2)/c) 0 1) X) := by
  obtain ⟨f,g⟩ := boundary_coefficients hc hc1
  have s : Real.sqrt (1-c^2)*Real.sqrt (1-c^2) = 1-c^2 := Real.mul_self_sqrt (by nlinarith)
  have e (X : E3) : halfFrame c θ X = articleAnnulusAzimuthRotation (θ.toReal : Real.Angle)
      (vec3 (c*X.ofLp 0-Real.sqrt (1-c^2)*X.ofLp 2) (X.ofLp 1) (Real.sqrt (1-c^2)*X.ofLp 0+c*X.ofLp 2)) := by
    change articleAnnulusAzimuthRotation _ ((articleHalfRecenteringQTransposeLinearIsometryEquiv _ 0).symm X) = _
    rw [frame_columns]
    congr 1
    ext i
    fin_cases i <;> simp [vec3,articleHalfRecenteringQColumn0,articleHalfRecenteringQColumn1,articleHalfRecenteringQColumn2,
      articleHalfRecenteringQMeridian,f,g,sphereChartXAxis,PiLp.single_apply] <;> ring
  rw [e,e,cross_eq]
  unfold rotationField
  rw [cross_eq]
  ext i
  fin_cases i
  · simp [articleAnnulusAzimuthRotation,vec3]
    field_simp
    linear_combination (Real.Angle.cos θ*X.ofLp 1)*s
  · simp [articleAnnulusAzimuthRotation,vec3]
    field_simp
    linear_combination (Real.Angle.sin θ*X.ofLp 1)*s
  · simp [articleAnnulusAzimuthRotation,vec3]
    field_simp
    ring

end SteklovLean.Realization.Flux
