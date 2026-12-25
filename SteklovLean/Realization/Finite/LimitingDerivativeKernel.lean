module

public import SteklovLean.Realization.Finite.FullShapeInverse
public import SteklovLean.Realization.Finite.LimitingDerivativeHeights

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact original full force along the COMPLETE input line once the actual
full-waist variation vanishes. All other variation groups remain arbitrary. -/
theorem sourceInputLine_full_force_eq (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (hu : v.2.2.1 = 0) (t : ℝ) (i : ZMod gamma) :
    limitingDoublingFullForce (polygonDoublingInputChart gamma b (t • v)) i =
      limitingDoublingFullForce (polygonShapePath gamma b v.2.2.2.2.1.1 v.2.2.2.2.2.1.1 t) i-
        ((t*v.2.1 : ℝ) : ℂ) := by
  classical
  simp [limitingDoublingFullForce, polygonDoublingInputChart, polygonShapePath,
    doublingFullWeight, doublingBackground, doublingComplexPoint, doublingOffset, doublingAngle, hu]
  ring

/-- Genuine full complex force derivative on the COMPLETE input line, after
only the previously proved full-waist kernel reduction. -/
theorem sourceInputLine_full_force_hasDerivAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (hu : v.2.2.1 = 0) (i : ZMod gamma) :
    HasDerivAt (fun t : ℝ => limitingDoublingFullForce (polygonDoublingInputChart gamma b (t • v)) i)
      (((fullRadialShapeOperator gamma v.2.2.2.2.1).1 i : ℂ)-
        ((fullAngularShapeOperator gamma v.2.2.2.2.2.1).1 i : ℂ)*Complex.I-(v.2.1 : ℂ)) 0 := by
  have hs := polygonShapePath_full_force_hasDerivAt gamma b v.2.2.2.2.1.1 v.2.2.2.2.2.1.1 i
  have he := polygonShapePath_full_force_derivative_blocks gamma b v.2.2.2.2.1 v.2.2.2.2.2.1 i
  rw [hs.deriv] at he
  rw [he] at hs
  have hb : HasDerivAt (fun t : ℝ => ((t*v.2.1 : ℝ) : ℂ)) (v.2.1 : ℂ) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).ofReal_comp using 1 <;> simp
  convert! hs.sub hb using 1
  funext t
  exact sourceInputLine_full_force_eq gamma b v hu t i

/-- The actual radial row of the complete fderiv, with no omitted parameter
assumed zero except the full-waist variation already forced by heights. -/
theorem sourceLimitingDerivative_full_radial_of_waist_zero (gamma b : ℕ)
    [NeZero gamma] [NeZero b] (v : DoublingInputVariations gamma b) (hu : v.2.2.1 = 0)
    (r : EvenReflectionIndex gamma) :
    (sourceLimitingDerivative gamma b v).2.2.1 r =
      (fullRadialShapeOperator gamma v.2.2.2.2.1).1 r.1-v.2.1 := by
  let l : IndependentDoublingResiduals gamma b →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.2.2.1 r, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hc : HasDerivAt (fun t : ℝ =>
      (limitingDoublingFullForce (polygonDoublingInputChart gamma b (t • v)) r.1).re)
      ((sourceLimitingDerivative gamma b v).2.2.1 r) 0 := by
    convert! (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt 0
      (sourceLimitingDerivative_hasDerivAt_line gamma b v) using 1
  have hr : HasDerivAt (fun t : ℝ =>
      (limitingDoublingFullForce (polygonDoublingInputChart gamma b (t • v)) r.1).re)
      ((fullRadialShapeOperator gamma v.2.2.2.2.1).1 r.1-v.2.1) 0 := by
    convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (sourceInputLine_full_force_hasDerivAt gamma b v hu r.1) using 1 <;> simp
  exact hc.unique hr

theorem sourceLimitingDerivative_full_angular_of_waist_zero (gamma b : ℕ)
    [NeZero gamma] [NeZero b] (v : DoublingInputVariations gamma b) (hu : v.2.2.1 = 0)
    (r : FreeReflectionIndex gamma) :
    (sourceLimitingDerivative gamma b v).2.2.2.1 r =
      (fullAngularShapeOperator gamma v.2.2.2.2.2.1).1 r.1 := by
  let l : IndependentDoublingResiduals gamma b →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.2.2.2.1 r, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hc : HasDerivAt (fun t : ℝ =>
      -(limitingDoublingFullForce (polygonDoublingInputChart gamma b (t • v)) r.1).im)
      ((sourceLimitingDerivative gamma b v).2.2.2.1 r) 0 := by
    convert! (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt 0
      (sourceLimitingDerivative_hasDerivAt_line gamma b v) using 1
  have ha : HasDerivAt (fun t : ℝ =>
      -(limitingDoublingFullForce (polygonDoublingInputChart gamma b (t • v)) r.1).im)
      ((fullAngularShapeOperator gamma v.2.2.2.2.2.1).1 r.1) 0 := by
    convert! (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      (sourceInputLine_full_force_hasDerivAt gamma b v hu r.1)).neg using 1 <;> simp
  exact hc.unique ha

/-- Actual complete-derivative kernel membership eliminates ALL scalar,
waist and full-shape variation groups; only boundary phases remain. -/
theorem sourceLimitingDerivative_kernel_full_reduction (gamma b : ℕ)
    [NeZero gamma] [NeZero b] (v : DoublingInputVariations gamma b)
    (hD : sourceLimitingDerivative gamma b v = 0) :
    v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2.1 = 0 ∧
      v.2.2.2.2.1 = 0 ∧ v.2.2.2.2.2.1 = 0 := by
  obtain ⟨hu,m,hκ,hm1,hm2⟩ := sourceLimitingDerivative_kernel_height_reduction gamma b v hD
  have hRsel (r : EvenReflectionIndex gamma) :
      (fullRadialShapeOperator gamma v.2.2.2.2.1).1 r.1-v.2.1 = 0 := by
    rw [← sourceLimitingDerivative_full_radial_of_waist_zero gamma b v hu r,hD]
    rfl
  have hRpar (i : ZMod gamma) :
      (fullRadialShapeOperator gamma v.2.2.2.2.1).1 (-i)-v.2.1 =
      (fullRadialShapeOperator gamma v.2.2.2.2.1).1 i-v.2.1 := by
    rw [(fullRadialShapeOperator gamma v.2.2.2.2.1).2.1 i]
  have hR : ∀ i : ZMod gamma, (fullRadialShapeOperator gamma v.2.2.2.2.1).1 i-v.2.1 = 0 :=
    (evenReflection_zero_iff (n := gamma)
      (fun i : ZMod gamma => (fullRadialShapeOperator gamma v.2.2.2.2.1).1 i-v.2.1) hRpar).mp hRsel
  have hs : (∑ i, ((fullRadialShapeOperator gamma v.2.2.2.2.1).1 i-v.2.1)) = 0 := by
    simp only [hR,Finset.sum_const_zero]
  rw [Finset.sum_sub_distrib,(fullRadialShapeOperator gamma v.2.2.2.2.1).2.2,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hs
  have hn : (gamma : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne gamma
  have hbg : v.2.1 = 0 := (mul_eq_zero.mp (show (gamma : ℝ)*v.2.1 = 0 by linarith)).resolve_left hn
  have hm : doublingMeanBlock gamma b (v.1,m,v.2.1) = 0 := by
    refine Prod.ext hm1 (Prod.ext hm2 ?_)
    change -v.2.1 = 0
    rw [hbg,neg_zero]
  have hmean := doublingMeanBlock_kernel_zero gamma b (v.1,m,v.2.1) hm
  have hσ : v.1 = 0 := congrArg Prod.fst hmean
  have hm0 : m = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hmean
  have hκ0 : v.2.2.2.1 = 0 := by
    apply Subtype.ext
    funext j
    change v.2.2.2.1.1 j = 0
    rw [hκ,hm0]
  have hRadial : fullRadialShapeOperator gamma v.2.2.2.2.1 = 0 := by
    apply Subtype.ext
    funext i
    change (fullRadialShapeOperator gamma v.2.2.2.2.1).1 i = 0
    simpa only [hbg,sub_zero] using hR i
  have hx : v.2.2.2.2.1 = 0 := by
    apply fullRadialShapeOperator_injective gamma
    rw [map_zero]
    exact hRadial
  have hAsel (r : FreeReflectionIndex gamma) :
      (fullAngularShapeOperator gamma v.2.2.2.2.2.1).1 r.1 = 0 := by
    rw [← sourceLimitingDerivative_full_angular_of_waist_zero gamma b v hu r,hD]
    rfl
  have hA := (oddReflection_zero_iff (n := gamma) _ (fullAngularShapeOperator gamma v.2.2.2.2.2.1).2).mp hAsel
  have hAngular : fullAngularShapeOperator gamma v.2.2.2.2.2.1 = 0 := by
    apply Subtype.ext
    funext i
    change (fullAngularShapeOperator gamma v.2.2.2.2.2.1).1 i = 0
    exact hA i
  have ha : v.2.2.2.2.2.1 = 0 := by
    apply fullAngularShapeOperator_injective gamma
    rw [map_zero]
    exact hAngular
  exact ⟨hσ,hbg,hu,hκ0,hx,ha⟩

/-- The actual remaining boundary row on pure original boundary-phase data,
at exactly the source kept FREE angular index. -/
theorem sourceLimitingDerivative_boundary_phase (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (a : ReflectedBoundaryPhases b) (r : FreeReflectionIndex b) :
    (sourceLimitingDerivative gamma b (0,0,0,0,0,0,a)).2.2.2.2 r =
      boundaryPolygonShapeOperator b a.1 r.1 := by
  let v : DoublingInputVariations gamma b := (0,0,0,0,0,0,a)
  let l : IndependentDoublingResiduals gamma b →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.2.2.2.2 r, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hc : HasDerivAt (fun t : ℝ => limitingDoublingBoundaryForce
      (polygonDoublingInputChart gamma b (t • v)) r.1)
      ((sourceLimitingDerivative gamma b v).2.2.2.2 r) 0 := by
    convert! (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt 0
      (sourceLimitingDerivative_hasDerivAt_line gamma b v) using 1
  have he (t : ℝ) : polygonDoublingInputChart gamma b (t • v) =
      polygonBoundaryPhasePath gamma b a.1 t := by
    simp [v,polygonDoublingInputChart,polygonBoundaryPhasePath]
    rfl
  have hb : HasDerivAt (fun t : ℝ => limitingDoublingBoundaryForce
      (polygonDoublingInputChart gamma b (t • v)) r.1)
      (boundaryPolygonShapeOperator b a.1 r.1) 0 := by
    simpa only [he] using polygonBoundaryPhasePath_force_hasDerivAt gamma b a.1 r.1
  exact hc.unique hb

/-- ZERO kernel of the ONE genuine complete Frechet derivative of EXACT M_0,
with all original source normalizations/reflections and independent equations. -/
theorem sourceLimitingDerivative_kernel_zero (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) (hD : sourceLimitingDerivative gamma b v = 0) : v = 0 := by
  obtain ⟨hσ,hB,hω,hκ,hx,ha⟩ := sourceLimitingDerivative_kernel_full_reduction gamma b v hD
  rcases v with ⟨sigma,B,omega,kappa,x,a,beta⟩
  change sigma = 0 at hσ
  change B = 0 at hB
  change omega = 0 at hω
  change kappa = 0 at hκ
  change x = 0 at hx
  change a = 0 at ha
  subst sigma
  subst B
  subst omega
  subst kappa
  subst x
  subst a
  have hβ : beta = 0 := by
    apply (independentBoundaryShapeEquiv b).injective
    rw [map_zero]
    funext r
    change boundaryPolygonShapeOperator b beta.1 r.1 = 0
    rw [← sourceLimitingDerivative_boundary_phase gamma b beta r,hD]
    rfl
  subst beta
  rfl

/-- Injectivity of the ACTUAL complete derivative, not of a surrogate matrix. -/
theorem sourceLimitingDerivative_injective (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    Function.Injective (sourceLimitingDerivative gamma b) := by
  change Function.Injective (sourceLimitingDerivative gamma b).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  exact sourceLimitingDerivative_kernel_zero gamma b v hv

end SteklovLean.Realization.Finite


