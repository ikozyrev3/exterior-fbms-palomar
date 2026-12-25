module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonClosedMixed
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHeightSemigroup
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonValuePrimitive

@[expose] public section

/-! # The actual radial and mixed fields are Poisson continuations of their boundary traces -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_4630b2fa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Differentiating the genuine height semigroup in the uniform circle
norm propagates the actual boundary radial derivative. -/
theorem halfCylinderPoissonJetRadial_propagation {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) :
    (halfCylinderPoisson ((halfCylinderPoissonJetRadial f).curry ⟨0, by simp⟩)).curry t =
      (halfCylinderPoissonJetRadial f).curry t := by
  let P := circlePoissonFamily (Real.exp (-t.val))
  have hL : HasDerivAt (fun x : ℝ => P (poissonJetValuePrimitive f x))
      (P (poissonJetRadialPrimitive f 0)) 0 :=
    P.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_poissonJetValuePrimitive f 0)
  have hR : HasDerivAt (fun x : ℝ => poissonJetValuePrimitive f (t.val+x))
      (poissonJetRadialPrimitive f t.val) 0 := by
    simpa only [add_zero] using!
      HasDerivAt.comp_const_add t.val 0 (hasDerivAt_poissonJetValuePrimitive f (t.val+0))
  have hEq (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      poissonJetValuePrimitive f (t.val+x) = P (poissonJetValuePrimitive f x) := by
    have hx0 : 0 ≤ x := hx
    rw [poissonJetValuePrimitive_eq f ⟨x, hx⟩,
      poissonJetValuePrimitive_eq f ⟨t.val+x, by exact add_nonneg t.property hx0⟩]
    exact (logarithmicPoissonFamily_semigroup f.val.1 t.property hx0).symm
  have hL' : HasDerivWithinAt (fun x : ℝ => poissonJetValuePrimitive f (t.val+x))
      (P (poissonJetRadialPrimitive f 0)) (Ici (0 : ℝ)) 0 := by
    apply hL.hasDerivWithinAt.congr_of_mem hEq
    simp
  change P (poissonJetRadialPrimitive f 0) = poissonJetRadialPrimitive f t.val
  exact hL'.derivWithin (uniqueDiffWithinAt_Ici 0) |>.symm.trans
    (hR.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- Angular differentiation of the propagated genuine radial field
propagates the actual mixed field, including at height zero. -/
theorem halfCylinderPoissonJetMixed_propagation {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (f : CircleC2Jet α) (t : Ici (0 : ℝ)) :
    (halfCylinderPoisson ((halfCylinderPoissonJetMixed hα0 f).curry ⟨0, by simp⟩)).curry t =
      (halfCylinderPoissonJetMixed hα0 f).curry t := by
  ext θ
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change halfCylinderPoisson ((halfCylinderPoissonJetMixed hα0 f).curry ⟨0, by simp⟩)
    (t, (θ : AddCircle (2 * Real.pi))) = halfCylinderPoissonJetMixed hα0 f (t, (θ : AddCircle (2 * Real.pi)))
  have hL := hasDerivAt_halfCylinderPoisson
    ((halfCylinderPoissonJetRadial f).curry ⟨0, by simp⟩)
    ((halfCylinderPoissonJetMixed hα0 f).curry ⟨0, by simp⟩)
    (hasDerivAt_halfCylinderPoissonJetRadial_boundary hα0 f) t θ
  have he := halfCylinderPoissonJetRadial_propagation f t
  have hefun : (fun x : ℝ => halfCylinderPoisson ((halfCylinderPoissonJetRadial f).curry ⟨0, by simp⟩)
      (t, (x : AddCircle (2 * Real.pi)))) =
      (fun x : ℝ => halfCylinderPoissonJetRadial f (t, (x : AddCircle (2 * Real.pi)))) := by
    funext x
    exact congrArg (fun F : C(AddCircle (2 * Real.pi), ℝ) => F (x : AddCircle (2 * Real.pi))) he
  rw [hefun] at hL
  by_cases ht : t.val = 0
  · have he0 : t = ⟨0, by simp⟩ := Subtype.ext ht
    subst t
    exact hL.unique (hasDerivAt_halfCylinderPoissonJetRadial_boundary hα0 f θ)
  · have htpos : 0 < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
    have hR := hasDerivAt_logarithmicPoissonRadial_angle f.val.1 f.val.2.1
      (circleC2Jet_first_hasDerivAt f) htpos θ
    have hrfun : (fun x : ℝ => halfCylinderPoissonJetRadial f (t, (x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => logarithmicPoissonRadial f.val.1 t.val (x : AddCircle (2 * Real.pi))) := by
      funext x
      exact halfCylinderPoissonJetRadial_eq f t htpos _
    rw [hrfun] at hL
    rw [halfCylinderPoissonJetMixed_eq hα0 f t htpos]
    exact hL.unique hR

end Steklov.Realization.Analytic.Holder
