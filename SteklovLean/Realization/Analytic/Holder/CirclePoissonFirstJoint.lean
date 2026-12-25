module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMixedBounded
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialConjugate

@[expose] public section

/-! # Uniform joint Lipschitz control of the actual closed first derivatives -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_50be7591_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem halfCylinderPoissonJetRadial_eq_conjugate_closed {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (θ : AddCircle (2 * Real.pi)) :
    halfCylinderPoissonJetRadial f (t, θ) =
      -halfCylinderConjugate hα0 (circleC2FirstHolderSource hα1 f) (t, θ) := by
  by_cases ht : t.val = 0
  · have he : t = ⟨0, by simp⟩ := Subtype.ext ht
    rw [he, halfCylinderPoissonJetRadial_boundary_conjugate hα0 hα1 f θ]
    change _ = -circleConjugatePoissonClosed hα0 _ (⟨Real.exp (-(0 : ℝ)), Real.exp_pos _⟩, θ)
    simp only [neg_zero, Real.exp_zero]
    rfl
  · exact halfCylinderPoissonJetRadial_eq_conjugate hα0 hα1 f t
      (lt_of_le_of_ne t.property (Ne.symm ht)) θ

theorem abs_halfCylinderPoissonJetRadial_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoissonJetRadial f p| ≤
      (conjugateHolderSupConstant α * firstHolderProjectionConstant α) * ‖f‖ := by
  rw [show p = (p.1,p.2) from rfl, halfCylinderPoissonJetRadial_eq_conjugate_closed hα0 hα1 f]
  change |-circleConjugatePoissonClosed hα0 (circleC2FirstHolderSource hα1 f) _| ≤ _
  rw [abs_neg]
  exact (abs_circleConjugatePoissonClosed_le hα0 _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_circleC2FirstHolderSource_le hα1 f)
      (conjugateHolderSupConstant_nonneg hα0)).trans_eq (by ring))

theorem hasDerivAt_halfCylinderPoissonJetRadial_angular {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α) (t : Ici (0 : ℝ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => halfCylinderPoissonJetRadial f (t, (x : AddCircle (2 * Real.pi))))
      (halfCylinderPoissonJetMixed hα0 f (t, (θ : AddCircle (2 * Real.pi)))) θ := by
  by_cases ht : t.val = 0
  · have he : t = ⟨0, by simp⟩ := Subtype.ext ht
    rw [he]
    exact hasDerivAt_halfCylinderPoissonJetRadial_boundary hα0 f θ
  · have htpos : 0 < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
    have he : (fun x : ℝ => halfCylinderPoissonJetRadial f (t, (x : AddCircle (2 * Real.pi)))) =
        (fun x : ℝ => logarithmicPoissonRadial f.val.1 t.val (x : AddCircle (2 * Real.pi))) := by
      funext x
      exact halfCylinderPoissonJetRadial_eq f t htpos _
    rw [he, halfCylinderPoissonJetMixed_eq hα0 f t htpos]
    exact hasDerivAt_logarithmicPoissonRadial_angle f.val.1 f.val.2.1
      (circleC2Jet_first_hasDerivAt f) htpos θ

theorem halfCylinderPoissonJetRadial_angular_lipschitz {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α) (t : Ici (0 : ℝ))
    (θ φ : AddCircle (2 * Real.pi)) :
    |halfCylinderPoissonJetRadial f (t, θ) - halfCylinderPoissonJetRadial f (t, φ)| ≤
      conjugateHolderSupConstant α * ‖f‖ * dist θ φ := by
  have hb : ‖(halfCylinderPoissonJetMixed hα0 f).curry t‖ ≤ conjugateHolderSupConstant α * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (conjugateHolderSupConstant_nonneg hα0) (norm_nonneg f))).mpr
    intro θ
    exact abs_halfCylinderPoissonJetMixed_le hα0 f (t, θ)
  exact (circleCMap_lipschitz_of_hasDerivAt ((halfCylinderPoissonJetRadial f).curry t)
    ((halfCylinderPoissonJetMixed hα0 f).curry t)
    (hasDerivAt_halfCylinderPoissonJetRadial_angular hα0 f t) θ φ).trans
      (mul_le_mul_of_nonneg_right hb dist_nonneg)

/-- The actual first angular derivative has its actual radial derivative
on the entire closed half-line, including the original right boundary. -/
theorem hasDerivWithinAt_logarithmicPoissonFirst_closed {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α) (t : Ici (0 : ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (fun x : ℝ => logarithmicPoissonValue f.val.2.1 x θ)
      (halfCylinderPoissonJetMixed hα0 f (t, θ)) (Ici (0 : ℝ)) t.val := by
  by_cases ht : t.val = 0
  · have he : t = ⟨0, by simp⟩ := Subtype.ext ht
    rw [he]
    exact hasDerivWithinAt_logarithmicPoissonFirst_boundary hα0 f θ
  · have htpos : 0 < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
    rw [halfCylinderPoissonJetMixed_eq hα0 f t htpos θ]
    exact (hasDerivAt_logarithmicPoissonValue f.val.2.1 htpos θ).hasDerivWithinAt

theorem halfCylinderPoissonFirst_height_lipschitz {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α) (s t : Ici (0 : ℝ))
    (θ : AddCircle (2 * Real.pi)) :
    |halfCylinderPoisson f.val.2.1 (t, θ) - halfCylinderPoisson f.val.2.1 (s, θ)| ≤
      conjugateHolderSupConstant α * ‖f‖ * |t.val-s.val| := by
  have hd (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :=
    hasDerivWithinAt_logarithmicPoissonFirst_closed hα0 f ⟨x, hx⟩ θ
  have hb (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      ‖halfCylinderPoissonJetMixed hα0 f (⟨max x 0, le_max_right x 0⟩, θ)‖ ≤
        conjugateHolderSupConstant α * ‖f‖ :=
    abs_halfCylinderPoissonJetMixed_le hα0 f _
  have hd' (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun y : ℝ => logarithmicPoissonValue f.val.2.1 y θ)
        (halfCylinderPoissonJetMixed hα0 f (⟨max x 0, le_max_right x 0⟩, θ)) (Ici (0 : ℝ)) x := by
    simpa only [max_eq_left (show 0 ≤ x from hx)] using! hd x hx
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd' hb (convex_Ici (0 : ℝ)) s.property t.property
  simpa only [Real.norm_eq_abs] using! h

theorem halfCylinderPoissonFirst_angular_lipschitz {α : ℝ≥0} (f : CircleC2Jet α)
    (t : Ici (0 : ℝ)) (θ φ : AddCircle (2 * Real.pi)) :
    |halfCylinderPoisson f.val.2.1 (t, θ) - halfCylinderPoisson f.val.2.1 (t, φ)| ≤
      ‖f‖ * dist θ φ := by
  have hb : ‖(halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2)).curry t‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro θ
    have h := abs_halfCylinderPoissonJetSecondRadial_le f (t, θ)
    simpa only [halfCylinderPoissonJetSecondRadial, ContinuousMap.neg_apply, abs_neg] using! h
  exact (circleCMap_lipschitz_of_hasDerivAt ((halfCylinderPoisson f.val.2.1).curry t)
    ((halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2)).curry t)
    (halfCylinderPoisson_jet_second f t) θ φ).trans
      (mul_le_mul_of_nonneg_right hb dist_nonneg)

/-- Joint control uses the true height and quotient-circle metric,
with no lower bound on either height. -/
theorem halfCylinderPoissonFirst_joint_lipschitz {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α)
    (p q : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoisson f.val.2.1 p - halfCylinderPoisson f.val.2.1 q| ≤
      ‖f‖ * (conjugateHolderSupConstant α * |p.1.val-q.1.val| + dist p.2 q.2) := by
  have h := abs_sub_le (halfCylinderPoisson f.val.2.1 p)
    (halfCylinderPoisson f.val.2.1 (q.1, p.2)) (halfCylinderPoisson f.val.2.1 q)
  have hh := halfCylinderPoissonFirst_height_lipschitz hα0 f q.1 p.1 p.2
  have ha := halfCylinderPoissonFirst_angular_lipschitz f q.1 p.2 q.2
  exact (h.trans (add_le_add hh ha)).trans_eq (by ring)

theorem halfCylinderPoissonJetRadial_joint_lipschitz {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α)
    (p q : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoissonJetRadial f p - halfCylinderPoissonJetRadial f q| ≤
      ‖f‖ * (|p.1.val-q.1.val| + conjugateHolderSupConstant α * dist p.2 q.2) := by
  have h := abs_sub_le (halfCylinderPoissonJetRadial f p)
    (halfCylinderPoissonJetRadial f (q.1, p.2)) (halfCylinderPoissonJetRadial f q)
  have hh := halfCylinderPoissonJetRadial_height_bound f q.1 p.1 p.2
  have ha := halfCylinderPoissonJetRadial_angular_lipschitz hα0 f q.1 p.2 q.2
  exact (h.trans (add_le_add hh ha)).trans_eq (by ring)

theorem halfCylinderPoissonFirst_joint_metric {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α)
    (p q : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoisson f.val.2.1 p - halfCylinderPoisson f.val.2.1 q| ≤
      ((1+conjugateHolderSupConstant α) * ‖f‖) * dist p q := by
  have ht : |p.1.val-q.1.val| ≤ dist p q := by
    change dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_left _ _
  have ha : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have hh := mul_le_mul_of_nonneg_left ht (conjugateHolderSupConstant_nonneg hα0)
  exact (halfCylinderPoissonFirst_joint_lipschitz hα0 f p q).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hh ha) (norm_nonneg f)).trans_eq (by ring))

theorem halfCylinderPoissonJetRadial_joint_metric {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (f : CircleC2Jet α)
    (p q : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoissonJetRadial f p - halfCylinderPoissonJetRadial f q| ≤
      ((1+conjugateHolderSupConstant α) * ‖f‖) * dist p q := by
  have ht : |p.1.val-q.1.val| ≤ dist p q := by
    change dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_left _ _
  have ha : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have hh := mul_le_mul_of_nonneg_left ha (conjugateHolderSupConstant_nonneg hα0)
  exact (halfCylinderPoissonJetRadial_joint_lipschitz hα0 f p q).trans
    ((mul_le_mul_of_nonneg_left (add_le_add ht hh) (norm_nonneg f)).trans_eq (by ring))

end Steklov.Realization.Analytic.Holder
