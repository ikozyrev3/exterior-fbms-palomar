module

public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHeightHolder

@[expose] public section

/-! # The genuine Poisson continuation in the full product-metric Hölder carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_55b6c4ae_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonJointHolderConstant (α : ℝ≥0) : ℝ := 1+poissonHeightHolderConstant α

theorem poissonJointHolderConstant_nonneg (α : ℝ≥0) : 0 ≤ poissonJointHolderConstant α := by
  unfold poissonJointHolderConstant
  linarith [poissonHeightHolderConstant_nonneg α]

theorem halfCylinderPoisson_source_joint_holder {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α)
    (p z : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    |halfCylinderPoisson (sourceToContinuousCLM α q) p - halfCylinderPoisson (sourceToContinuousCLM α q) z| ≤
      poissonJointHolderConstant α * ‖q‖ * dist p z^(α : ℝ) := by
  have ht := ((halfCylinderPoisson (sourceToContinuousCLM α q)).curry p.1 -
    (halfCylinderPoisson (sourceToContinuousCLM α q)).curry z.1).norm_coe_le_norm p.2
  have hh := ht.trans (norm_halfCylinderPoisson_source_height_holder hα1 q z.1 p.1)
  have ha := halfCylinderPoisson_source_holder q z.1 p.2 z.2
  have hdheight : |p.1.val-z.1.val| ≤ dist p z := by
    change dist p.1 z.1 ≤ max (dist p.1 z.1) (dist p.2 z.2)
    exact le_max_left _ _
  have hdangle : dist p.2 z.2 ≤ dist p z := le_max_right _ _
  have hpheight := Real.rpow_le_rpow (abs_nonneg (p.1.val-z.1.val)) hdheight α.property
  have hpangle := Real.rpow_le_rpow dist_nonneg hdangle α.property
  have hhh := hh.trans (mul_le_mul_of_nonneg_left hpheight
    (mul_nonneg (poissonHeightHolderConstant_nonneg α) (norm_nonneg q)))
  have haa := ha.trans (mul_le_mul_of_nonneg_left hpangle (norm_nonneg q))
  have htri := abs_sub_le (halfCylinderPoisson (sourceToContinuousCLM α q) p)
    (halfCylinderPoisson (sourceToContinuousCLM α q) (z.1,p.2))
    (halfCylinderPoisson (sourceToContinuousCLM α q) z)
  unfold poissonJointHolderConstant
  have halg (A N D : ℝ) : A*N*D+N*D = (1+A)*N*D := by ring
  exact (htri.trans (add_le_add hhh haa)).trans_eq (halg _ _ _)

def halfCylinderPoissonHolderSource {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) :
    Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  ofBounded (boundedLipschitzBCF (halfCylinderPoisson (sourceToContinuousCLM α q)) ‖q‖
    (fun p => (abs_halfCylinderPoisson_le _ p).trans (norm_sourceToContinuous_le q)))
    (poissonJointHolderConstant α * ‖q‖) (halfCylinderPoisson_source_joint_holder hα1 q)

@[simp] theorem halfCylinderPoissonHolderSource_values {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    values (halfCylinderPoissonHolderSource hα1 q) p = halfCylinderPoisson (sourceToContinuousCLM α q) p := rfl

theorem norm_halfCylinderPoissonHolderSource_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) :
    ‖halfCylinderPoissonHolderSource hα1 q‖ ≤ poissonJointHolderConstant α * ‖q‖ := by
  apply (norm_ofBounded_le _ (mul_nonneg (poissonJointHolderConstant_nonneg α) (norm_nonneg q)) _).trans
  apply max_le
  · have hbcf : ‖boundedLipschitzBCF (halfCylinderPoisson (sourceToContinuousCLM α q)) ‖q‖
        (fun p => (abs_halfCylinderPoisson_le _ p).trans (norm_sourceToContinuous_le q))‖ ≤ ‖q‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
        (fun p => (abs_halfCylinderPoisson_le _ p).trans (norm_sourceToContinuous_le q))
    apply hbcf.trans
    unfold poissonJointHolderConstant
    nlinarith [mul_nonneg (poissonHeightHolderConstant_nonneg α) (norm_nonneg q)]
  · exact le_refl _

def halfCylinderPoissonHolderLinear {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    Source (AddCircle (2 * Real.pi)) α →ₗ[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α where
  toFun := halfCylinderPoissonHolderSource hα1
  map_add' := by
    intro q q'
    apply source_ext
    intro p
    change circlePoissonFamily (Real.exp (-p.1.val)) (sourceToContinuousCLM α (q+q')) p.2 = _
    rw [map_add, map_add]
    rfl
  map_smul' := by
    intro c q
    apply source_ext
    intro p
    change circlePoissonFamily (Real.exp (-p.1.val)) (sourceToContinuousCLM α (c • q)) p.2 = _
    rw [map_smul, map_smul]
    rfl

def halfCylinderPoissonHolderCLM {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    Source (AddCircle (2 * Real.pi)) α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  (halfCylinderPoissonHolderLinear hα1).mkContinuous (poissonJointHolderConstant α)
    (norm_halfCylinderPoissonHolderSource_le hα1)


end Steklov.Realization.Analytic.Holder
