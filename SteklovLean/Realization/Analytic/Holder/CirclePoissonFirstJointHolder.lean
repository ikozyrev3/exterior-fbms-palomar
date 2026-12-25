module

public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonLinearity
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonFirstJoint

@[expose] public section

/-! # The actual first Poisson derivatives in the full half-cylinder Hölder carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_c1289827_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonFirstJointHolderConstant (α : ℝ≥0) : ℝ :=
  max 2 (1+conjugateHolderSupConstant α)

def poissonRadialJointHolderConstant (α : ℝ≥0) : ℝ :=
  max (2*(conjugateHolderSupConstant α * firstHolderProjectionConstant α))
    (1+conjugateHolderSupConstant α)

def halfCylinderPoissonFirstHolderSource {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  boundedLipschitzHolderSource hα1 (halfCylinderPoisson f.val.2.1) ‖f‖
    ((1+conjugateHolderSupConstant α)*‖f‖)
    (fun p => (abs_halfCylinderPoisson_le _ p).trans
      ((norm_fst_le f.val.2).trans (norm_snd_le f.val)))
    (mul_nonneg (by linarith [conjugateHolderSupConstant_nonneg hα0]) (norm_nonneg f))
    (halfCylinderPoissonFirst_joint_metric hα0 f)

@[simp] theorem halfCylinderPoissonFirstHolderSource_values {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    values (halfCylinderPoissonFirstHolderSource hα0 hα1 f) p = halfCylinderPoisson f.val.2.1 p := rfl

theorem norm_halfCylinderPoissonFirstHolderSource_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    ‖halfCylinderPoissonFirstHolderSource hα0 hα1 f‖ ≤ poissonFirstJointHolderConstant α * ‖f‖ := by
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _ (norm_nonneg f) _ _ _).trans_eq
  unfold poissonFirstJointHolderConstant
  exact (max_mul_of_nonneg _ _ (norm_nonneg f)).symm

def halfCylinderPoissonRadialHolderSource {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  boundedLipschitzHolderSource hα1 (halfCylinderPoissonJetRadial f)
    ((conjugateHolderSupConstant α * firstHolderProjectionConstant α)*‖f‖)
    ((1+conjugateHolderSupConstant α)*‖f‖)
    (abs_halfCylinderPoissonJetRadial_le hα0 hα1 f)
    (mul_nonneg (by linarith [conjugateHolderSupConstant_nonneg hα0]) (norm_nonneg f))
    (halfCylinderPoissonJetRadial_joint_metric hα0 f)

@[simp] theorem halfCylinderPoissonRadialHolderSource_values {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α)
    (p : Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :
    values (halfCylinderPoissonRadialHolderSource hα0 hα1 f) p = halfCylinderPoissonJetRadial f p := rfl

theorem norm_halfCylinderPoissonRadialHolderSource_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) :
    ‖halfCylinderPoissonRadialHolderSource hα0 hα1 f‖ ≤ poissonRadialJointHolderConstant α * ‖f‖ := by
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _
    (mul_nonneg (mul_nonneg (conjugateHolderSupConstant_nonneg hα0)
      (firstHolderProjectionConstant_nonneg α)) (norm_nonneg f)) _ _ _).trans_eq
  unfold poissonRadialJointHolderConstant
  rw [← mul_assoc, ← max_mul_of_nonneg _ _ (norm_nonneg f)]

def halfCylinderPoissonFirstHolderLinear {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    CircleC2Jet α →ₗ[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α where
  toFun := halfCylinderPoissonFirstHolderSource hα0 hα1
  map_add' := by
    intro f g
    apply source_ext
    intro p
    change circlePoissonFamily (Real.exp (-p.1.val)) (f.val.2.1+g.val.2.1) p.2 = _
    rw [map_add]
    rfl
  map_smul' := by
    intro c f
    apply source_ext
    intro p
    change circlePoissonFamily (Real.exp (-p.1.val)) (c • f.val.2.1) p.2 = _
    rw [map_smul]
    rfl

def halfCylinderPoissonFirstHolderCLM {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    CircleC2Jet α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  (halfCylinderPoissonFirstHolderLinear hα0 hα1).mkContinuous (poissonFirstJointHolderConstant α)
    (norm_halfCylinderPoissonFirstHolderSource_le hα0 hα1)

def halfCylinderPoissonRadialHolderLinear {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    CircleC2Jet α →ₗ[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α where
  toFun := halfCylinderPoissonRadialHolderSource hα0 hα1
  map_add' := by
    intro f g
    apply source_ext
    intro p
    change halfCylinderPoissonJetRadial (f+g) p =
      halfCylinderPoissonJetRadial f p + halfCylinderPoissonJetRadial g p
    rw [show p = (p.1,p.2) from rfl]
    simp only [halfCylinderPoissonJetRadial_eq_conjugate_closed hα0 hα1]
    change -circleConjugatePoissonRadiusCLM hα0 ⟨Real.exp (-p.1.val), Real.exp_pos _⟩
      (circleC2FirstHolderCLM hα1 (f+g)) p.2 =
      -circleConjugatePoissonRadiusCLM hα0 ⟨Real.exp (-p.1.val), Real.exp_pos _⟩
        (circleC2FirstHolderCLM hα1 f) p.2 +
      -circleConjugatePoissonRadiusCLM hα0 ⟨Real.exp (-p.1.val), Real.exp_pos _⟩
        (circleC2FirstHolderCLM hα1 g) p.2
    rw [map_add, map_add]
    simp only [ContinuousMap.add_apply, neg_add]
  map_smul' := by
    intro c f
    apply source_ext
    intro p
    change halfCylinderPoissonJetRadial (c • f) p = c * halfCylinderPoissonJetRadial f p
    rw [show p = (p.1,p.2) from rfl]
    simp only [halfCylinderPoissonJetRadial_eq_conjugate_closed hα0 hα1]
    change -circleConjugatePoissonRadiusCLM hα0 ⟨Real.exp (-p.1.val), Real.exp_pos _⟩
      (circleC2FirstHolderCLM hα1 (c • f)) p.2 =
      c * (-circleConjugatePoissonRadiusCLM hα0 ⟨Real.exp (-p.1.val), Real.exp_pos _⟩
        (circleC2FirstHolderCLM hα1 f) p.2)
    rw [map_smul, map_smul]
    change -(c * _) = c * (-_)
    ring

def halfCylinderPoissonRadialHolderCLM {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    CircleC2Jet α →L[ℝ] Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α :=
  (halfCylinderPoissonRadialHolderLinear hα0 hα1).mkContinuous (poissonRadialJointHolderConstant α)
    (norm_halfCylinderPoissonRadialHolderSource_le hα0 hα1)


end Steklov.Realization.Analytic.Holder
