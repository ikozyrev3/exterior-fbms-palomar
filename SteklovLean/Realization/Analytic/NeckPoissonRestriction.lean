module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonC2Holder
public import SteklovLean.Realization.Analytic.Holder.IsometricPullback
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJet

@[expose] public section

/-! # Actual Poisson jets restricted isometrically to the finite cylinder -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_b9c7c1cb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckLeftPoissonPoint (S : ℝ) (p : AngularCylinder S) : Ici (0 : ℝ) × AddCircle (2 * Real.pi) :=
  (⟨S+p.1.val, by have h := p.1.property.1; change 0 ≤ S+p.1.val; linarith⟩,p.2)

theorem neckLeftPoissonPoint_isometry (S : ℝ) : Isometry (neckLeftPoissonPoint S) := by
  apply Isometry.of_dist_eq
  intro p q
  change max |(S+p.1.val)-(S+q.1.val)| (dist p.2 q.2) = max |p.1.val-q.1.val| (dist p.2 q.2)
  rw [show (S+p.1.val)-(S+q.1.val) = p.1.val-q.1.val by ring]

def neckLeftPoissonMap (S : ℝ) : C(AngularCylinder S, Ici (0 : ℝ) × AddCircle (2 * Real.pi)) :=
  ⟨neckLeftPoissonPoint S,(neckLeftPoissonPoint_isometry S).continuous⟩

def neckPoissonSourcePullbackCLM (S : ℝ) (α : ℝ≥0) :
    Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α →L[ℝ] Source (AngularCylinder S) α :=
  isometricPullbackCLM α (neckLeftPoissonMap S) (neckLeftPoissonPoint_isometry S)

@[simp] theorem neckPoissonSourcePullbackCLM_values (S : ℝ) (α : ℝ≥0)
    (q : Source (Ici (0 : ℝ) × AddCircle (2 * Real.pi)) α) (p : AngularCylinder S) :
    values (neckPoissonSourcePullbackCLM S α q) p = values q (neckLeftPoissonPoint S p) := rfl

def neckPoissonJetPullbackCLM (S : ℝ) (α : ℝ≥0) :
    ClosedPoissonC2HolderAmbient α →L[ℝ] NeckC2HolderAmbient S α :=
  let P := neckPoissonSourcePullbackCLM S α
  P.prodMap (P.prodMap (P.prodMap (P.prodMap (P.prodMap P))))

@[simp] theorem neckPoissonJetPullbackCLM_apply (S : ℝ) (α : ℝ≥0) (U : ClosedPoissonC2HolderAmbient α) :
    neckPoissonJetPullbackCLM S α U =
      (neckPoissonSourcePullbackCLM S α U.1,(neckPoissonSourcePullbackCLM S α U.2.1,
      (neckPoissonSourcePullbackCLM S α U.2.2.1,(neckPoissonSourcePullbackCLM S α U.2.2.2.1,
      (neckPoissonSourcePullbackCLM S α U.2.2.2.2.1,neckPoissonSourcePullbackCLM S α U.2.2.2.2.2))))) := rfl

theorem norm_neckPoissonJetPullbackCLM_apply_le (S : ℝ) (α : ℝ≥0) (U : ClosedPoissonC2HolderAmbient α) :
    ‖neckPoissonJetPullbackCLM S α U‖ ≤ ‖U‖ := by
  simp only [neckPoissonJetPullbackCLM_apply, Prod.norm_def]
  exact max_le_max (norm_isometricPullbackSource_le (neckLeftPoissonMap S) (neckLeftPoissonPoint_isometry S) U.1)
    (max_le_max (norm_isometricPullbackSource_le (neckLeftPoissonMap S) (neckLeftPoissonPoint_isometry S) U.2.1)
    (max_le_max (norm_isometricPullbackSource_le (neckLeftPoissonMap S) (neckLeftPoissonPoint_isometry S) U.2.2.1)
    (max_le_max (norm_isometricPullbackSource_le (neckLeftPoissonMap S) (neckLeftPoissonPoint_isometry S) U.2.2.2.1)
    (max_le_max (norm_isometricPullbackSource_le (neckLeftPoissonMap S) (neckLeftPoissonPoint_isometry S) U.2.2.2.2.1) (norm_isometricPullbackSource_le (neckLeftPoissonMap S) (neckLeftPoissonPoint_isometry S) U.2.2.2.2.2)))))

def leftNeckPoissonAmbientCLM (S : ℝ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleC2Jet α →L[ℝ] NeckC2HolderAmbient S α :=
  (neckPoissonJetPullbackCLM S α).comp (poissonC2HolderCLM hα0 hα1)

theorem norm_leftNeckPoissonAmbientCLM_le (S : ℝ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖leftNeckPoissonAmbientCLM S hα0 hα1‖ ≤ poissonC2HolderConstant α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg (poissonC2HolderCLM hα0 hα1)).trans (norm_poissonC2HolderCLM_le hα0 hα1))
  intro f
  exact (norm_neckPoissonJetPullbackCLM_apply_le S α _).trans
    (((poissonC2HolderCLM hα0 hα1).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_poissonC2HolderCLM_le hα0 hα1) (norm_nonneg f)))

theorem leftNeckPoissonAmbientCLM_values (S : ℝ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f : CircleC2Jet α) (p : AngularCylinder S) :
    let U := leftNeckPoissonAmbientCLM S hα0 hα1 f
    let q := neckLeftPoissonPoint S p
    values U.1 p = halfCylinderPoisson f.val.1 q ∧
    values U.2.1 p = halfCylinderPoissonJetRadial f q ∧
    values U.2.2.1 p = halfCylinderPoisson f.val.2.1 q ∧
    values U.2.2.2.1 p = halfCylinderPoissonJetSecondRadial f q ∧
    values U.2.2.2.2.1 p = halfCylinderPoissonJetMixed hα0 f q ∧
    values U.2.2.2.2.2 p = halfCylinderPoisson (sourceToContinuousCLM α f.val.2.2) q :=
  poissonC2HolderCLM_values hα0 hα1 f (neckLeftPoissonPoint S p)

end Steklov.Realization.Analytic.Neck
