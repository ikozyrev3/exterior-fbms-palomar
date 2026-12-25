module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.IsometricPullback
public import SteklovLean.Realization.Analytic.NeckC2HolderJetDerivatives
public import SteklovLean.Realization.Analytic.NeckHomogeneousBoundarySeries

@[expose] public section

/-! # Genuine C¹,alpha outward normal traces of compatible finite-neck jets -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_e4a77c74_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckCircleInclusion (S : ℝ) (t : Icc (-S) S) :
    C(AddCircle (2 * Real.pi),AngularCylinder S) :=
  ⟨fun θ => (t,θ),continuous_const.prodMk continuous_id⟩

theorem neckCircleInclusion_isometry (S : ℝ) (t : Icc (-S) S) :
    Isometry (neckCircleInclusion S t) := by
  apply isometry_iff_dist_eq.mpr
  intro θ φ
  change max (dist t t) (dist θ φ) = dist θ φ
  simp

def neckCircleRestrictionCLM (S : ℝ) (α : ℝ≥0) (t : Icc (-S) S) :
    Source (AngularCylinder S) α →L[ℝ] Source (AddCircle (2 * Real.pi)) α :=
  isometricPullbackCLM α (neckCircleInclusion S t) (neckCircleInclusion_isometry S t)

theorem norm_neckCircleRestrictionCLM_apply_le (S : ℝ) (α : ℝ≥0)
    (t : Icc (-S) S) (q : Source (AngularCylinder S) α) :
    ‖neckCircleRestrictionCLM S α t q‖ ≤ ‖q‖ :=
  norm_isometricPullbackSource_le (neckCircleInclusion S t) (neckCircleInclusion_isometry S t) q

def neckC2RadialTraceCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S) :
    NeckC2HolderJet hS α →L[ℝ] CircleC1Jet α :=
  let R := neckCircleRestrictionCLM S α t
  let i := (neckC2JetSubmodule hS α).subtypeL
  let A := (R.comp ((neckC2CoordinateCLM S α 1).comp i)).prod
    (R.comp ((neckC2CoordinateCLM S α 4).comp i))
  A.codRestrict (circleC1JetSubmodule α) (fun U => by
    apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
    intro θ
    exact neckC2HolderJet_radial_first_angular_hasDerivAt U t θ)

theorem neckC2RadialTraceCLM_value {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (t : Icc (-S) S) (U : NeckC2HolderJet hS α) (θ : AddCircle (2 * Real.pi)) :
    values (neckC2RadialTraceCLM hS α t U).val.1 θ = values U.val.2.1 (t,θ) := rfl

theorem norm_neckC2RadialTraceCLM_apply_le {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (t : Icc (-S) S) (U : NeckC2HolderJet hS α) :
    ‖neckC2RadialTraceCLM hS α t U‖ ≤ ‖U‖ := by
  change max ‖neckCircleRestrictionCLM S α t (neckC2CoordinateCLM S α 1 U.val)‖
    ‖neckCircleRestrictionCLM S α t (neckC2CoordinateCLM S α 4 U.val)‖ ≤ ‖U‖
  exact max_le
    ((norm_neckCircleRestrictionCLM_apply_le S α t _).trans (norm_neckC2CoordinateLinear_le S α 1 U.val))
    ((norm_neckCircleRestrictionCLM_apply_le S α t _).trans (norm_neckC2CoordinateLinear_le S α 4 U.val))


def neckC2NormalTraceCLM {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (right : Bool) :
    NeckC2HolderJet hS.le α →L[ℝ] CircleC1Jet α :=
  if right then neckC2RadialTraceCLM hS.le α (cylinderEndpoint hS right)
  else -neckC2RadialTraceCLM hS.le α (cylinderEndpoint hS right)

theorem norm_neckC2NormalTraceCLM_apply_le {S : ℝ} (hS : 0 < S) (α : ℝ≥0)
    (right : Bool) (U : NeckC2HolderJet hS.le α) :
    ‖neckC2NormalTraceCLM hS α right U‖ ≤ ‖U‖ := by
  cases right <;> simpa only [neckC2NormalTraceCLM,Bool.false_eq_true,ite_false,ite_true,
    neg_apply,norm_neg] using
    norm_neckC2RadialTraceCLM_apply_le hS.le α (cylinderEndpoint hS _) U

theorem neckC2NormalTraceCLM_derivWithin {S : ℝ} (hS : 0 < S) (α : ℝ≥0)
    (right : Bool) (U : NeckC2HolderJet hS.le α) (θ : AddCircle (2 * Real.pi)) :
    values (neckC2NormalTraceCLM hS α right U).val.1 θ =
      (if right then 1 else -1) * derivWithin (neckRadialExtension hS.le U.val.1 θ)
        (Icc (-S) S) (cylinderEndpoint hS right).val := by
  rw [neckC2HolderJet_radial_derivWithin hS U]
  cases right <;> simp only [neckC2NormalTraceCLM,Bool.false_eq_true,ite_false,ite_true,
    neg_apply,one_mul,neg_one_mul]
  · rfl
  · rfl

end Steklov.Realization.Analytic.Neck
