module

public import SteklovLean.Realization.Analytic.NeckCylinderProfileModeHolder
public import SteklovLean.Realization.Analytic.NeckFirstEndProfileBounds

@[expose] public section

/-! # Actual first-harmonic profile coordinates in the joint neck Holder norm -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_349479aa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_firstCylinderProfileMode_le {S M : ℝ} (hM : 0 ≤ M) (sine : Bool) (F : C(ℝ,ℝ))
    (hF : ∀ t : Set.Icc (-S) S, |F t.val| ≤ M) (p : AngularCylinder S) :
    |cylinderProfileMode S 1 sine F p| ≤ 3*M := by
  change |F p.1.val*realAngularMode (2 * Real.pi) sine ((1 : ℕ) : ℤ) p.2| ≤ _
  norm_num only [Nat.cast_one]
  rw [abs_mul]
  have h := mul_le_mul (hF p.1) (abs_realAngularMode_le_one sine 1 p.2) (abs_nonneg _) hM
  linarith

theorem firstCylinderProfileMode_lipschitz {S M : ℝ} (hM : 0 ≤ M) (sine : Bool) (F : C(ℝ,ℝ))
    (hF : ∀ t : Set.Icc (-S) S, |F t.val| ≤ M)
    (hL : ∀ s t : Set.Icc (-S) S, |F t.val-F s.val| ≤ M*|t.val-s.val|)
    (p q : AngularCylinder S) :
    |cylinderProfileMode S 1 sine F p-cylinderProfileMode S 1 sine F q| ≤ 3*M*dist p q := by
  have ht := hL q.1 p.1
  have ha := realAngularMode_nat_holder sine 1 (1 : ℝ≥0) (by norm_num) p.2 q.2
  norm_num only [Nat.cast_one,NNReal.coe_one,Real.rpow_one,one_mul] at ha
  have hT : |p.1.val-q.1.val| ≤ dist p q := by
    change dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_left _ _
  have hA : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have he : F p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2 - F q.1.val*realAngularMode (2 * Real.pi) sine 1 q.2 =
      (F p.1.val-F q.1.val)*realAngularMode (2 * Real.pi) sine 1 p.2 +
      F q.1.val*(realAngularMode (2 * Real.pi) sine 1 p.2-realAngularMode (2 * Real.pi) sine 1 q.2) := by ring
  change |F p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2-F q.1.val*realAngularMode (2 * Real.pi) sine 1 q.2| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul ht (abs_realAngularMode_le_one sine 1 p.2) (abs_nonneg _) (mul_nonneg hM (abs_nonneg _))
  have h2 := mul_le_mul (hF q.1) ha (abs_nonneg _) hM
  have ht' := mul_le_mul_of_nonneg_left hT hM
  have ha' := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*M by positivity)
  nlinarith

def firstCylinderProfileModeSource {S M : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (hM : 0 ≤ M) (sine : Bool) (F : C(ℝ,ℝ))
    (hF : ∀ t : Set.Icc (-S) S, |F t.val| ≤ M)
    (hL : ∀ s t : Set.Icc (-S) S, |F t.val-F s.val| ≤ M*|t.val-s.val|) : Source (AngularCylinder S) α :=
  frequencyHolderSource hα1 (cylinderProfileMode S 1 sine F) (3*M) 1 (by positivity) (by norm_num)
    (abs_firstCylinderProfileMode_le hM sine F hF)
    (by simpa only [mul_one] using firstCylinderProfileMode_lipschitz hM sine F hF hL)

theorem norm_firstCylinderProfileModeSource_le {S M : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (hM : 0 ≤ M) (sine : Bool) (F : C(ℝ,ℝ))
    (hF : ∀ t : Set.Icc (-S) S, |F t.val| ≤ M)
    (hL : ∀ s t : Set.Icc (-S) S, |F t.val-F s.val| ≤ M*|t.val-s.val|) :
    ‖firstCylinderProfileModeSource hα1 hM sine F hF hL‖ ≤ 6*M := by
  simpa only [Real.one_rpow,mul_one,show (2 : ℝ)* (3*M) = 6*M by ring] using!
    norm_frequencyHolderSource_le hα1 (cylinderProfileMode S 1 sine F) (3*M) 1 (by positivity) (by norm_num)
      (abs_firstCylinderProfileMode_le hM sine F hF)
      (by simpa only [mul_one] using firstCylinderProfileMode_lipschitz hM sine F hF hL)

def firstEndRadialProfileSource (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) (j : Fin 3) : Source (AngularCylinder S) α :=
  firstCylinderProfileModeSource hα1 (mul_nonneg (firstEndC3UniformConstant_nonneg χ) (by positivity))
    sine (firstEndRadialProfile χ S a b j) (abs_firstEndRadialProfile_le χ hS a b j)
    (firstEndRadialProfile_lipschitz χ hS a b j)


theorem norm_firstEndRadialProfileSource_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (sine : Bool) (j : Fin 3) :
    ‖firstEndRadialProfileSource χ hS hα1 a b sine j‖ ≤ 6*firstEndC3UniformConstant χ*(|a|+|b|) := by
  exact (norm_firstCylinderProfileModeSource_le hα1 _ sine _ _ _).trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
