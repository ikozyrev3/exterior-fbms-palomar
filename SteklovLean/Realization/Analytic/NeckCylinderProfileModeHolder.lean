module

public import SteklovLean.Realization.Analytic.Holder.FrequencyHolderBound
public import SteklovLean.Realization.Analytic.Holder.HigherCircleHolder
public import SteklovLean.Realization.Analytic.NeckAngularC0
public import SteklovLean.Realization.Analytic.NeckFiniteDirichletError

@[expose] public section

/-! # Frequency-explicit joint Hölder lifting of an actual radial profile times a circle mode -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_9182fe89_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def cylinderProfileMode (S : ℝ) (n : ℕ) (sine : Bool) (F : C(ℝ, ℝ)) : C(AngularCylinder S, ℝ) :=
  ⟨fun p => F p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2,
    (F.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_realAngularMode sine (n : ℤ)).comp continuous_snd)⟩

theorem abs_cylinderProfileMode_le {S : ℝ} (n : ℕ) (sine : Bool) (F : C(ℝ, ℝ))
    (hF : ∀ t : ℝ, t ≤ S → |F t| ≤ 4) (p : AngularCylinder S) :
    |cylinderProfileMode S n sine F p| ≤ 18 := by
  change |F p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2| ≤ _
  rw [abs_mul]
  have h := mul_le_mul (hF p.1.val p.1.property.2)
    (abs_realAngularMode_le_one sine (n : ℤ) p.2) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  nlinarith

theorem cylinderProfileMode_lipschitz {S : ℝ} (n : ℕ) (sine : Bool) (F : C(ℝ, ℝ))
    (hF : ∀ t : ℝ, t ≤ S → |F t| ≤ 4)
    (hL : ∀ s t : ℝ, s ≤ S → t ≤ S → |F t-F s| ≤ (10*(n : ℝ))*|t-s|)
    (p q : AngularCylinder S) :
    |cylinderProfileMode S n sine F p-cylinderProfileMode S n sine F q| ≤ 18*(n : ℝ)*dist p q := by
  have ht := hL q.1.val p.1.val q.1.property.2 p.1.property.2
  have ha := realAngularMode_nat_holder sine n (1 : ℝ≥0) (by norm_num) p.2 q.2
  norm_num only [NNReal.coe_one, Real.rpow_one] at ha
  have hdT : |p.1.val-q.1.val| ≤ dist p q := by
    change dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2)
    exact le_max_left _ _
  have hdA : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have hm := abs_realAngularMode_le_one sine (n : ℤ) p.2
  have hc := hF q.1.val q.1.property.2
  change |F p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 -
    F q.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) q.2| ≤ _
  have he : F p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 -
      F q.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) q.2 =
      (F p.1.val-F q.1.val)*realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 +
      F q.1.val*(realAngularMode (2 * Real.pi) sine (n : ℤ) p.2-realAngularMode (2 * Real.pi) sine (n : ℤ) q.2) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul ht hm (abs_nonneg _) (by positivity : 0 ≤ 10*(n : ℝ)*|p.1.val-q.1.val|)
  have h2 := mul_le_mul hc ha (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have hT := mul_le_mul_of_nonneg_left hdT (show 0 ≤ 10*(n : ℝ) by positivity)
  have hA := mul_le_mul_of_nonneg_left hdA (show 0 ≤ 8*(n : ℝ) by positivity)
  nlinarith

def cylinderProfileModeSource {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) (F : C(ℝ, ℝ))
    (hF : ∀ t : ℝ, t ≤ S → |F t| ≤ 4)
    (hL : ∀ s t : ℝ, s ≤ S → t ≤ S → |F t-F s| ≤ (10*(n : ℝ))*|t-s|) :
    Source (AngularCylinder S) α :=
  frequencyHolderSource hα1 (cylinderProfileMode S n sine F) 18 (n : ℝ) (by norm_num)
    (by exact_mod_cast (show 0 < n by omega)) (abs_cylinderProfileMode_le n sine F hF)
    (cylinderProfileMode_lipschitz n sine F hF hL)

@[simp] theorem cylinderProfileModeSource_values {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) (F : C(ℝ, ℝ))
    (hF : ∀ t : ℝ, t ≤ S → |F t| ≤ 4)
    (hL : ∀ s t : ℝ, s ≤ S → t ≤ S → |F t-F s| ≤ (10*(n : ℝ))*|t-s|) (p : AngularCylinder S) :
    values (cylinderProfileModeSource hα1 S hn sine F hF hL) p =
      F p.1.val * realAngularMode (2 * Real.pi) sine (n : ℤ) p.2 := rfl

theorem norm_cylinderProfileModeSource_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (S : ℝ) {n : ℕ} (hn : 2 ≤ n) (sine : Bool) (F : C(ℝ, ℝ))
    (hF : ∀ t : ℝ, t ≤ S → |F t| ≤ 4)
    (hL : ∀ s t : ℝ, s ≤ S → t ≤ S → |F t-F s| ≤ (10*(n : ℝ))*|t-s|) :
    ‖cylinderProfileModeSource hα1 S hn sine F hF hL‖ ≤ 36*(n : ℝ)^(α : ℝ) := by
  simpa only [show (2 : ℝ)*18 = 36 by norm_num] using!
    norm_frequencyHolderSource_le hα1 (cylinderProfileMode S n sine F) 18 (n : ℝ) (by norm_num)
      (by exact_mod_cast (show 1 ≤ n by omega)) (abs_cylinderProfileMode_le n sine F hF)
      (cylinderProfileMode_lipschitz n sine F hF hL)

end Steklov.Realization.Analytic.Neck
