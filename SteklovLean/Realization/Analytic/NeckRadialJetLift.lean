module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.FrequencyHolderBound
public import SteklovLean.Realization.Analytic.Holder.IntervalJet
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! Bounded genuine lifting of an arbitrary compatible interval jet to the cylinder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_aede7fdf_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckRadialSource {S : ℝ} {α : ℝ≥0} (q : Source (Icc (-S) S) α) :
    Source (AngularCylinder S) α :=
  ofBounded ((values q).compContinuous ⟨Prod.fst, continuous_fst⟩) ‖q‖ (fun p r => by
    apply (values_holder_bound q p.1 r.1).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (le_max_left _ _) α.coe_nonneg) (norm_nonneg q))

@[simp] theorem neckRadialSource_values {S : ℝ} {α : ℝ≥0}
    (q : Source (Icc (-S) S) α) (p : AngularCylinder S) :
    values (neckRadialSource q) p = values q p.1 := rfl

theorem norm_neckRadialSource_le {S : ℝ} {α : ℝ≥0} (q : Source (Icc (-S) S) α) :
    ‖neckRadialSource q‖ ≤ ‖q‖ := by
  apply (norm_ofBounded_le _ (norm_nonneg q) _).trans
  apply max_le
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
      (fun p => abs_values_le_norm q p.1)
  · exact le_refl _

theorem intervalJet_coordinate_lipschitz {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0}
    (f : IntervalJet hab α) (first : Bool) (x y : Icc a b) :
    |(if first then f.val.2.1 x else f.val.1 x) -
      (if first then f.val.2.1 y else f.val.1 y)| ≤ ‖f‖ * dist x y := by
  have h0 : ‖f.val.2.1‖ ≤ ‖f‖ := (norm_fst_le f.val.2).trans (norm_snd_le f.val)
  have h1 : ‖values f.val.2.2‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
      (abs_values_le_norm f.val.2.2 x).trans
        ((norm_snd_le f.val.2).trans (norm_snd_le f.val))
  cases first
  · simp only [Bool.false_eq_true,ite_false]
    rw [(f.property y x).1]
    have h := norm_intervalIntegralLinear_le hab y.val x.val f.val.2.1
    change |intervalIntegralLinear hab y.val x.val f.val.2.1| ≤ _
    rw [Real.norm_eq_abs] at h
    exact h.trans (by simpa only [Subtype.dist_eq,Real.dist_eq,mul_comm] using
      mul_le_mul_of_nonneg_left h0 (abs_nonneg (x.val-y.val)))
  · simp only [ite_true]
    rw [(f.property y x).2]
    have h := norm_intervalIntegralLinear_le hab y.val x.val (values f.val.2.2)
    change |intervalIntegralLinear hab y.val x.val (values f.val.2.2)| ≤ _
    rw [Real.norm_eq_abs] at h
    exact h.trans (by simpa only [Subtype.dist_eq,Real.dist_eq,mul_comm] using
      mul_le_mul_of_nonneg_left h1 (abs_nonneg (x.val-y.val)))

def intervalJetLowerSource {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet hab α) (first : Bool) : Source (Icc a b) α :=
  frequencyHolderSource hα1
    (⟨fun x => if first then f.val.2.1 x else f.val.1 x,
      by cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true]
         · exact f.val.1.continuous
         · exact f.val.2.1.continuous⟩)
    ‖f‖ 1 (norm_nonneg f) (by norm_num)
    (fun x => by
      cases first
      · exact (f.val.1.norm_coe_le_norm x).trans (norm_fst_le f.val)
      · exact (f.val.2.1.norm_coe_le_norm x).trans ((norm_fst_le f.val.2).trans (norm_snd_le f.val)))
    (fun x y => by simpa only [mul_one,ContinuousMap.coe_mk] using! intervalJet_coordinate_lipschitz f first x y)

@[simp] theorem intervalJetLowerSource_values {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet hab α) (first : Bool) (x : Icc a b) :
    values (intervalJetLowerSource hα1 f first) x = if first then f.val.2.1 x else f.val.1 x := rfl

theorem norm_intervalJetLowerSource_le {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet hab α) (first : Bool) :
    ‖intervalJetLowerSource hα1 f first‖ ≤ 2 * ‖f‖ := by
  exact (norm_frequencyHolderSource_le hα1 _ _ _ _ (by norm_num) _ _).trans_eq
    (by rw [Real.one_rpow,mul_one])

end Steklov.Realization.Analytic.Neck
