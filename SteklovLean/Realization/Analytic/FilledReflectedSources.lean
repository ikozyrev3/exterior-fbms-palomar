module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.HolderBoundContinuity
public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback

@[expose] public section

/-! Even and zero-trace odd Holder reflection on the actual doubled cylinder.
The odd quotient estimate includes pairs on opposite sides of the seam. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

abbrev FilledDoubledCylinder := ℝ × AddCircle (2*Real.pi)

def filledCylinderFold (a : ℝ) : C(FilledDoubledCylinder,FilledCylinder a) :=
  ⟨fun p : FilledDoubledCylinder =>
    (⟨a+|p.1-a|,(show a ≤ a+|p.1-a| from le_add_of_nonneg_right (abs_nonneg _))⟩,p.2), by fun_prop⟩

theorem filledCylinderFold_lipschitz (a : ℝ) : LipschitzWith 1 (filledCylinderFold a) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change max |(a+|p.1-a|)-(a+|q.1-a|)| (dist p.2 q.2) ≤
    (1 : ℝ)*max |p.1-q.1| (dist p.2 q.2)
  rw [one_mul]
  apply max_le_max _ le_rfl
  calc
    |(a+|p.1-a|)-(a+|q.1-a|)| = |(|p.1-a| - |q.1-a|)| := by congr 1; ring
    _ ≤ |(p.1-a)-(q.1-a)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |p.1-q.1| := by congr 1; ring

def filledEvenReflectedSource {a : ℝ} {α : ℝ≥0} (f : FilledCylinderSource a α) :
    Source FilledDoubledCylinder α :=
  nonexpandingSourcePullback (filledCylinderFold a) (filledCylinderFold_lipschitz a) f

@[simp] theorem filledEvenReflectedSource_values {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (p : FilledDoubledCylinder) :
    values (filledEvenReflectedSource f) p = values f (filledCylinderFold a p) := rfl

theorem norm_filledEvenReflectedSource_le {a : ℝ} {α : ℝ≥0} (f : FilledCylinderSource a α) :
    ‖filledEvenReflectedSource f‖ ≤ ‖f‖ :=
  norm_nonexpandingSourcePullback_le _ _ f

def filledOddReflectedValue {a : ℝ} {α : ℝ≥0} (f : FilledCylinderSource a α)
    (p : FilledDoubledCylinder) : ℝ :=
  if a ≤ p.1 then values f (filledCylinderFold a p) else -values f (filledCylinderFold a p)

theorem abs_filledOddReflectedValue_le {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (p : FilledDoubledCylinder) :
    |filledOddReflectedValue f p| ≤ ‖f‖ := by
  unfold filledOddReflectedValue
  split <;> simpa only [abs_neg] using abs_values_le_norm f (filledCylinderFold a p)

theorem filledCylinderFold_values_holder_bound {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (p q : FilledDoubledCylinder) :
    |values f (filledCylinderFold a p)-values f (filledCylinderFold a q)| ≤
      ‖f‖*dist p q^(α : ℝ) := by
  apply (values_holder_bound f _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
  apply Real.rpow_le_rpow dist_nonneg _ α.property
  simpa only [NNReal.coe_one,one_mul] using (filledCylinderFold_lipschitz a).dist_le_mul p q

theorem filledCylinderFold_zero_trace_bound {a D : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α)
    (hz : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (p : FilledDoubledCylinder) (hp : |p.1-a| ≤ D) :
    |values f (filledCylinderFold a p)| ≤ ‖f‖*D^(α : ℝ) := by
  let b : FilledCylinder a := (⟨a, (show a ≤ a from le_rfl)⟩,p.2)
  have hd : dist (filledCylinderFold a p) b = |p.1-a| := by
    change max |a+|p.1-a|-a| (dist p.2 p.2) = |p.1-a|
    simp only [add_sub_cancel_left,abs_abs,dist_self]
    exact max_eq_left (abs_nonneg (p.1-a))
  have he := values_holder_bound f (filledCylinderFold a p) b
  have hb : values f b=0 := hz p.2
  rw [hb,sub_zero,hd] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hp α.property) (norm_nonneg f))

theorem filledOddReflectedValue_cross_holder {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α)
    (hz : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (p q : FilledDoubledCylinder) (hp : a ≤ p.1) (hq : q.1 < a) :
    |filledOddReflectedValue f p-filledOddReflectedValue f q| ≤ (2*‖f‖)*dist p q^(α : ℝ) := by
  have hd : |p.1-q.1| ≤ dist p q := le_max_left _ _
  have hp' : |p.1-a| ≤ dist p q := by
    apply le_trans _ hd
    rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (by linarith : 0 ≤ p.1-q.1)]
    linarith
  have hq' : |q.1-a| ≤ dist p q := by
    apply le_trans _ hd
    rw [abs_of_neg (sub_neg.mpr hq),abs_of_nonneg (by linarith : 0 ≤ p.1-q.1)]
    linarith
  have h1 := filledCylinderFold_zero_trace_bound f hz p hp'
  have h2 := filledCylinderFold_zero_trace_bound f hz q hq'
  simp only [filledOddReflectedValue,if_pos hp,if_neg (not_le.mpr hq),sub_neg_eq_add]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem filledOddReflectedValue_holder_bound {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α)
    (hz : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (p q : FilledDoubledCylinder) :
    |filledOddReflectedValue f p-filledOddReflectedValue f q| ≤ (2*‖f‖)*dist p q^(α : ℝ) := by
  have he := filledCylinderFold_values_holder_bound f p q
  have he' : |values f (filledCylinderFold a p)-values f (filledCylinderFold a q)| ≤
      (2*‖f‖)*dist p q^(α : ℝ) := he.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg f]) (by positivity))
  by_cases hp : a ≤ p.1 <;> by_cases hq : a ≤ q.1
  · simpa only [filledOddReflectedValue,if_pos hp,if_pos hq] using he'
  · exact filledOddReflectedValue_cross_holder f hz p q hp (lt_of_not_ge hq)
  · simpa only [abs_sub_comm,dist_comm] using
      filledOddReflectedValue_cross_holder f hz q p hq (lt_of_not_ge hp)
  · simpa only [filledOddReflectedValue,if_neg hp,if_neg hq,neg_sub_neg,abs_sub_comm] using he'

def filledOddReflectedSource {a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (f : FilledCylinderSource a α)
    (hz : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0) :
    Source FilledDoubledCylinder α :=
  ofBounded (boundedLipschitzBCF
    ⟨filledOddReflectedValue f,continuous_of_abs_sub_le_rpow hα (by positivity)
      (filledOddReflectedValue_holder_bound f hz)⟩ ‖f‖ (abs_filledOddReflectedValue_le f))
    (2*‖f‖) (filledOddReflectedValue_holder_bound f hz)

@[simp] theorem filledOddReflectedSource_values {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (f : FilledCylinderSource a α)
    (hz : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0) (p : FilledDoubledCylinder) :
    values (filledOddReflectedSource hα f hz) p = filledOddReflectedValue f p := rfl

theorem norm_filledOddReflectedSource_le {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (f : FilledCylinderSource a α)
    (hz : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0) :
    ‖filledOddReflectedSource hα f hz‖ ≤ 2*‖f‖ := by
  apply (norm_ofBounded_le _ (by positivity) _).trans
  apply max_le
  · exact ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
      (abs_filledOddReflectedValue_le f)).trans (by nlinarith [norm_nonneg f])
  · exact le_rfl

end Steklov.Realization.Analytic
