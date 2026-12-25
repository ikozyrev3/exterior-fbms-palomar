module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledCutoffLocalization
public import SteklovLean.Realization.Analytic.HoleDyadicPoissonCoordinates

@[expose] public section

/-! Genuine fixed radial cutoff derivatives on joint dyadic annuli. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_41695c8f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeDyadicCutoffField (s : ℝ) (n : ℕ) : C(HoleDyadicCylinder,ℝ) :=
  ⟨fun p => filledRadialCutoffDerivative n (s*p.1.val),
    (filledRadialCutoffDerivative_continuous n).comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))⟩

theorem holeDyadicCutoffField_lipschitz {s : ℝ} (hs : 0≤s) (n : ℕ) (p q : HoleDyadicCylinder) :
    |holeDyadicCutoffField s n p-holeDyadicCutoffField s n q|≤
      (s*filledRadialCutoffBound (n+1))*dist p q := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x∈(univ : Set ℝ)) =>
      ((filledRadialCutoffDerivative_hasDerivAt n (s*x)).comp x
        ((hasDerivAt_id x).const_mul s)).hasDerivWithinAt)
    (fun x _ => (show ‖filledRadialCutoffDerivative (n+1) (s*x)*(s*1)‖≤s*filledRadialCutoffBound (n+1) by
      rw [mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs]
      nlinarith only [mul_le_mul_of_nonneg_right (abs_filledRadialCutoffDerivative_le (n+1) (s*x)) hs]))
    convex_univ (mem_univ q.1.val) (mem_univ p.1.val)
  apply (show |holeDyadicCutoffField s n p-holeDyadicCutoffField s n q|≤
      (s*filledRadialCutoffBound (n+1))*|p.1.val-q.1.val| by
    simpa only [Real.norm_eq_abs,holeDyadicCutoffField,ContinuousMap.coe_mk,Function.comp_def] using h).trans
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hs (filledRadialCutoffBound_nonneg _))

def holeDyadicCutoffSource {s : ℝ} (hs : 0≤s) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (n : ℕ) :
    Source HoleDyadicCylinder α :=
  boundedLipschitzHolderSource hα1 (holeDyadicCutoffField s n)
    (filledRadialCutoffBound n) (s*filledRadialCutoffBound (n+1))
    (fun p => abs_filledRadialCutoffDerivative_le n (s*p.1.val))
    (mul_nonneg hs (filledRadialCutoffBound_nonneg _)) (holeDyadicCutoffField_lipschitz hs n)

theorem holeDyadicCutoffSource_values {s : ℝ} (hs : 0≤s) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (n : ℕ) (p : HoleDyadicCylinder) :
    values (holeDyadicCutoffSource hs hα1 n) p=filledRadialCutoffDerivative n (s*p.1.val) := rfl

def holeDyadicCutoffConstant (n : ℕ) : ℝ :=
  2*filledRadialCutoffBound n+2*filledRadialCutoffBound (n+1)

theorem holeDyadicCutoffConstant_nonneg (n : ℕ) : 0≤holeDyadicCutoffConstant n := by
  unfold holeDyadicCutoffConstant
  linarith [filledRadialCutoffBound_nonneg n,filledRadialCutoffBound_nonneg (n+1)]

theorem norm_holeDyadicCutoffSource_le {s : ℝ} (hs : 0≤s) (hs2 : s≤2)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (n : ℕ) :
    ‖holeDyadicCutoffSource hs hα1 n‖≤holeDyadicCutoffConstant n := by
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _ (filledRadialCutoffBound_nonneg _) _
    (mul_nonneg hs (filledRadialCutoffBound_nonneg _)) _).trans
  unfold holeDyadicCutoffConstant
  apply max_le
  · linarith [filledRadialCutoffBound_nonneg (n+1)]
  · nlinarith [filledRadialCutoffBound_nonneg n,filledRadialCutoffBound_nonneg (n+1)]

theorem holeDyadicCutoffSource_zero_inside {s : ℝ} (hs : 0≤s) (hs1 : 2*s<1)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (n : ℕ) (hn : 0<n) :
    holeDyadicCutoffSource hs hα1 n=0 := by
  apply source_ext
  intro p
  rw [holeDyadicCutoffSource_values]
  change filledRadialCutoffDerivative n (s*p.1.val)=0
  apply filledRadialCutoffDerivative_zero_inside _ n hn
  rw [abs_of_nonneg (mul_nonneg hs (by linarith [p.1.property.1]))]
  nlinarith [p.1.property.2]

theorem holeDyadicCutoffSource_zero_outside {s : ℝ} (hs : 0≤s) (hs2 : 2<s)
    {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (n : ℕ) :
    holeDyadicCutoffSource hs hα1 n=0 := by
  apply source_ext
  intro p
  rw [holeDyadicCutoffSource_values]
  change filledRadialCutoffDerivative n (s*p.1.val)=0
  apply filledRadialCutoffDerivative_zero_outside _ n
  rw [abs_of_nonneg (mul_nonneg hs (by linarith [p.1.property.1]))]
  nlinarith [p.1.property.1]

end Steklov.Realization.Analytic
