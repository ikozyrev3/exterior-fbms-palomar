module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledConnectionSource
public import SteklovLean.Realization.Analytic.FilledDoublingAnnulusMetric
public import SteklovLean.Realization.Analytic.Holder.ClosedCylinderDerivativeLift
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! The actual tanh factor in the conormal multiplier derivative is a
uniformly bounded Holder source on the entire circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_7aee2fce_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem tanh_real_lipschitz (x y : ℝ) : |Real.tanh x-Real.tanh y|≤|x-y| := by
  have h := filledConnection_lipschitz
    ((⟨x,min_le_left x y⟩,0) : FilledCylinder (min x y))
    ((⟨y,min_le_right x y⟩,0) : FilledCylinder (min x y))
  simpa [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq] using h

section
variable {d R : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d))
    (hR : 0≤R) (hR1 : R≤1)
local notation "k" => filledDoublingScale d t.val

def filledConormalTanhContinuous : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => Real.tanh (t.val+R*circleCosine (2*Real.pi) 1 θ/k),by
    have hc := continuous_circleCosine (2*Real.pi) 1
    exact (show Continuous zeroField from continuous_iff_continuousAt.mpr
      (fun x => (hasDerivAt_zeroField x).continuousAt)).comp (by fun_prop)⟩

include hd0 hd hR hR1

theorem filledConormalTanh_lipschitz (θ φ : AddCircle (2*Real.pi)) :
    |filledConormalTanhContinuous (R := R) t θ-filledConormalTanhContinuous (R := R) t φ|≤2*dist θ φ := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hlo : 1/2≤k := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd t.property)
  have hκ : R/k≤2 := (div_le_iff₀ hk).mpr (by linarith)
  have hc := circle_lipschitz_of_derivative_bound (circleCosine (2*Real.pi) 1)
    (fun θ => -circleSine (2*Real.pi) 1 θ)
    (fun x => by simpa only [circleFirstCosine_real,circleFirstSine_real] using Real.hasDerivAt_cos x)
    (fun θ => by simpa only [abs_neg] using abs_circleSine_le_one (2*Real.pi) 1 θ) θ φ
  simp only [one_mul] at hc
  have he : (t.val+R*circleCosine (2*Real.pi) 1 θ/k)-
      (t.val+R*circleCosine (2*Real.pi) 1 φ/k)=
      (R/k)*(circleCosine (2*Real.pi) 1 θ-circleCosine (2*Real.pi) 1 φ) := by ring
  apply (tanh_real_lipschitz _ _).trans
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hR hk.le)]
  exact (mul_le_mul_of_nonneg_left hc (div_nonneg hR hk.le)).trans
    (mul_le_mul_of_nonneg_right hκ (dist_nonneg))

def filledConormalTanhSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source (AddCircle (2*Real.pi)) α :=
  boundedLipschitzHolderSource hα1 (filledConormalTanhContinuous (R := R) t) 1 2
    (fun θ => (Real.abs_tanh_lt_one _).le) (by norm_num)
    (filledConormalTanh_lipschitz hd0 hd t hR hR1)

theorem norm_filledConormalTanhSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledConormalTanhSource hd0 hd t hR hR1 hα1‖≤2 :=
  (norm_boundedLipschitzHolderSource_le hα1 _ 1 2 (by norm_num) _ (by norm_num) _).trans_eq (by norm_num)

end
end Steklov.Realization.Analytic
