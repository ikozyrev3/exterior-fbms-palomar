module

public import SteklovLean.Realization.Analytic.FilledConormalMultiplierDerivative

@[expose] public section

/-! The actual metric multiplier minus one is a genuine circle Holder
source with uniform norm O(R), at the original physical centre scale. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_def99366_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {d R : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d))
    (hR : 0≤R) (hR1 : R≤1)
local notation "k" => filledDoublingScale d t.val

def filledConormalMultiplierDifference : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => k/filledDoublingScale d (t.val+R*circleCosine (2*Real.pi) 1 θ/k)-1,by
    apply Continuous.sub _ continuous_const
    apply Continuous.div continuous_const
    · unfold filledDoublingScale
      have hc := continuous_circleCosine (2*Real.pi) 1
      fun_prop
    · intro θ
      exact (filledDoublingScale_pos_all hd0 hd _).ne'⟩

def filledConormalMultiplierAngularDerivative (θ : AddCircle (2*Real.pi)) : ℝ :=
  (filledConormalMultiplierDifference (R := R) hd0 hd t θ+1)*
    Real.tanh (t.val+R*circleCosine (2*Real.pi) 1 θ/k)*(R/k)*circleSine (2*Real.pi) 1 θ

theorem filledConormalMultiplierDifference_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledConormalMultiplierDifference (R := R) hd0 hd t (y : AddCircle (2*Real.pi)))
      (filledConormalMultiplierAngularDerivative (R := R) hd0 hd t (x : AddCircle (2*Real.pi))) x := by
  simpa only [filledConormalMultiplierDifference,filledConormalMultiplierAngularDerivative,
    filledConormalMultiplier,ContinuousMap.coe_mk,circleFirstCosine_real,circleFirstSine_real,sub_add_cancel]
    using (filledConormalMultiplier_hasDerivAt hd0 hd t.val R x).sub_const 1

include hR hR1

theorem filledConormalMultiplierDifference_bound (θ : AddCircle (2*Real.pi)) :
    |filledConormalMultiplierDifference (R := R) hd0 hd t θ|≤(2*Real.exp 2)*R := by
  have he := filledPhysicalCutConormal_factor_error hd0 hd t 0 hR hR1 θ
  change |k/filledDoublingScale d (t.val+R*1*circleCosine (2*Real.pi) 1 θ/k)-1|≤_ at he
  simpa only [mul_one,filledConormalMultiplierDifference,ContinuousMap.coe_mk] using he

theorem filledConormalMultiplierAngularDerivative_bound (θ : AddCircle (2*Real.pi)) :
    |filledConormalMultiplierAngularDerivative (R := R) hd0 hd t θ|≤2*(1+2*Real.exp 2)*R := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  have he := filledConormalMultiplier_deriv_abs_le hd0 hd t hR hR1 x
  rw [(filledConormalMultiplier_hasDerivAt hd0 hd t.val R x).deriv] at he
  simpa only [filledConormalMultiplierAngularDerivative,filledConormalMultiplierDifference,
    filledConormalMultiplier,ContinuousMap.coe_mk,circleFirstCosine_real,circleFirstSine_real,sub_add_cancel] using he

def filledConormalMultiplierDifferenceSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    Source (AddCircle (2*Real.pi)) α :=
  boundedLipschitzHolderSource hα1 (filledConormalMultiplierDifference (R := R) hd0 hd t)
    ((2*Real.exp 2)*R) (2*(1+2*Real.exp 2)*R)
    (filledConormalMultiplierDifference_bound hd0 hd t hR hR1) (by positivity)
    (circle_lipschitz_of_derivative_bound _ _
      (filledConormalMultiplierDifference_hasDerivAt (R := R) hd0 hd t)
      (filledConormalMultiplierAngularDerivative_bound hd0 hd t hR hR1))

theorem norm_filledConormalMultiplierDifferenceSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledConormalMultiplierDifferenceSource hd0 hd t hR hR1 hα1‖≤2*(1+2*Real.exp 2)*R := by
  apply (norm_boundedLipschitzHolderSource_le hα1 _ _ _ (by positivity) _ _ _).trans
  apply max_le
  · nlinarith [hR]
  · exact le_rfl

end
end Steklov.Realization.Analytic
