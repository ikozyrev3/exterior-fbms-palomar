module

public import SteklovLean.Realization.Analytic.Holder.FiniteCircleHolder
public import SteklovLean.Realization.Analytic.NeckFiniteDirichlet

@[expose] public section

/-! # Finite angular DtN error with actual C¹,α value/derivative pairs
The complete Hölder source carriers use the actual quotient-circle metric.
The coefficient-weighted estimate is not yet an article boundary-data norm.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def modeDirichletErrorCoefficient (right : Bool) (n : ℕ) (S a b : ℝ) : ℝ :=
  if right then deriv (modeDirichlet (n : ℝ) S a b) S - (n : ℝ) * b
  else -deriv (modeDirichlet (n : ℝ) S a b) (-S) - (n : ℝ) * a

def finiteDirichletErrorC1Jet {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (S : ℝ) (a b : ι → ℝ) (right : Bool) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :=
  finiteAngularC1Jet s n sine (fun i => modeDirichletErrorCoefficient right (n i) S (a i) (b i)) α hα

theorem finiteDirichletErrorC1Jet_values {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (S : ℝ) (a b : ι → ℝ) (right : Bool) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (θ : AddCircle (2 * Real.pi)) :
    values (finiteDirichletErrorC1Jet s n sine S a b right α hα).1 θ =
      (if right then (1 : ℝ) else -1) *
        finiteDirichletRadial s n sine S a b (if right then S else -S, θ) -
      ∑ i ∈ s, (n i : ℝ) * (if right then b i else a i) *
        realAngularMode (2 * Real.pi) (sine i) (n i : ℤ) θ := by
  rw [show (finiteDirichletErrorC1Jet s n sine S a b right α hα).1 =
    finiteAngularSource s n sine (fun i => modeDirichletErrorCoefficient right (n i) S (a i) (b i)) α hα from rfl,
    finiteAngularSource_values]
  have hd (i : ι) (t : ℝ) : modeDirichletDerivative (n i : ℝ) S (a i) (b i) t =
      deriv (modeDirichlet (n i : ℝ) S (a i) (b i)) t := (hasDerivAt_modeDirichlet _ _ _ _ t).deriv.symm
  cases right <;> simp only [modeDirichletErrorCoefficient, Bool.false_eq_true, ite_false, ite_true,
    finiteDirichletRadial, ContinuousMap.sum_apply, harmonicDirichletRadial, ContinuousMap.coe_mk, hd,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem finiteDirichletErrorC1Jet_hasDerivAt {ι : Type*} (s : Finset ι) (n : ι → ℕ) (sine : ι → Bool)
    (S : ℝ) (a b : ι → ℝ) (right : Bool) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => values (finiteDirichletErrorC1Jet s n sine S a b right α hα).1
      (t : AddCircle (2 * Real.pi)))
      (values (finiteDirichletErrorC1Jet s n sine S a b right α hα).2
        (θ : AddCircle (2 * Real.pi))) θ :=
  finiteAngularSource_hasDerivAt s n sine _ α hα θ


end Steklov.Realization.Analytic.Neck
