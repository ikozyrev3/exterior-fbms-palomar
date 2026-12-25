module

public import SteklovLean.Realization.Analytic.Holder.CircleSecondHolderDecay
public import SteklovLean.Realization.Analytic.NeckAngularModes
public import SteklovLean.Realization.Analytic.NeckDirichletErrorMajorant

@[expose] public section

/-! # Actual C²,α data give a summable higher-mode C¹,α DtN error series
Each term is the actual finite angular outgoing error. Both real harmonic
families may be treated separately and then added. Full interior homogeneous
reconstruction and the article's uniform norm estimate remain separate.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def higherDirichletErrorC1Term (S : ℝ) (f g : C(AddCircle (2 * Real.pi), ℝ))
    (sine right : Bool) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (k : ℕ) :=
  finiteDirichletErrorC1Jet {k} (fun j : ℕ => j + 2) (fun _ => sine) S
    (fun j => 2 * angularMoment (2 * Real.pi) f sine ((j + 2 : ℕ) : ℤ))
    (fun j => 2 * angularMoment (2 * Real.pi) g sine ((j + 2 : ℕ) : ℤ)) right α hα

theorem higherDirichletErrorC1Term_bound {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (sine : Bool) (k : ℕ) :
    ‖higherDirichletErrorC1Term S f₀ g₀ sine false α hα k‖ +
      ‖higherDirichletErrorC1Term S f₀ g₀ sine true α hα k‖ ≤
      dirichletErrorMajorant S (‖q‖ * Real.pi ^ (α : ℝ)) (‖r‖ * Real.pi ^ (α : ℝ)) k := by
  let a := 2 * angularMoment (2 * Real.pi) f₀ sine ((k + 2 : ℕ) : ℤ)
  let b := 2 * angularMoment (2 * Real.pi) g₀ sine ((k + 2 : ℕ) : ℤ)
  have hterm (right : Bool) : ‖higherDirichletErrorC1Term S f₀ g₀ sine right α hα k‖ ≤
      (2 * ((k + 2 : ℕ) : ℝ) ^ (α : ℝ) * ((k + 2 : ℕ) : ℝ)) *
        |modeDirichletErrorCoefficient right (k + 2) S a b| := by
    have h := norm_finiteAngularC1Jet_le {k} (fun j : ℕ => j + 2) (fun _ => sine)
      (by intro j _; omega)
      (fun j => modeDirichletErrorCoefficient right (j + 2) S
        (2 * angularMoment (2 * Real.pi) f₀ sine ((j + 2 : ℕ) : ℤ))
        (2 * angularMoment (2 * Real.pi) g₀ sine ((j + 2 : ℕ) : ℤ))) α hα
    simpa only [higherDirichletErrorC1Term, finiteDirichletErrorC1Jet, a, b, Finset.sum_singleton] using h
  apply (add_le_add (hterm false) (hterm true)).trans
  rw [← mul_add]
  exact weighted_modeDirichlet_error_bound hS (by omega) α a b _ _
    (circleSecondHolder_weighted_coefficient_decay f₀ f₁ q hf₀ hf₁ sine (k + 2) (by omega))
    (circleSecondHolder_weighted_coefficient_decay g₀ g₁ r hg₀ hg₁ sine (k + 2) (by omega))

theorem summable_norm_higherDirichletErrorC1Term {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (sine : Bool) :
    Summable (fun k => ‖(higherDirichletErrorC1Term S f₀ g₀ sine false α hα k,
      higherDirichletErrorC1Term S f₀ g₀ sine true α hα k)‖) := by
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _
    (summable_dirichletErrorMajorant (by linarith : 0 < S) (‖q‖ * Real.pi ^ (α : ℝ)) (‖r‖ * Real.pi ^ (α : ℝ)))
  intro k
  have h := higherDirichletErrorC1Term_bound hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ sine k
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans h


end Steklov.Realization.Analytic.Neck
