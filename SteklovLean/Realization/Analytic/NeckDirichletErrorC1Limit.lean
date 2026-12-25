module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Series
public import SteklovLean.Realization.Analytic.NeckDirichletErrorSummable

@[expose] public section

/-! # The infinite higher-mode outgoing error has a genuine Hölder derivative
The interior homogeneous solution and the full DtN identification remain
separate; here the boundary series itself is proved to be actual C¹,α data.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def higherDirichletErrorC1Sum (S : ℝ) (f g : C(AddCircle (2 * Real.pi), ℝ))
    (sine right : Bool) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :=
  ∑' k, higherDirichletErrorC1Term S f g sine right α hα k

theorem summable_norm_higherDirichletErrorC1Term_endpoint {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (sine right : Bool) :
    Summable (fun k => ‖higherDirichletErrorC1Term S f₀ g₀ sine right α hα k‖) := by
  have hs := summable_norm_higherDirichletErrorC1Term hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ sine
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro k
  cases right
  · exact norm_fst_le (higherDirichletErrorC1Term S f₀ g₀ sine false α hα k,
      higherDirichletErrorC1Term S f₀ g₀ sine true α hα k)
  · exact norm_snd_le (higherDirichletErrorC1Term S f₀ g₀ sine false α hα k,
      higherDirichletErrorC1Term S f₀ g₀ sine true α hα k)

theorem higherDirichletErrorC1Sum_hasDerivAt {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (sine right : Bool) (t : ℝ) :
    HasDerivAt (fun x : ℝ => values (higherDirichletErrorC1Sum S f₀ g₀ sine right α hα).1
      (x : AddCircle (2 * Real.pi)))
      (values (higherDirichletErrorC1Sum S f₀ g₀ sine right α hα).2
        (t : AddCircle (2 * Real.pi))) t := by
  apply hasDerivAt_tsum_circleHolderPair
    (fun k => higherDirichletErrorC1Term S f₀ g₀ sine right α hα k)
    (summable_norm_higherDirichletErrorC1Term_endpoint hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ sine right)
  intro k x
  exact finiteDirichletErrorC1Jet_hasDerivAt {k} (fun j : ℕ => j + 2) (fun _ => sine) S
    (fun j => 2 * angularMoment (2 * Real.pi) f₀ sine ((j + 2 : ℕ) : ℤ))
    (fun j => 2 * angularMoment (2 * Real.pi) g₀ sine ((j + 2 : ℕ) : ℤ)) right α hα x

theorem higherDirichletErrorC1Sum_norm_bound {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) (f₀ f₁ g₀ g₁ : C(AddCircle (2 * Real.pi), ℝ))
    (q r : Source (AddCircle (2 * Real.pi)) α)
    (hf₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₀ (x : AddCircle (2 * Real.pi))) (f₁ (t : AddCircle (2 * Real.pi))) t)
    (hf₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => f₁ (x : AddCircle (2 * Real.pi))) (values q (t : AddCircle (2 * Real.pi))) t)
    (hg₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₀ (x : AddCircle (2 * Real.pi))) (g₁ (t : AddCircle (2 * Real.pi))) t)
    (hg₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => g₁ (x : AddCircle (2 * Real.pi))) (values r (t : AddCircle (2 * Real.pi))) t)
    (sine right : Bool) :
    ‖higherDirichletErrorC1Sum S f₀ g₀ sine right α hα‖ ≤
      ∑' k, dirichletErrorMajorant S (‖q‖ * Real.pi ^ (α : ℝ)) (‖r‖ * Real.pi ^ (α : ℝ)) k := by
  apply tsum_of_norm_bounded
    (summable_dirichletErrorMajorant (by linarith : 0 < S)
      (‖q‖ * Real.pi ^ (α : ℝ)) (‖r‖ * Real.pi ^ (α : ℝ))).hasSum
  intro k
  have h := higherDirichletErrorC1Term_bound hS hα f₀ f₁ g₀ g₁ q r hf₀ hf₁ hg₀ hg₁ sine k
  cases right <;> linarith [norm_nonneg (higherDirichletErrorC1Term S f₀ g₀ sine false α hα k),
    norm_nonneg (higherDirichletErrorC1Term S f₀ g₀ sine true α hα k)]

end Steklov.Realization.Analytic.Neck
