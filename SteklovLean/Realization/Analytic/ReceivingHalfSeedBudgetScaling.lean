module

public import SteklovLean.Realization.Analytic.ReceivingHalfFullTraceBudget

@[expose] public section

/-! Exact positive-data homogeneity of both genuine receiving seed budgets.
The norm of the ORIGINAL half data can be factored without losing radius gain. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem receivingHalfSeedValueC2BudgetWith_data_scale (α : ℝ≥0) (Hs Ks Kh R b ρ m : ℝ)
    (hm : 0≤m) :
    receivingHalfSeedValueC2BudgetWith α Hs Ks Kh R b ρ m=
      m*receivingHalfSeedValueC2BudgetWith α Hs Ks Kh R b ρ 1 := by
  unfold receivingHalfSeedValueC2BudgetWith
  dsimp only
  rw [mul_max_of_nonneg _ _ hm,mul_max_of_nonneg _ _ hm,mul_max_of_nonneg _ _ hm]
  congr 1
  · unfold holeExteriorSeedValueBound
    ring
  · congr 1
    · unfold holeSeedGradientBound
      ring
    · congr 1 <;> unfold holeSeedGradientBound <;> ring

theorem receivingHalfSeedConormalC1BudgetWith_data_scale (α : ℝ≥0) (Hs Ks Kh R b a S m : ℝ)
    (hm : 0≤m) :
    receivingHalfSeedConormalC1BudgetWith α Hs Ks Kh R b a S m=
      m*receivingHalfSeedConormalC1BudgetWith α Hs Ks Kh R b a S 1 := by
  unfold receivingHalfSeedConormalC1BudgetWith
  dsimp only
  rw [mul_left_comm m,mul_left_comm m]
  congr 1
  congr 1
  rw [mul_max_of_nonneg _ _ hm,mul_max_of_nonneg _ _ hm,mul_max_of_nonneg _ _ hm]
  congr 1 <;> congr 1 <;> unfold holeSeedGradientBound <;> ring

theorem receivingHalfSeedBudgets_pair_data_scale (α : ℝ≥0)
    (vHs vKs vKh nHs nKs nKh R b a S m c Z : ℝ) (hm : 0≤m) :
    receivingHalfSeedValueC2BudgetWith α vHs vKs vKh R b (a*S) m+
      receivingHalfSeedConormalC1BudgetWith α nHs nKs nKh R b a S m+c*(1024*(m*Z))=
      m*(receivingHalfSeedValueC2BudgetWith α vHs vKs vKh R b (a*S) 1+
        receivingHalfSeedConormalC1BudgetWith α nHs nKs nKh R b a S 1+c*(1024*Z)) := by
  rw [receivingHalfSeedValueC2BudgetWith_data_scale _ _ _ _ _ _ _ _ hm,
    receivingHalfSeedConormalC1BudgetWith_data_scale _ _ _ _ _ _ _ _ _ hm]
  ring

theorem exists_norm_pair_bound_mono {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {P : X→Prop} {Q : Y→Prop} {B C : ℝ}
    (h : ∃ x y, P x ∧ Q y ∧ ‖x‖+‖y‖≤B) (hBC : B≤C) :
    ∃ x y, P x ∧ Q y ∧ ‖x‖+‖y‖≤C := by
  obtain ⟨x,y,hx,hy,hn⟩ := h
  exact ⟨x,y,hx,hy,hn.trans hBC⟩

end Steklov.Realization.Analytic
