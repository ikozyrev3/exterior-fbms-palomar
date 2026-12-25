module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Realization.Finite.StackingForceSum

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every original bridge, retaining its one-based source interface label. -/
abbrev StackingNativeBridge (ell : ℕ) (n : ℕ → ℕ) :=
  (i : {r // r ∈ Finset.Ico 1 ell}) × Fin (n i.val)

/-- Solve the single omitted weighted equation; no omitted force value is assumed. -/
theorem omitted_weighted_force_of_balance {I : Type*} [Fintype I] [DecidableEq I]
    (w F f : I → ℝ) (e : I) (hw : w e ≠ 0)
    (hbalance : ∑ k, (w k)^2 * F k = 0) (hf : ∀ k, k ≠ e → F k = f k) :
    F e = -((w e)^2)⁻¹ * ∑ k ∈ Finset.univ.erase e, (w k)^2 * f k := by
  have hh := Finset.sum_erase_add (s := Finset.univ)
    (f := fun k => (w k)^2 * F k) (Finset.mem_univ e)
  rw [hbalance] at hh
  have he : (∑ k ∈ Finset.univ.erase e, (w k)^2 * F k) =
      ∑ k ∈ Finset.univ.erase e, (w k)^2 * f k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hf k (Finset.mem_erase.mp hk).1]
  rw [he] at hh
  have hw2 : (w e)^2 ≠ 0 := pow_ne_zero _ hw
  apply (mul_left_cancel₀ hw2)
  field_simp
  linarith

/-- Original force balance over the literal finite dependent bridge carrier. -/
theorem stacking_native_bridge_force_balance (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (hinj : ∀ i, 0 < i ∧ i < ell → Function.Injective (angle i))
    (hprev : ∀ i, 0 < i ∧ i < ell → 0 < i-1 ∧ i-1 < ell →
      ∀ j k, angle i j ≠ angle (i-1) k)
    (hnext : ∀ i, 0 < i ∧ i < ell → 0 < i+1 ∧ i+1 < ell →
      ∀ j k, angle i j ≠ angle (i+1) k)
    (ha : ∀ i, 0 < i ∧ i < ell → ∀ j, waist i j ≠ 0) :
    (∑ e : StackingNativeBridge ell n,
      (waist e.1.val e.2)^2 * stackingForce ell n angle waist alpha e.1.val e.2) = 0 := by
  rw [Fintype.sum_sigma]
  have hs := Finset.sum_subtype (F := inferInstance) (Finset.Ico 1 ell) (fun _ => Iff.rfl)
    (fun i => ∑ j : Fin (n i), (waist i j)^2 * stackingForce ell n angle waist alpha i j)
  change (∑ i : {r // r ∈ Finset.Ico 1 ell},
    ∑ j : Fin (n i.val), (waist i.val j)^2 * stackingForce ell n angle waist alpha i.val j) = 0
  rw [← hs]
  exact stacking_weighted_force_sum_zero ell n angle waist alpha hinj hprev hnext ha


end SteklovLean.Realization.Finite
