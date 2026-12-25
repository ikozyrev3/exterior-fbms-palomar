module

public import SteklovLean.Realization.Analytic.DoublingUniform

@[expose] public section

/-! **Section 7 for the doubling with `γ, b ≥ 1` on the whole force ball.** lem:lift, lem:sheet, the limits of prop:matrixdouble and thm:reference for
the balanced data of thm:finitedoubling with force `F`, for all small `d` and all `|F| ≤ d²`, with constants chosen before `d` and `F`. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
open SteklovLean.Realization.Finite (FiniteDoublingCoordinates IndependentDoublingForces)
local instance localInstance_757ec116_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {γ b : ℕ} {α : ℝ≥0}

/-- The centres of a sheet are those of the data. -/
def DoublingData.Centres (q : DoublingData γ b) {d : ℝ} (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin b → ℝ) : Prop :=
  (∀ j, (tF j).val = q.height j) ∧ (∀ j, (θF j : AddCircle (2 * Real.pi)) = q.angleF j) ∧ ∀ j, (θH j : AddCircle (2 * Real.pi)) = q.angleH j


/-- thm:reference for the data `q` at `d`: `𝒜₀` is an isomorphism, with inverse of norm at most `k s^k`. -/
def DoublingData.Reference (q : DoublingData γ b) (χ : ForceProfileCutoff) (hα1 : (α : ℝ) < 1) (δ C K1 Λ0 c0 : ℝ) (N0 : ℕ) (A' : ℝ) (N' : ℕ) (d : ℝ)
    (k : ℕ) : Prop :=
  1 ≤ q.s ∧ ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2) (hR : 0 < q.R) (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e)),
    ∀ tF θF θH, q.Centres tF θF θH →
      HasReferenceOperator χ hα1 δ C K1 Λ0 c0 N0 A' N' (k * (1 + |Real.log q.R|) ^ k) (fun _ : Bool => doublingSheetData hd0 hd tF θF θH q.matrix)
        hR hF hH (doublingEquiv γ) (doublingEquiv b) (k * q.s ^ k)

theorem mul_pow_le_nat {B x : ℝ} {n k : ℕ} (hx : 1 ≤ x) (hB : B ≤ k) (hn : n ≤ k) : B * x ^ n ≤ k * x ^ k :=
  mul_le_mul hB (pow_le_pow_right₀ hx hn) (pow_nonneg (zero_le_one.trans hx) _) (Nat.cast_nonneg _)

theorem one_le_logFactor (R : ℝ) : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)

theorem HasReferenceOperator.weaken {χ : ForceProfileCutoff} {hα1 : (α : ℝ) < 1} {δ C K1 Λ0 c0 : ℝ} {N0 : ℕ} {A : ℝ} {N : ℕ} {Kκ Kκ' : ℝ} {EF EH I : Type}
    [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {P : I → ReferenceSheetData} {R : ℝ} {hR : 0 < R}
    {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {eF : EF × Bool ≃ Σ i, Fin (P i).γ} {eH : EH × Bool ≃ Σ i, Fin (P i).β}
    {B B' : ℝ} (h : HasReferenceOperator χ hα1 δ C K1 Λ0 c0 N0 A N Kκ P hR hF hH eF eH B) (hK : Kκ ≤ Kκ') (hB : B ≤ B') :
    HasReferenceOperator χ hα1 δ C K1 Λ0 c0 N0 A N Kκ' P hR hF hH eF eH B' :=
  h.elim fun κ h => h.elim fun G h => ⟨κ, G, h.1, fun i => ⟨(h.2.1 i).above, (h.2.1 i).le_one, (h.2.1 i).disjoint, fun j => ((h.2.1 i).inv_le j).trans hK⟩,
    fun 𝔯 h𝔯 _ _ _ h1 h2 => (h.2.2 𝔯 h𝔯 h1 h2).imp fun _ he => ⟨he.1, he.2.1, fun y => (he.2.2 y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg y))⟩⟩

variable [NeZero γ] [NeZero b] {r : ℝ}


end Steklov.Realization.Analytic
