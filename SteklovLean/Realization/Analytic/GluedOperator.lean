module

public import SteklovLean.Realization.Analytic.BrokenRelationLinear

@[expose] public section

/-! **The glued operator.** The operator of a surface made of pieces close to the reference pieces, on the broken spaces of def:broken: on each neck, on each sheet and at each end of a neck it
differs from `𝒜₀` by a bounded linear map (`PieceDifferences`), and the value jumps and the gauges are the same. The differences of the pieces add up to one bounded linear map
`PieceDifferences.map` between the broken spaces, of norm at most `2 ε` if every piece differs by at most `ε`. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_634ae4c1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section abstract
variable {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem piece_bound {A : X →L[ℝ] Y} {ε M : ℝ} (hε : 0 ≤ ε) (hA : ‖A‖ ≤ ε) {y : X} (hy : ‖y‖ ≤ M) : ‖A y‖ ≤ 2 * ε * M := by
  have h := (A.le_opNorm y).trans (mul_le_mul hA hy (norm_nonneg _) hε)
  linarith [mul_nonneg hε ((norm_nonneg y).trans hy)]

theorem piece_bound_sub {A : X →L[ℝ] Y} {B : X' →L[ℝ] Y} {ε M : ℝ} (hε : 0 ≤ ε) (hA : ‖A‖ ≤ ε) (hB : ‖B‖ ≤ ε) {y : X} {z : X'} (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖A y - B z‖ ≤ 2 * ε * M := by
  have h := (A.le_opNorm y).trans (mul_le_mul hA hy (norm_nonneg _) hε)
  have h' := (B.le_opNorm z).trans (mul_le_mul hB hz (norm_nonneg _) hε)
  linarith [norm_sub_le (A y) (B z)]

/-- A map that respects combinations and is bounded is a bounded linear map. -/
theorem exists_clm_of_combination {f : X → Y} (hf : ∀ (c : ℝ) x x', f (c • x + x') = c • f x + f x') {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B * ‖x‖) :
    ∃ L : X →L[ℝ] Y, (∀ x, L x = f x) ∧ ‖L‖ ≤ B := by
  have h0 : f 0 = 0 := norm_le_zero_iff.mp ((hb 0).trans (by rw [norm_zero, mul_zero]))
  let g : X →ₗ[ℝ] Y := IsLinearMap.mk' f ⟨fun x y => by simpa only [one_smul] using hf 1 x y, fun c x => by simpa only [add_zero, h0] using hf c x 0⟩
  exact ⟨g.mkContinuous B hb, fun _ => rfl, g.mkContinuous_norm_le hB _⟩

end abstract


section
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
  (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)

/-- **The differences of the pieces from the reference pieces.** `neckF`, `neckH`: the interior operators of the full and half necks; `endF`, `endH`: the derivatives `∂_σ` at the ends
`σ = ±S`; `sheet`: the interior operators of the sheets; `holeF`, `holeH`: the derivatives `∂_ρ` at the holes, `ρ = log (|x|/R)`. -/
structure PieceDifferences where
  neckF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α →L[ℝ] AngularSource (SF e) α
  neckH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α →L[ℝ] HalfAngularSource (SH e) α
  endF : ∀ e, Bool → NeckC2HolderJet (neckDN_pos (hF e)).le α →L[ℝ] CircleC1Jet α
  endH : ∀ e, Bool → neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α →L[ℝ] HalfNeumannC1Jet α
  sheet : ∀ i, (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space
  holeF : ∀ i, Fin (T i).γ → (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] CircleC1Jet α
  holeH : ∀ i, Fin (T i).β → (SheetHeightData.mk (T i) R hR α δ).Space →L[ℝ] HalfNeumannC1Jet α

variable {hF hH T hR α δ c0 𝔯 h𝔯}

/-- Every piece differs from the reference piece by at most `ε`. -/
structure PieceDifferences.Small (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (ε : ℝ) : Prop where
  neckF : ∀ e, ‖D.neckF e‖ ≤ ε
  neckH : ∀ e, ‖D.neckH e‖ ≤ ε
  endF : ∀ e r, ‖D.endF e r‖ ≤ ε
  endH : ∀ e r, ‖D.endH e r‖ ≤ ε
  sheet : ∀ i, ‖D.sheet i‖ ≤ ε
  holeF : ∀ i j, ‖D.holeF i j‖ ≤ ε
  holeH : ∀ i j, ‖D.holeH i j‖ ≤ ε

variable (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)

/-- The difference of the sums of the outgoing derivatives at an end of a neck: outgoing means `∂_σ` on the neck (converted to the upward normal of the sheet) and `-∂_ρ` on the sheet. -/
def PieceDifferences.jump (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (x : BrokenHeights hF hH T hR α δ) : ∀ j, MixT (EF × Bool) (EH × Bool) α j
  | .inl p => (D.endF p.1 p.2 (x.1.1 p.1) - D.holeF (eF p).1 (eF p).2 (x.2 (eF p).1) : CircleC1Jet α)
  | .inr p => (D.endH p.1 p.2 (x.1.2.2.1 p.1) - D.holeH (eH p).1 (eH p).2 (x.2 (eH p).1) : HalfNeumannC1Jet α)

/-- The assembled difference. -/
def PieceDifferences.fn (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (x : BrokenHeights hF hH T hR α δ) : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH :=
  ((fun e => D.neckF e (x.1.1 e), 0, fun e => D.neckH e (x.1.2.2.1 e), 0), fun i => D.sheet i (x.2 i), 0, D.jump eF eH x)

theorem piece_sub_combination {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (B : X' →L[ℝ] Y) (c : ℝ) (x x' : X) (z z' : X') : A (c • x + x') - B (c • z + z') = c • (A x - B z) + (A x' - B z') := by
  rw [map_add, map_smul, map_add, map_smul, smul_sub]
  abel

theorem PieceDifferences.jump_combination (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (c : ℝ) (x x' : BrokenHeights hF hH T hR α δ) :
    ∀ j, D.jump eF eH (c • x + x') j = c • D.jump eF eH x j + D.jump eF eH x' j
  | .inl p => piece_sub_combination (D.endF p.1 p.2) (D.holeF (eF p).1 (eF p).2) c (x.1.1 p.1) (x'.1.1 p.1) (x.2 (eF p).1) (x'.2 (eF p).1)
  | .inr p => piece_sub_combination (D.endH p.1 p.2) (D.holeH (eH p).1 (eH p).2) c (x.1.2.2.1 p.1) (x'.1.2.2.1 p.1) (x.2 (eH p).1) (x'.2 (eH p).1)

theorem piece_map_combination {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (c : ℝ) (x x' : X) :
    A (c • x + x') = c • A x + A x' := by rw [map_add, map_smul]

theorem PieceDifferences.fn_combination (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (c : ℝ) (x x' : BrokenHeights hF hH T hR α δ) :
    D.fn eF eH (c • x + x') = c • D.fn eF eH x + D.fn eF eH x' := by
  refine Prod.ext (Prod.ext (funext fun e => piece_map_combination (D.neckF e) c _ _) (Prod.ext ?_ (Prod.ext (funext fun e => piece_map_combination (D.neckH e) c _ _) ?_)))
    (Prod.ext (funext fun i => piece_map_combination (D.sheet i) c _ _) (Prod.ext ?_ (funext fun j => D.jump_combination eF eH c x x' j)))
  · exact (show (0 : EF → ℝ × ℝ) = c • 0 + 0 by rw [smul_zero, add_zero])
  · exact (show (0 : EH → ℝ) = c • 0 + 0 by rw [smul_zero, add_zero])
  · exact (show (0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j) = c • 0 + 0 by rw [smul_zero, add_zero])

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem PieceDifferences.norm_jump_le {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {ε M : ℝ} (hε : 0 ≤ ε) (h : D.Small ε) (x : BrokenHeights hF hH T hR α δ)
    (n1 : ∀ e, ‖x.1.1 e‖ ≤ M) (n2 : ∀ e, ‖x.1.2.2.1 e‖ ≤ M) (n3 : ∀ i, ‖x.2 i‖ ≤ M) : ∀ j, ‖D.jump eF eH x j‖ ≤ 2 * ε * M
  | .inl p => piece_bound_sub hε (h.endF p.1 p.2) (h.holeF (eF p).1 (eF p).2) (n1 p.1) (n3 (eF p).1)
  | .inr p => piece_bound_sub hε (h.endH p.1 p.2) (h.holeH (eH p).1 (eH p).2) (n2 p.1) (n3 (eH p).1)

theorem PieceDifferences.norm_fn_le {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {ε : ℝ} (hε : 0 ≤ ε) (h : D.Small ε) (x : BrokenHeights hF hH T hR α δ) :
    ‖D.fn eF eH x‖ ≤ 2 * ε * ‖x‖ := by
  have hx := norm_nonneg x
  have B0 : 0 ≤ 2 * ε * ‖x‖ := by positivity
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have n1 (e) : ‖x.1.1 e‖ ≤ ‖x‖ := ((norm_le_pi_norm x.1.1 e).trans (norm_fst_le x.1)).trans hx1
  have n2 (e) : ‖x.1.2.2.1 e‖ ≤ ‖x‖ := ((norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans (norm_snd_le x.1)))).trans hx1
  have n3 (i) : ‖x.2 i‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  have b1 : ‖fun e => D.neckF e (x.1.1 e)‖ ≤ 2 * ε * ‖x‖ := (pi_norm_le_iff_of_nonneg B0).mpr fun e => piece_bound hε (h.neckF e) (n1 e)
  have b2 : ‖fun e => D.neckH e (x.1.2.2.1 e)‖ ≤ 2 * ε * ‖x‖ := (pi_norm_le_iff_of_nonneg B0).mpr fun e => piece_bound hε (h.neckH e) (n2 e)
  have b3 : ‖fun i => D.sheet i (x.2 i)‖ ≤ 2 * ε * ‖x‖ := (pi_norm_le_iff_of_nonneg B0).mpr fun i => piece_bound hε (h.sheet i) (n3 i)
  have b4 : ‖D.jump eF eH x‖ ≤ 2 * ε * ‖x‖ := (pi_norm_le_iff_of_nonneg B0).mpr (D.norm_jump_le eF eH hε h x n1 n2 n3)
  have z1 : ‖(0 : EF → ℝ × ℝ)‖ ≤ 2 * ε * ‖x‖ := norm_zero.trans_le B0
  have z2 : ‖(0 : EH → ℝ)‖ ≤ 2 * ε * ‖x‖ := norm_zero.trans_le B0
  have z3 : ‖(0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j)‖ ≤ 2 * ε * ‖x‖ := norm_zero.trans_le B0
  exact max_le (max_le b1 (max_le z1 (max_le b2 z2))) (max_le b3 (max_le z3 b4))

/-- **`𝒜_M - 𝒜₀`** as one bounded linear map between the broken spaces. -/
theorem PieceDifferences.exists_map (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) {ε : ℝ} (hε : 0 ≤ ε) (h : D.Small ε) :
    ∃ L : BrokenHeights hF hH T hR α δ →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, (∀ x, L x = D.fn eF eH x) ∧ ‖L‖ ≤ 2 * ε :=
  exists_clm_of_combination (D.fn_combination eF eH) (by positivity) (D.norm_fn_le eF eH hε h)

/-- The relation `𝒜_M x = y` for the glued surface: the relation of `𝒜₀` with the differences of the pieces added. -/
def PieceDifferences.IsGluedImage (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (χ : ForceProfileCutoff) (hα1 : (α : ℝ) ≤ 1) (x : BrokenHeights hF hH T hR α δ)
    (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) : Prop := IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x (y - D.fn eF eH x)

end


end Steklov.Realization.Analytic
