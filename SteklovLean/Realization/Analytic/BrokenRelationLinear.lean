module

public import SteklovLean.Realization.Analytic.BrokenRelation
public import SteklovLean.Realization.Analytic.GraphEquivalence
public import SteklovLean.Realization.Analytic.NeckOperatorBounds

@[expose] public section

/-! The relation of def:broken is linear on the product spaces, every height has data with a bound, and the data of zero are zero. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_17ebc854_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section generic
theorem zero_of_combination {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {f : X → Y}
    (h : ∀ (c : ℝ) x x', f (c • x + x') = c • f x + f x') : f 0 = 0 := by
  have h1 := h (-1) 0 0
  rwa [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at h1
theorem combination_sub {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {c : ℝ} {V v v' : Y} (h : V = c • v + v') (j j' : Y) :
    V - (c • j + j') = c • (v - j) + (v' - j') := by rw [h, smul_sub]; abel
theorem sub_combination {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {c : ℝ} {V v v' : Y} (h : V = c • v + v') (j j' : Y) :
    (c • j + j') - V = c • (j - v) + (j' - v') := by rw [h, smul_sub]; abel
theorem norm_sub_le_of {Y : Type*} [NormedAddCommGroup Y] {a b : Y} {x k : ℝ} (hx : 0 ≤ x) (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ 2 * x) (hk : 7 ≤ k) :
    ‖a - b‖ ≤ k * x := (norm_sub_le a b).trans ((add_le_add ha hb).trans (by nlinarith))
theorem norm_add_le_of {Y : Type*} [NormedAddCommGroup Y] {a b : Y} {x k : ℝ} (hx : 0 ≤ x) (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ 6 * x) (hk : 7 ≤ k) :
    ‖a + b‖ ≤ k * x := (norm_add_le a b).trans ((add_le_add ha hb).trans (by nlinarith))
theorem relation_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {P : X → Y → Prop}
    (hc : ∀ (c : ℝ) {x x' y y'}, P x y → P x' y' → P (c • x + x') (c • y + y')) {x : X} {y : Y} (h : P x y) : P 0 0 := by
  have h1 := hc (-1) h h
  rwa [neg_one_smul, neg_add_cancel, neg_one_smul, neg_add_cancel] at h1

/-- A linear relation given by a predicate, single-valued and bounded in both directions, is the graph of an equivalence. -/
theorem exists_equiv_of_relation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : X → Y → Prop} (hc : ∀ (c : ℝ) {x x' y y'}, P x y → P x' y' → P (c • x + x') (c • y + y')) {a b : ℝ}
    (hX : ∀ x, ∃ y, P x y ∧ ‖y‖ ≤ a * ‖x‖) (hX0 : ∀ y, P 0 y → y = 0) (hY : ∀ y, ∃ x, P x y ∧ ‖x‖ ≤ b * ‖y‖) (hY0 : ∀ x, P x 0 → x = 0) :
    ∃ e : X ≃L[ℝ] Y, (∀ x y, P x y ↔ e x = y) ∧ (∀ x, ‖e x‖ ≤ a * ‖x‖) ∧ ∀ y, ‖e.symm y‖ ≤ b * ‖y‖ :=
  have hz : P 0 0 := (hX 0).elim fun _ h => relation_zero hc h.1
  exists_equiv_of_graph
    { carrier := {p : X × Y | P p.1 p.2}
      zero_mem' := hz
      add_mem' := fun {p p'} hp hp' => by
        have h1 := hc 1 hp hp'
        rw [one_smul, one_smul] at h1
        exact h1
      smul_mem' := fun c p hp => by
        have h1 := hc c hp hz
        rw [add_zero, add_zero] at h1
        exact h1 } hX hX0 hY hY0
end generic

section broken
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e)
  (hH : ∀ e, neckDNThreshold ≤ SH e) (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ)
  (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)

section instances
set_option synthInstance.maxHeartbeats 200000
instance : NormedAddCommGroup (BrokenHeights hF hH T hR α δ) := inferInstance
instance : NormedSpace ℝ (BrokenHeights hF hH T hR α δ) := inferInstance
instance : Module ℝ (BrokenHeights hF hH T hR α δ) := NormedSpace.toModule
instance : SMul ℝ (BrokenHeights hF hH T hR α δ) := Module.toDistribMulAction.toSMul
instance : Add (BrokenHeights hF hH T hR α δ) := AddCommGroup.toAddGroup.toAdd
instance : NormedAddCommGroup (BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) := inferInstance
instance : NormedSpace ℝ (BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) := inferInstance
instance : Module ℝ (BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) := NormedSpace.toModule
instance : SMul ℝ (BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) := Module.toDistribMulAction.toSMul
instance : Add (BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) := AddCommGroup.toAddGroup.toAdd
end instances

variable {α} {hF hH T hR δ c0 𝔯 h𝔯} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {eF : EF × Bool ≃ Σ i, Fin (T i).γ}
  {eH : EH × Bool ≃ Σ i, Fin (T i).β} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}

theorem neck_maps_zero : neckOperator hF hH χ hα1 0 = 0 ∧ (fun j => neckValueAt hF hH j (0 : NeckHeights hF hH α)) = 0 ∧
    (fun j => neckNormalAt hF hH j (0 : NeckHeights hF hH α)) = 0 := by
  exact ⟨zero_of_combination (neckOperator_combination hF hH χ hα1), funext fun j => zero_of_combination (neckValueAt_combination hF hH j),
    funext fun j => zero_of_combination (neckNormalAt_combination hF hH j)⟩

/-- **The relation is linear.** -/
theorem IsBrokenImage.combination (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) (c : ℝ)
    {x x' : BrokenHeights hF hH T hR α δ} {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y)
    (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y') : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH (c • x + x') (c • y + y') := by
  refine ⟨?_, fun i => ?_⟩
  · have e1 : (c • x + x').1 = c • x.1 + x'.1 := rfl
    have e2 : (c • y + y').1 = c • y.1 + y'.1 := rfl
    rw [e1, e2, ← hx.neck, ← hx'.neck]
    exact neckOperator_combination hF hH χ hα1 c x.1 x'.1
  · have h1 := (hx.sheet i).combination (h i) c (hx'.sheet i)
    rw [← sheetV_combination, ← sheetT_combination] at h1
    have e1 := combination_sub (funext fun j => neckValueAt_combination hF hH j c x.1 x'.1 :
      (fun j => neckValueAt hF hH j (c • x.1 + x'.1)) = c • (fun j => neckValueAt hF hH j x.1) + fun j => neckValueAt hF hH j x'.1) y.2.2.1 y'.2.2.1
    have e2 := sub_combination (funext fun j => neckNormalAt_combination hF hH j c x.1 x'.1 :
      (fun j => neckNormalAt hF hH j (c • x.1 + x'.1)) = c • (fun j => neckNormalAt hF hH j x.1) + fun j => neckNormalAt hF hH j x'.1) y.2.2.2 y'.2.2.2
    rw [← e1, ← e2] at h1
    exact h1

/-- **Every height has data**, bounded by the bounds of the necks and of the sheets. -/
theorem exists_brokenData {B : ℝ} (hB : 0 ≤ B) (x : BrokenHeights hF hH T hR α δ)
    (hS : ∀ i, ∃ q Y W, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).IsImage (x.2 i) q Y W ∧ ‖q‖ ≤ B * ‖x.2 i‖ ∧ ‖Y‖ ≤ 2 * ‖x.2 i‖ ∧ ‖W‖ ≤ 6 * ‖x.2 i‖) :
    ∃ y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ∧ ‖y‖ ≤ (neckOperatorConstant χ + B + 7) * ‖x‖ := by
  choose q Y W h1 h2 h3 h4 using hS
  have hx := norm_nonneg x
  have hN := neckOperatorConstant_nonneg χ
  have hxi (i) : ‖x.2 i‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have v1 := (norm_neckValueAt_le hF hH x.1).trans hx1
  have v2 := (norm_neckNormalAt_le hF hH x.1).trans hx1
  have g1 := norm_glueV_le eF eH (Y := Y) (B := 2 * ‖x‖) (by positivity) fun i => (h3 i).trans (mul_le_mul_of_nonneg_left (hxi i) zero_le_two)
  have g2 := norm_glueT_le eF eH (W := W) (B := 6 * ‖x‖) (by positivity) fun i => (h4 i).trans (mul_le_mul_of_nonneg_left (hxi i) (by norm_num))
  have hle {k : ℝ} (hk : k ≤ neckOperatorConstant χ + B + 7) : k * ‖x‖ ≤ (neckOperatorConstant χ + B + 7) * ‖x‖ := mul_le_mul_of_nonneg_right hk hx
  have b1 : ‖neckOperator hF hH χ hα1 x.1‖ ≤ (neckOperatorConstant χ + B + 7) * ‖x‖ :=
    ((norm_neckOperator_le hF hH χ hα1 x.1).trans (mul_le_mul_of_nonneg_left hx1 hN)).trans (hle (by linarith))
  have b2 : ‖q‖ ≤ (neckOperatorConstant χ + B + 7) * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    ((h2 i).trans (mul_le_mul_of_nonneg_left (hxi i) hB)).trans (hle (by linarith))
  have b3 := norm_sub_le_of hx v1 g1 (k := neckOperatorConstant χ + B + 7) (by linarith)
  have b4 := norm_add_le_of hx v2 g2 (k := neckOperatorConstant χ + B + 7) (by linarith)
  refine ⟨(neckOperator hF hH χ hα1 x.1, q, (fun j => neckValueAt hF hH j x.1) - glueV eF eH Y, (fun j => neckNormalAt hF hH j x.1) + glueT eF eH W),
    ⟨rfl, fun i => ?_⟩, max_le b1 (max_le b2 (max_le b3 b4))⟩
  have h0 := h1 i
  rw [← sheetV_glueV eF eH Y i, ← sheetT_glueT eF eH W i, ← sub_sub_cancel (fun j => neckValueAt hF hH j x.1) (glueV eF eH Y),
    ← add_sub_cancel_left (fun j => neckNormalAt hF hH j x.1) (glueT eF eH W)] at h0
  exact h0

omit [Fintype I] in
/-- The data of the zero height are zero. -/
theorem IsBrokenImage.data_eq_zero (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i))
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hy : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH 0 y) : y = 0 := by
  have z := neck_maps_zero (hF := hF) (hH := hH) (χ := χ) (hα1 := hα1)
  have z1 := z.1
  have z2 := z.2.1
  have z3 := z.2.2
  have h0 := fun i => (hy.sheet i).eq_zero (h i)
  have hv : (fun j => neckValueAt hF hH j (0 : NeckHeights hF hH α)) - y.2.2.1 = 0 := sheetV_ext (eF := eF) (eH := eH) (T := T) fun i =>
    (h0 i).2.1.trans (funext fun j => by cases j <;> rfl)
  have ht : y.2.2.2 - (fun j => neckNormalAt hF hH j (0 : NeckHeights hF hH α)) = 0 := sheetT_ext eF eH fun i =>
    (h0 i).2.2.trans (funext fun j => by cases j <;> rfl)
  refine Prod.ext (hy.neck.symm.trans z1) (Prod.ext (funext fun i => (h0 i).1) (Prod.ext ?_ ?_))
  · exact (sub_eq_zero.mp hv).symm.trans z2
  · exact (sub_eq_zero.mp ht).trans z3

end broken


end Steklov.Realization.Analytic
