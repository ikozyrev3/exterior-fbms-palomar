module

public import SteklovLean.Realization.Analytic.ForceShifts
public import SteklovLean.Realization.Analytic.NeckIsomorphism
public import SteklovLean.Realization.Analytic.SheetIsomorphism

@[expose] public section

/-! **prop:operator, lem:continuity: the broken spaces for two forces are isomorphic.** The identifications of the necks and of the sheets together give isomorphisms of the broken height spaces and of
the spaces of data. The traces at the cuts, the amplitudes of the forces and the gauges are not changed. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_c591859e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_prod_map_le {X Y X' Y' : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X'] [SeminormedAddCommGroup Y'] {f : X → X'} {g : Y → Y'} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (hg : ∀ y, ‖g y‖ ≤ M * ‖y‖) (p : X × Y) : ‖(f p.1, g p.2)‖ ≤ M * ‖p‖ :=
  max_le ((hf _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) hM)) ((hg _).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) hM))

/-- Isomorphisms of the factors give an isomorphism of `X × ∏ U i`. -/
theorem exists_height_product {I X X' : Type} [Fintype I] {U U' : I → Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
    [∀ i, NormedAddCommGroup (U' i)] [∀ i, NormedSpace ℝ (U' i)] {M : ℝ} (hM : 0 ≤ M) (e : X' ≃L[ℝ] X) (eU : ∀ i, U' i ≃L[ℝ] U i) (h1 : ∀ x, ‖e x‖ ≤ M * ‖x‖) (h2 : ∀ x, ‖e.symm x‖ ≤ M * ‖x‖)
    (h3 : ∀ i, ‖(eU i : U' i →L[ℝ] U i)‖ ≤ M) (h4 : ∀ i, ‖((eU i).symm : U i →L[ℝ] U' i)‖ ≤ M) :
    ∃ E : (X' × ∀ i, U' i) ≃L[ℝ] (X × ∀ i, U i), (∀ x, (E x).1 = e x.1) ∧ (∀ x i, (E x).2 i = eU i (x.2 i)) ∧ (∀ x, ‖E x‖ ≤ M * ‖x‖) ∧ ∀ x, ‖E.symm x‖ ≤ M * ‖x‖ :=
  ⟨e.prodCongr (ContinuousLinearEquiv.piCongrRight eU), fun _ => rfl, fun _ _ => rfl,
    norm_prod_map_le hM h1 (norm_pi_map_le hM fun i x => (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right (h3 i) (norm_nonneg x))),
    norm_prod_map_le hM h2 (norm_pi_map_le hM fun i x => (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right (h4 i) (norm_nonneg x)))⟩

/-- The same with a further factor `J` that is not changed. -/
theorem exists_data_product {I X X' J : Type} [Fintype I] {U U' : I → Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)] [∀ i, NormedAddCommGroup (U' i)] [∀ i, NormedSpace ℝ (U' i)] {M : ℝ} (hM : 1 ≤ M) (e : X' ≃L[ℝ] X) (eU : ∀ i, U' i ≃L[ℝ] U i)
    (h1 : ∀ x, ‖e x‖ ≤ M * ‖x‖) (h2 : ∀ x, ‖e.symm x‖ ≤ M * ‖x‖) (h3 : ∀ i, ‖(eU i : U' i →L[ℝ] U i)‖ ≤ M) (h4 : ∀ i, ‖((eU i).symm : U i →L[ℝ] U' i)‖ ≤ M) :
    ∃ E : (X' × (∀ i, U' i) × J) ≃L[ℝ] (X × (∀ i, U i) × J), (∀ x, (E x).1 = e x.1) ∧ (∀ x i, (E x).2.1 i = eU i (x.2.1 i)) ∧ (∀ x, (E x).2.2 = x.2.2) ∧ (∀ x, ‖E x‖ ≤ M * ‖x‖) ∧ ∀ x, ‖E.symm x‖ ≤ M * ‖x‖ :=
  have M0 : 0 ≤ M := zero_le_one.trans hM
  ⟨e.prodCongr ((ContinuousLinearEquiv.piCongrRight eU).prodCongr (ContinuousLinearEquiv.refl ℝ J)), fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
    norm_prod_map_le M0 h1 (norm_prod_map_le M0 (norm_pi_map_le M0 fun i x => (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right (h3 i) (norm_nonneg x))) fun y => le_mul_of_one_le_left (norm_nonneg y) hM),
    norm_prod_map_le M0 h2 (norm_prod_map_le M0 (norm_pi_map_le M0 fun i x => (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right (h4 i) (norm_nonneg x))) fun y => le_mul_of_one_le_left (norm_nonneg y) hM)⟩

section assembly
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} (B : SheetBase d) (m m' : ∀ i, SheetMarks (γ i) (β i) d) (c0 : ℝ)
  {SF SF' : EF → ℝ} {SH SH' : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (hF' : ∀ e, neckDNThreshold ≤ SF' e) (hH' : ∀ e, neckDNThreshold ≤ SH' e)
  {𝔯 𝔯' : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m i).tF) (mixAngle (m i).θF (m i).θH) (sheetHole B.R (m i).tF), 0 ≤ 𝔯 i p)
  (h𝔯' : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m' i).tF) (mixAngle (m' i).θF (m' i).θH) (sheetHole B.R (m' i).tF), 0 ≤ 𝔯' i p)
  {hf kf : EF → ℝ → ℝ} {hh kh : EH → ℝ → ℝ} (LF : ∀ e, NeckLink (SF e) (SF' e) (hf e) (kf e)) (LH : ∀ e, NeckLink (SH e) (SH' e) (hh e) (kh e)) (hα1 : (B.α : ℝ) ≤ 1)
  (Φ : I → ℝ × ℝ → ℝ × ℝ)


end assembly

/-- **The necks of the doubling for the forces `0` and `F` are linked** by `neckStretch`. -/
theorem doubling_neck_links (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ e : Fin γ ⊕ Fin b,
    let S₀ := (normalizedData (branchRadius γ b) hd 0 (referenceWaist γ b d)).len e
    let S := (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len e
    ∃ k, NeckLink S₀ S (neckStretch S₀ S) k := by
  obtain ⟨κ, hκ, link⟩ := exists_neck_link
  obtain ⟨C, hC, len⟩ := force_lengths_close γ b
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, d < κ / C := nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [len, small] with d len hs hd F hF e
  obtain ⟨h4, h4', hl, -⟩ := len hd F hF e
  exact link h4 (by linarith) (hl.trans (by rw [mul_comm]; exact ((lt_div_iff₀ hC).mp hs).le))


end Steklov.Realization.Analytic
