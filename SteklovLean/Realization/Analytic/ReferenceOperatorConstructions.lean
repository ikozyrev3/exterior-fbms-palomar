module

public import SteklovLean.Realization.Analytic.ReferenceOperatorInverse
public import SteklovLean.Realization.Analytic.StackingReferenceTheorem

@[expose] public section

/-! **thm:reference as an isomorphism for the stacking and for the doubling.** -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_025745d6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {α : ℝ≥0}

/-- The smallness of the holes against the radii of the height norms. -/
theorem eventually_operator_small {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : ∀ᶠ s : ℝ in atTop, ∀ R : ℝ, 0 < R → R = 5 / 2 * Real.exp (-s / 2) →
    4 * R * (B * (1 + |Real.log R|) ^ n) ≤ 1 := by
  filter_upwards [eventually_coupling_small (10 * B * 3 ^ n) n, eventually_ge_atTop 1] with s hs h1 R hR hRe
  have hl1 : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
  have hl2 : Real.log (5 / 2) ≤ 3 / 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog : 1 + |Real.log R| ≤ 3 * s := by
    rw [hRe, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : |Real.log (5 / 2) + -s / 2| ≤ 3 / 2 + s / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hp : (1 + |Real.log R|) ^ n ≤ 3 ^ n * s ^ n := (pow_le_pow_left₀ (by positivity) hlog n).trans_eq (mul_pow _ _ _)
  calc 4 * R * (B * (1 + |Real.log R|) ^ n) ≤ 4 * R * (B * (3 ^ n * s ^ n)) := by gcongr
    _ = 10 * B * 3 ^ n * (s ^ n * Real.exp (-s / 2)) := by rw [hRe]; ring
    _ ≤ 1 := hs

/-- **`𝒜₀` is an isomorphism for the stacking**, with inverse of norm at most `A s^N`. All constants are chosen before `s`, the waists and the
angles. -/
theorem stacking_reference_operator (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) {w0 w1 : ℝ} (hw0 : 0 < w0) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0)
    {I : Type} [Fintype I] (β : I → ℕ) :
    ∃ (A : ℝ) (N : ℕ) (A' : ℝ) (N' : ℕ) (s0 B : ℝ) (n : ℕ), 0 ≤ A ∧ 0 ≤ A' ∧ 0 ≤ B ∧ ∀ {EF EH : Type} [Fintype EF] [Fintype EH] [IsEmpty EF] {s : ℝ},
      s0 ≤ s → ∀ (w : EH → ℝ) (θ : ∀ i, Fin (β i) → ℝ), (∀ e, w0 ≤ w e ∧ w e ≤ w1) →
      (∀ i j k, j ≠ k → gap ≤ dist (θ i j : AddCircle (2 * Real.pi)) (θ i k : AddCircle (2 * Real.pi))) →
      ∀ (SF : EF → ℝ) (hF : ∀ e, neckDNThreshold ≤ SF e) (eF : EF × Bool ≃ Σ _ : I, Fin 0) (eH : EH × Bool ≃ Σ i, Fin (β i)),
      ∃ (hR : 0 < stackingRadius s) (hH : ∀ e, neckDNThreshold ≤ stackingCutLength s (w e)),
        HasReferenceOperator χ hα1 δ C K1 Λ0 c0 N0 A' N' (B * (1 + |Real.log (stackingRadius s)|) ^ n)
          (fun i => stackingSheetData hα hα1 hδ hδ1 (stackingRadius s) (β i) (θ i)) hR hF hH eF eH (A * s ^ N) := by
  obtain ⟨A, N, s0, B, n, hA, hB, h⟩ := stacking_reference_theorem χ hα hα1 hδ hδ1 hgap (w1 := w1) hw0 N0 hC hK1 hΛ0 hc0 β
  obtain ⟨A', N', hA', h'⟩ := exists_reference_operator hα hα1 N0 hδ.le hδ1.le hC hΛ0 hc0 hK1
  obtain ⟨s1, hs1⟩ := eventually_atTop.mp (eventually_operator_small hB n)
  refine ⟨A, N, A', N', max (max s0 s1) 0, B, n, hA, hA', hB, ?_⟩
  intro EF EH _ _ _ s hs w θ hw hθ SF hF eF eH
  have t0 : s0 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have t1 : s1 ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have t2 : 0 ≤ s := (le_max_right _ _).trans hs
  have hR : 0 < stackingRadius s := mul_pos (by norm_num) (Real.exp_pos _)
  obtain ⟨hH, hinv⟩ := h t0 w θ hw hθ SF hF eF eH
  exact ⟨hR, hH, h' χ _ hR (mul_nonneg hA (pow_nonneg t2 N)) (fun i j => j.elim0) (fun i j => j.elim0) (hs1 s t1 _ hR rfl) hinv⟩

variable {γ β : ℕ}

theorem eventually_centre_top (data : ExactDoublingCentreOffsets (Fin γ)) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ j, articleDoublingFullCentreHeight data d j + 1 < filledDoublingT d + 12 := by
  have h1 : Tendsto (fun d : ℝ => data.C * (d * Real.log (1 / d))) (𝓝[>] (0 : ℝ)) (𝓝 (data.C * 0)) :=
    tendsto_article_d_log_inv_d_zero.const_mul _
  rw [mul_zero] at h1
  filter_upwards [data.shift_bound, h1.eventually (Iic_mem_nhds zero_lt_one)] with d a1 a2 j
  have h3 := (le_abs_self _).trans (a1 j)
  have a2 : data.C * (d * Real.log (1 / d)) ≤ 1 := a2
  unfold articleDoublingFullCentreHeight
  linarith


end Steklov.Realization.Analytic
