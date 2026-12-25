module

public import SteklovLean.Realization.Analytic.SheetEndCutoff

@[expose] public section

/-! **prop:operator, lem:continuity: the identification of the neck lengths.** `neckStretch S₀ S` maps the fixed interval `[-S₀, S₀]` onto `[-S, S]`. It is the identity on the core `|σ| ≤ 1` and a
translation for `|σ| ≥ S₀ - 1`, so the outgoing derivatives at the ends are preserved, and it is smooth jointly in `S` and `σ`. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic
set_option autoImplicit false

theorem exists_smoothTransition_lipschitz : ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, |Real.smoothTransition x - Real.smoothTransition y| ≤ K * |x - y| := by
  obtain ⟨C, C0, hC, -⟩ := smoothTransition_deriv_bounds
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨C + 1, by linarith, fun x y => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.smoothTransition) (fun x _ => hc.differentiable one_ne_zero x) (fun x _ => hC x) (mem_univ y) (mem_univ x)
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The odd step: `0` for `|σ| ≤ 1` and `±1` for `±σ ≥ S₀ - 1`. -/
def neckStep (S₀ σ : ℝ) : ℝ := Real.smoothTransition ((σ - 1) / (S₀ - 2)) - Real.smoothTransition ((-σ - 1) / (S₀ - 2))

/-- **The identification of the neck lengths.** -/
def neckStretch (S₀ S σ : ℝ) : ℝ := σ + (S - S₀) * neckStep S₀ σ

theorem neckStep_neg (S₀ σ : ℝ) : neckStep S₀ (-σ) = -neckStep S₀ σ := by unfold neckStep; rw [neg_neg]; ring

theorem neckStretch_neg (S₀ S σ : ℝ) : neckStretch S₀ S (-σ) = -neckStretch S₀ S σ := by unfold neckStretch; rw [neckStep_neg]; ring

/-- Smooth jointly in the length and the point. -/
theorem neckStretch_contDiff (S₀ : ℝ) : ContDiff ℝ ∞ fun x : ℝ × ℝ => neckStretch S₀ x.1 x.2 := by
  unfold neckStretch neckStep
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition ((x.2 - 1) / (S₀ - 2)) := Real.smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition ((-x.2 - 1) / (S₀ - 2)) := Real.smoothTransition.contDiff.comp ((contDiff_snd.neg.sub contDiff_const).div_const _)
  exact contDiff_snd.add ((contDiff_fst.sub contDiff_const).mul (h1.sub h2))

section
variable {S₀ : ℝ} (h0 : 2 < S₀)
include h0

/-- The identity on the core. -/
theorem neckStretch_core (S : ℝ) {σ : ℝ} (h : |σ| ≤ 1) : neckStretch S₀ S σ = σ := by
  have h' := abs_le.mp h
  have hw : 0 ≤ S₀ - 2 := by linarith
  unfold neckStretch neckStep
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw), Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw)]
  ring

/-- A translation near the end. -/
theorem neckStretch_end (S : ℝ) {σ : ℝ} (h : S₀ - 1 ≤ σ) : neckStretch S₀ S σ = σ + (S - S₀) := by
  have hw : 0 < S₀ - 2 := by linarith
  unfold neckStretch neckStep
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hw).mpr (by linarith)), Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]
  ring

theorem neckStretch_start (S : ℝ) {σ : ℝ} (h : σ ≤ -(S₀ - 1)) : neckStretch S₀ S σ = σ - (S - S₀) := by
  have := neckStretch_end h0 S (σ := -σ) (by linarith)
  rw [neckStretch_neg] at this
  linarith

theorem neckStretch_right (S : ℝ) : neckStretch S₀ S S₀ = S := by rw [neckStretch_end h0 S (by linarith)]; ring

theorem neckStretch_left (S : ℝ) : neckStretch S₀ S (-S₀) = -S := by rw [neckStretch_neg, neckStretch_right h0]
end

/-- If `|S - S₀| ≤ κ (S₀ - 2)`, the map is a perturbation of the identity with Lipschitz constant `1/2`. -/
theorem exists_neckStretch_close : ∃ κ : ℝ, 0 < κ ∧ ∀ {S₀ S : ℝ}, 2 < S₀ → |S - S₀| ≤ κ * (S₀ - 2) → ∀ x y : ℝ, |neckStretch S₀ S x - neckStretch S₀ S y - (x - y)| ≤ 1 / 2 * |x - y| := by
  obtain ⟨K, hK, lip⟩ := exists_smoothTransition_lipschitz
  refine ⟨1 / (4 * K), by positivity, fun {S₀ S} h0 hS x y => ?_⟩
  have hw : 0 < S₀ - 2 := by linarith
  have e : neckStretch S₀ S x - neckStretch S₀ S y - (x - y) = (S - S₀) * (neckStep S₀ x - neckStep S₀ y) := by unfold neckStretch; ring
  have b1 := lip ((x - 1) / (S₀ - 2)) ((y - 1) / (S₀ - 2))
  have b2 := lip ((-x - 1) / (S₀ - 2)) ((-y - 1) / (S₀ - 2))
  rw [← sub_div, abs_div, abs_of_pos hw] at b1 b2
  rw [show x - 1 - (y - 1) = x - y by ring] at b1
  rw [show -x - 1 - (-y - 1) = -(x - y) by ring, abs_neg] at b2
  have b3 : |neckStep S₀ x - neckStep S₀ y| ≤ 2 * (K * (|x - y| / (S₀ - 2))) := by
    unfold neckStep
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith
  rw [e, abs_mul]
  calc _ ≤ 1 / (4 * K) * (S₀ - 2) * (2 * (K * (|x - y| / (S₀ - 2)))) := mul_le_mul hS b3 (abs_nonneg _) (by positivity)
    _ = 1 / 2 * |x - y| := by field_simp; norm_num


end Steklov.Realization.Analytic
