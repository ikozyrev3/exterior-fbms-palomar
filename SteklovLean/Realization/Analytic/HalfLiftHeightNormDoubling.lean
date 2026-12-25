module

public import SteklovLean.Realization.Analytic.ArticleDoublingCentreSeparation
public import SteklovLean.Realization.Analytic.FilledCorrectionArticleCutRadius
public import SteklovLean.Realization.Analytic.PatchPolar

@[expose] public section

/-! For lem:lift: the height norm of the half-centre lift at the cut radius `R = (5/2)√τ` of the doubling. The relation
between `d` and `τ` comes from the finite-doubling data `ExactDoublingCentreOffsets`. The hypothesis `ExactDoublingCentreOffsets` is proved for the balanced data in `Analytic.DoublingInstance` (`pathOffsets`). -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_42978994_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The height norm of the half-centre lift at the cut radius of the doubling** (lem:lift, one half cut as the
source). Assumes the data `ExactDoublingCentreOffsets`, proved for the balanced data in `Analytic.DoublingInstance`, which give `log τ = -coupling/d + O(log(1/d))`. For all
small `d`, with `R = (5/2)√τ(d)`, the lift of every zero-mean datum `f` has height norm at most
`B (1 + |log R|)^n ‖f‖`, and around every other centre at distance at least `g` its norm at scale `r` has the same
bound up to the factor 120. -/
theorem doubling_halfLift_height_norm {ι : Type*} (data : ExactDoublingCentreOffsets ι) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 11 ≤ L)
    (hg0 : 0 < g) (hg : g ≤ 1) :
    ∃ (B : ℝ) (n : ℕ), ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius data d) (hR1 : articleDoublingCutRadius data d ≤ 1),
      ∀ (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (f : CircleMeanZeroC2Jet α),
      (∃ κ : ℝ, articleDoublingCutRadius data d < κ ∧ κ ≤ g / 4 ∧
        κ⁻¹ ≤ B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n ∧
        LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d t.val) (articleDoublingCutRadius data d) κ
          (filledDoublingT d + L) (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖)) ∧
      ∀ t1 θ1 : ℝ, t1 + g / 4 ≤ filledDoublingT d + L →
        (∀ m : ℤ, g ≤ ‖(⟨t1 - filledDoublingA d, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) →
        PatchC2Bound α {z | filledDoublingA d ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
          (fun z => halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (centrePolar t1 θ1 z))
          (120 * (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖)) := by
  have hC0 : 0 ≤ 2 / data.coupling := (div_pos two_pos data.coupling_pos).le
  have hmain := halfLift_height_norm_all_centres hα hα1 hδ hδ1 hL
    (le_max_left 1 (2 * (2 / data.coupling) * (1 + |Real.log (5 / 2)|))) hg0 hg
  obtain ⟨B, n, R0, hR0, hmain⟩ := hmain
  refine ⟨B, n, ?_⟩
  filter_upwards [exact_doubling_inverse_parameter_le_log_waist data, data.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt data (ε := min R0 1) (lt_min hR0 one_pos),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with d hpole hτ hsmall hd
  have hR : 0 < articleDoublingCutRadius data d := realizationArticleCutRadius_pos hτ
  have hR2 : articleDoublingCutRadius data d ≤ min R0 1 := by linarith
  have hR1 : articleDoublingCutRadius data d ≤ 1 := hR2.trans (min_le_right _ _)
  refine ⟨hd.1, hd.2.le, hR, hR1, fun t θ0 hcentre f => ?_⟩
  refine hmain hd.1 hd.2.le t θ0 hcentre hR hR1 (hR2.trans (min_le_left _ _)) ?_ f
  rw [abs_of_pos hd.1]
  rw [one_div] at hpole ⊢
  exact (article_pole_le_cut_log hτ hC0 hpole).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **The height norm of the half-centre lift of the doubling for every admissible number `k` of excluded strips**,
`B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`. The radius is explicit. Assumes the data `ExactDoublingCentreOffsets`, proved for the balanced data in `Analytic.DoublingInstance`. -/
theorem doubling_halfLift_height_norm_at {ι : Type*} (data : ExactDoublingCentreOffsets ι) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L κ0 : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 11 ≤ L)
    (hκ0 : 0 < κ0) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ,
    ∃ (B : ℝ) (n : ℕ), ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius data d) (hR1 : articleDoublingCutRadius data d ≤ 1),
      ∀ (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d),
      ∀ (f : CircleMeanZeroC2Jet α) (k : ℕ),
      B1 * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n1 ≤ Real.exp (5 * k) →
      Real.exp (5 * k) ≤ E * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ e →
      articleDoublingCutRadius data d < filledDoublingScale d t.val * Real.exp (-(5 * k)) ∧ filledDoublingScale d t.val * Real.exp (-(5 * k)) ≤ κ0 ∧
        (filledDoublingScale d t.val * Real.exp (-(5 * k)))⁻¹ ≤ B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n ∧
        LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d t.val)
          (articleDoublingCutRadius data d) (filledDoublingScale d t.val * Real.exp (-(5 * k))) (filledDoublingT d + L)
          (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log (articleDoublingCutRadius data d)|) ^ n * ‖f‖) := by
  have hC0 : 0 ≤ 2 / data.coupling := (div_pos two_pos data.coupling_pos).le
  have hmain := halfLift_height_norm_at hα hα1 hδ hδ1 hL
    (le_max_left 1 (2 * (2 / data.coupling) * (1 + |Real.log (5 / 2)|))) hκ0
  obtain ⟨B1, n1, hB1, hmain⟩ := hmain
  refine ⟨B1, n1, hB1, fun {E} hE e => ?_⟩
  have hmain := hmain hE e
  obtain ⟨B, n, R0, hR0, hmain⟩ := hmain
  refine ⟨B, n, ?_⟩
  filter_upwards [exact_doubling_inverse_parameter_le_log_waist data, data.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt data (ε := min R0 1) (lt_min hR0 one_pos),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with d hpole hτ hsmall hd
  have hR : 0 < articleDoublingCutRadius data d := realizationArticleCutRadius_pos hτ
  have hR2 : articleDoublingCutRadius data d ≤ min R0 1 := by linarith
  have hR1 : articleDoublingCutRadius data d ≤ 1 := hR2.trans (min_le_right _ _)
  refine ⟨hd.1, hd.2.le, hR, hR1, fun t θ0 hcentre f => ?_⟩
  refine hmain hd.1 hd.2.le t θ0 hcentre hR hR1 (hR2.trans (min_le_left _ _)) ?_ f
  rw [abs_of_pos hd.1]
  rw [one_div] at hpole ⊢
  exact (article_pole_le_cut_log hτ hC0 hpole).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


end Steklov.Realization.Analytic
