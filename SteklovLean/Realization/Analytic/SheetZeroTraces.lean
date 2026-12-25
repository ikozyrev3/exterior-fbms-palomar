module

public import SteklovLean.Realization.Analytic.FilledHomogeneousEndNormalization
public import SteklovLean.Realization.Analytic.LogPoleRegularTrace
public import SteklovLean.Realization.Analytic.SheetJetRegular

@[expose] public section

/-! For the uniqueness part of lem:sheet: a homogeneous field, bounded at the end, with zero value and normal traces on all
cuts vanishes. It is paired with the solutions of lem:filled for small bumps. -/

noncomputable section
open scoped NNReal Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic
open Holder Neck

/-- The solutions of lem:filled have `v_t → 0` at the end. -/
theorem filledCorrection_radialD_tendsto {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 →
      |radialD (filledDoublingA d) (filledNativeOmegaCorrection hd hα1 hδ.le hδ1 C U) p| ≤ ε := by
  let E := filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ.le hδ1 C U
  have hlim : Tendsto (fun t : ℝ => Real.exp (-δ * t) * (2 * ‖U‖)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => -δ * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
    simpa using (Real.tendsto_exp_atBot.comp h).mul_const (2 * ‖U‖)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max T (filledDoublingA d + 13), fun p hp => ?_⟩
  have hp1 : T ≤ p.1 := (le_max_left _ _).trans hp
  have hp2 : filledDoublingA d + 13 ≤ p.1 := (le_max_right _ _).trans hp
  have hpa : filledDoublingA d ≤ p.1 := by linarith
  let w : ℝ × ℝ → ℝ := fun q => values (E.val 0) (sheetJetPoint (filledDoublingA d) q)
  have he : (fun t => filledNativeOmegaCorrection hd hα1 hδ.le hδ1 C U (t, p.2)) =ᶠ[𝓝 p.1] fun t => w (t, p.2) := by
    filter_upwards [lt_mem_nhds (show filledDoublingA d + 12 < p.1 by linarith)] with t ht
    have h1 : filledDoublingArticleOmega d (t, p.2) = 1 := filledDoublingArticleOmega_far_height hd0 hd (le_of_lt ht) p.2
    unfold filledNativeOmegaCorrection
    rw [h1, one_mul]
    simp only [filledUnitCoordinateLift, zero_add]
    rfl
  have hr : radialD (filledDoublingA d) (filledNativeOmegaCorrection hd hα1 hδ.le hδ1 C U) p =
      radialD (filledDoublingA d) w p := (he.filter_mono nhdsWithin_le_nhds).derivWithin_eq he.self_of_nhds
  rw [hr, jet_radialD (U := E) (u := w) (fun _ _ => rfl) hpa]
  have hv : values (E.val 1) (sheetJetPoint (filledDoublingA d) p) = Real.exp (-δ * p.1) *
      (values (U.val 1) (sheetJetPoint (filledDoublingA d) p) - δ * values (U.val 0) (sheetJetPoint (filledDoublingA d) p)) := by
    have h := filledCylinderEndC2Jet_radial hα1 (filledDoublingA_nonneg hd) hδ.le hδ1 C U (sheetJetPoint (filledDoublingA d) p)
    have e : (sheetJetPoint (filledDoublingA d) p).1.val = p.1 := halfLineRetraction_eq hpa
    rw [e] at h
    exact h
  rw [hv, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (hT p.1 hp1).le
  have b1 := abs_filledC2HolderJet_values_le U 1 (sheetJetPoint (filledDoublingA d) p)
  have b0 := abs_filledC2HolderJet_values_le U 0 (sheetJetPoint (filledDoublingA d) p)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hδ]
  have := mul_le_mul hδ1 b0 (abs_nonneg _) zero_le_one
  linarith


theorem holeDist_shift (a c t θ : ℝ) (n : ℤ) : holeDist a c (t, θ + n * (2 * Real.pi)) = holeDist a c (t, θ) := by
  have h : Function.Periodic (fun θ => holeDist a c (t, θ)) (2 * Real.pi) := fun θ => by
    simp only [holeDist]
    rw [show θ + 2 * Real.pi - c = θ - c + 2 * Real.pi by ring, wrap_add]
  exact h.int_mul n θ


end Steklov.Realization.Analytic
