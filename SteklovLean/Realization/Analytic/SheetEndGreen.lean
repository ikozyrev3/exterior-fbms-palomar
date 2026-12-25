module

public import SteklovLean.Realization.Analytic.FilledHomogeneousEndNormalization
public import SteklovLean.Realization.Analytic.SheetEndCutoff
public import SteklovLean.Realization.Analytic.SheetGreenFormula

@[expose] public section

/-! Green's formula on the whole sheet, with a cutoff at the holes only. -/

noncomputable section
open scoped Topology
open Set Filter
namespace Steklov.Realization.Analytic

theorem sheetWeight_far {d t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (ht : filledDoublingA d + 12 ≤ t) :
    filledDoublingGlobalLogWeight d t = 0 := by
  unfold filledDoublingGlobalLogWeight
  rw [filledDoublingArticleOmega_far_height hd0 hd ht 0, Real.log_one, neg_zero]

theorem sheetDrift_far {d t : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (ht : filledDoublingA d + 12 < t) :
    filledDoublingGlobalDrift d t = 0 := by
  have h : filledDoublingGlobalLogWeight d =ᶠ[𝓝 t] fun _ => 0 :=
    (lt_mem_nhds ht).mono fun s hs => sheetWeight_far hd0 hd (le_of_lt hs)
  unfold filledDoublingGlobalDrift
  rw [h.deriv_eq, deriv_const, mul_zero]

/-- Green's formula for a homogeneous `u`, bounded at the end, and a bounded field `v` with `v_t → 0` and source `g`
vanishing for `t ≥ T₁`. The cutoff `ζ` equals one for `t ≥ T₁` and vanishes near all points where a field is not regular. -/
theorem sheet_end_green {d T1 : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hT1 : filledDoublingA d + 12 < T1)
    {ζ u v g : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζ1 : ∀ t θ, T1 ≤ t → ζ (t, θ) = 1)
    (hreg : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ᶠ q in 𝓝 p, ζ q = 0) ∨ (RegularAt (filledDoublingA d) u p ∧
      RegularAt (filledDoublingA d) v p ∧ ContinuousWithinAt g {q | filledDoublingA d ≤ q.1} p))
    (heq : ∀ p : ℝ × ℝ, filledDoublingA d < p.1 → ζ p = 0 ∨ (filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p = 0 ∧
      (filledDoublingScale d p.1) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0 hd v p = g p))
    (hbd : ∀ θ, ζ (filledDoublingA d, θ) = 0 ∨ (radialD (filledDoublingA d) u (filledDoublingA d, θ) = 0 ∧
      radialD (filledDoublingA d) v (filledDoublingA d, θ) = 0))
    (hζp : ∀ t θ, ζ (t, θ + 2 * Real.pi) = ζ (t, θ)) (hup : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (hvp : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ)) {Mu Mv : ℝ} (hu : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |u p| ≤ Mu)
    (hv : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |v p| ≤ Mv)
    (hvt : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD (filledDoublingA d) v p| ≤ ε)
    (hg : ∀ p : ℝ × ℝ, T1 ≤ p.1 → g p = 0) :
    ∫ t in (filledDoublingA d)..T1, ∫ θ in 0..(2 * Real.pi), sheetWeight d t *
      (fderiv ℝ ζ (t, θ) (1, 0) * crossRadial (filledDoublingA d) u v (t, θ) +
        fderiv ℝ ζ (t, θ) (0, 1) * crossAngular u v (t, θ) + ζ (t, θ) * (u (t, θ) * g (t, θ))) = 0 := by
  refine end_green (by linarith) (V := filledDoublingGlobalPotential d) (sheetWeight_hasDerivAt hd0 hd) hζ hζ1 hreg (fun p hp => ?_)
    hbd hζp hup hvp hu hv hvt hg (fun t ht => sheetDrift_far hd0 hd (hT1.trans_le ht))
    (Cρ := 1) (fun t ht => ?_)
  · rcases hreg p hp.le with h | h
    · exact Or.inl h.self_of_nhds
    · refine (heq p hp).imp id fun he => ⟨?_, ?_⟩
      · rw [jacobi_eq_cylinderOp hd0 hd p (h.1.interior hp), he.1, mul_zero]
      · rw [jacobi_eq_cylinderOp hd0 hd p (h.2.1.interior hp), he.2]
  · rw [abs_of_pos (sheetWeight_pos d t), sheetWeight, sheetWeight_far hd0 hd (hT1.le.trans ht),
      mul_zero, Real.exp_zero]


end Steklov.Realization.Analytic
