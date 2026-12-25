module

public import SteklovLean.Realization.Finite.FourierJacobiWeakIdentity

@[expose] public section

/-! Passage from actual finite-interval weak identities to ALL smooth
compactly supported real tests and the genuine global Lebesgue integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory Function
open scoped Interval ContDiff
namespace SteklovLean.Realization.Finite

theorem fourierJacobi_support_subset (a : ℝ) (φ : ℝ → ℝ) :
    support (fourierJacobi a φ) ⊆ tsupport φ := by
  intro t ht
  by_contra hnot
  have hφ : φ t = 0 := image_eq_zero_of_notMem_tsupport hnot
  have hdφ : deriv (deriv φ) t = 0 := deriv_of_notMem_tsupport
    (fun h => hnot (tsupport_deriv_subset h))
  have he : fourierJacobi a φ t = 0 := by
    simp only [fourierJacobi, radialJacobi, hφ, hdφ, mul_zero, add_zero, sub_zero]
  exact ht he


/-- Actual integrability of the kernel/test pairing. The continuous kernel
need not be integrable over the whole line by itself. -/
theorem fourierJacobi_testPair_integrable (a : ℝ) {K φ : ℝ → ℝ}
    (hK : Continuous K) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => K t * fourierJacobi a φ t) := by
  have hs : HasCompactSupport (fun t => K t * fourierJacobi a φ t) := by
    apply hc.mono'
    intro t ht
    apply fourierJacobi_support_subset a φ
    intro he
    exact ht (by change K t * fourierJacobi a φ t = 0; rw [he, mul_zero])
  exact (hK.mul (fourierJacobi_continuous a hφ)).integrable_of_hasCompactSupport hs

/-- No artificial endpoint conditions remain: compact support DERIVES all
four zero endpoint values after choosing an interval containing the pole. -/
theorem fourierJacobi_global_weak_of_interval (a : ℝ) (K : ℝ → ℝ) (s : ℝ)
    (hinterval : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ l r : ℝ, l ≤ s → s ≤ r →
      φ l = 0 → φ r = 0 → deriv φ l = 0 → deriv φ r = 0 →
      (∫ t in l..r, K t * fourierJacobi a φ t) = φ s)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t : ℝ, K t * fourierJacobi a φ t) = φ s := by
  obtain ⟨R, hR, hsub⟩ := hc.isBounded.subset_ball_lt (|s| + 1) (0 : ℝ)
  rw [Real.ball_eq_Ioo] at hsub
  simp only [zero_sub, zero_add] at hsub
  have hsL : -R ≤ s := by linarith [neg_abs_le s]
  have hsR : s ≤ R := by linarith [le_abs_self s]
  have hzero (t : ℝ) (ht : t ∉ Ioo (-R) R) : φ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hsub h))
  have hdZero (t : ℝ) (ht : t ∉ Ioo (-R) R) : deriv φ t = 0 :=
    deriv_of_notMem_tsupport (fun h => ht (hsub h))
  have hglobal : (∫ t : ℝ, K t * fourierJacobi a φ t) =
      ∫ t in (-R)..R, K t * fourierJacobi a φ t := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro t ht
    have hop : t ∈ support (fourierJacobi a φ) := by
      intro he
      exact ht (by change K t * fourierJacobi a φ t = 0; rw [he, mul_zero])
    have hs := hsub (fourierJacobi_support_subset a φ hop)
    exact ⟨hs.1, hs.2.le⟩
  rw [hglobal]
  exact hinterval φ hφ (-R) R hsL hsR
    (hzero _ (by simp)) (hzero _ (by simp)) (hdZero _ (by simp)) (hdZero _ (by simp))

end SteklovLean.Realization.Finite


