module

public import SteklovLean.Realization.Analytic.MixedPoles
public import SteklovLean.Realization.Analytic.SheetHeightNorm

@[expose] public section

/-! For lem:sheet: the height norms of the lifts (one hole, conformal scale of the centre) in terms of the height norm on the
sheet with all holes. The annuli around the other centres come from the bounds `OtherCentreBound`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_e6713238_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Points at distance at least `κ` from the centre are at scaled distance at least `k κ` from all its images. -/
theorem mem_exteriorImages_of_holeDist {t c k κ : ℝ} (hk : 0 < k) {p : ℝ × ℝ} (hp : κ ≤ holeDist t c p) :
    axisAffine (-(k * t), -(k * c)) (k, k) p ∈ exteriorImages (2 * Real.pi * k) (k * κ) := by
  intro m
  have h := mul_le_mul_of_nonneg_left (hp.trans (holeDist_le_image t c p m)) hk.le
  refine h.trans (le_of_eq ?_)
  have e : Complex.equivRealProdCLM.symm (axisAffine (-(k * t), -(k * c)) (k, k) p + (0, (m : ℝ) * (2 * Real.pi * k))) =
      (k : ℂ) * (⟨p.1 - t, p.2 - c + (m : ℝ) * (2 * Real.pi)⟩ : ℂ) := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      change -(k * t) + k * p.1 + 0 = k * (p.1 - t)
      ring
    · rw [Complex.im_ofReal_mul]
      change -(k * c) + k * p.2 + (m : ℝ) * (2 * Real.pi * k) = k * (p.2 - c + (m : ℝ) * (2 * Real.pi))
      ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]

section
variable {ι : Type*} {α : ℝ≥0} {δ d g k R S M : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ} {i : ι}

/-- The lift of a full cut. -/
theorem FullLiftHeightBound.sheet (h : FullLiftHeightBound α δ (filledDoublingA d) (τ i) (c i) k R (k * κ i) S u M) (hk : 0 < k)
    (hSh : Sh i = R / k) (hκ : ∀ j, κ j ≤ g / 4) (ho : ∀ j, j ≠ i → OtherCentreBound α d g (τ j) (c j) u M) :
    SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S u M := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j => ?_, h2.restrict fun p hp => ⟨hp.1, hp.2.1, mem_exteriorImages_of_holeDist hk (hp.2.2 i)⟩, h3⟩
  by_cases hij : j = i
  · subst hij
    refine h1.restrict fun z hz => ⟨?_, mul_le_mul_of_nonneg_left hz.2.2 hk.le⟩
    have h4 := hz.2.1
    rw [hSh, div_le_iff₀ hk] at h4
    linarith
  · exact (ho j hij).restrict fun z hz => ⟨hz.1, hz.2.2.trans (hκ j)⟩

/-- The lift of a half cut. -/
theorem LiftHeightBound.sheet (h : LiftHeightBound α δ (filledDoublingA d) (c i) k R (k * κ i) S u M) (hk : 0 < k)
    (hi : τ i = filledDoublingA d) (hS : filledDoublingA d + 11 ≤ S) (hSh : Sh i = R / k) (hκ : ∀ j, κ j ≤ g / 4)
    (ho : ∀ j, j ≠ i → OtherCentreBound α d g (τ j) (c j) u M) :
    SheetHeightBound α δ (filledDoublingA d) τ c Sh κ S u M := by
  obtain ⟨h1, h2, l, w, h3, h4, h5⟩ := h
  refine ⟨fun j => ?_, h2.restrict fun p hp => ⟨hp.1, hp.2.1, ?_⟩, l, w, h3, fun p hp => h4 p (hS.trans hp),
    h5.restrict fun p hp => hS.trans hp⟩
  · by_cases hij : j = i
    · subst hij
      rw [hi]
      refine h1.restrict fun z hz => ⟨?_, ?_, mul_le_mul_of_nonneg_left hz.2.2 hk.le⟩
      · have h6 : filledDoublingA d ≤ filledDoublingA d + Real.exp (-z.1) * Real.cos z.2 := hz.1
        exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ Real.exp (-z.1) * Real.cos z.2) (Real.exp_pos _)
      · have h6 := hz.2.1
        rw [hSh, div_le_iff₀ hk] at h6
        linarith
    · exact (ho j hij).restrict fun z hz => ⟨hz.1, hz.2.2.trans (hκ j)⟩
  · have h6 := hp.2.2 i
    rw [hi] at h6
    exact mem_exteriorImages_of_holeDist hk h6

end


end Steklov.Realization.Analytic
