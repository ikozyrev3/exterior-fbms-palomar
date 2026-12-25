module

public import SteklovLean.Realization.Analytic.ArticleDoublingFullGreenLimit
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfBoundaryPoleDiagonal

@[expose] public section

/-! The diagonal regular value of the article's boundary pole has a large
zero-mode term and a bounded Fourier regularization.  This proves its scaled
limit at a half centre at the level of the explicit boundary-kernel formula.
Identification with the normalized geometric monopole remains separate. -/

noncomputable section
open Filter Topology

namespace Steklov.Realization.Analytic

def doublingBoundaryRegularTerm (a : ℝ) (n : ℕ) : ℝ :=
  1 / ((n + 1 : ℕ) : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + a)

def doublingBoundaryRegularMajorant (n : ℕ) : ℝ :=
  4 / (((n + 1 : ℕ) : ℝ) ^ 2)

theorem summable_doublingBoundaryRegularMajorant :
    Summable doublingBoundaryRegularMajorant := by
  have hs : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2))
  change Summable (fun n : ℕ => (4 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2))
  simpa [div_eq_mul_inv] using hs.mul_left (4 : ℝ)

theorem doublingBoundaryRegularTerm_norm_le (a : ℝ)
    (ha₀ : -(1 / 2 : ℝ) ≤ a) (ha₁ : a ≤ 2) (n : ℕ) :
    ‖doublingBoundaryRegularTerm a n‖ ≤ doublingBoundaryRegularMajorant n := by
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : 1 ≤ k := by dsimp [k]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hkaHalf : k / 2 ≤ k + a := by nlinarith [ha₀, hk1]
  have hka : 0 < k + a := by nlinarith
  have hden : 0 < k * (k + a) := mul_pos hk hka
  have habs : |a| ≤ 2 := abs_le.mpr ⟨by linarith, ha₁⟩
  have hterm : 1 / k - 1 / (k + a) = a / (k * (k + a)) := by
    field_simp [ne_of_gt hk, ne_of_gt hka]
    ring
  have hfirst : |a| / (k * (k + a)) ≤ 2 / (k * (k + a)) :=
    div_le_div_of_nonneg_right habs hden.le
  have hsecond : 2 / (k * (k + a)) ≤ 4 / k ^ 2 := by
    rw [div_le_div_iff₀ hden (sq_pos_of_pos hk)]
    nlinarith [hkaHalf]
  change ‖1 / k - 1 / (k + a)‖ ≤ 4 / k ^ 2
  rw [Real.norm_eq_abs, hterm, abs_div, abs_of_pos hden]
  calc
    |a| / (k * (k + a)) ≤ 2 / (k * (k + a)) := hfirst
    _ ≤ 4 / k ^ 2 := hsecond

theorem summable_doublingBoundaryRegularTerm (a : ℝ)
    (ha₀ : -(1 / 2 : ℝ) ≤ a) (ha₁ : a ≤ 2) :
    Summable (doublingBoundaryRegularTerm a) :=
  summable_doublingBoundaryRegularMajorant.of_norm_bounded
    (doublingBoundaryRegularTerm_norm_le a ha₀ ha₁)

def doublingBoundaryRegularCorrection (a : ℝ) : ℝ :=
  ∑' n : ℕ, doublingBoundaryRegularTerm a n

def doublingBoundaryRegularSeriesBound : ℝ :=
  ∑' n : ℕ, doublingBoundaryRegularMajorant n

theorem doublingBoundaryRegularSeriesBound_nonneg :
    0 ≤ doublingBoundaryRegularSeriesBound := by
  apply tsum_nonneg
  intro n
  change 0 ≤ 4 / (((n + 1 : ℕ) : ℝ) ^ 2)
  positivity

theorem abs_doublingBoundaryRegularCorrection_le (a : ℝ)
    (ha₀ : -(1 / 2 : ℝ) ≤ a) (ha₁ : a ≤ 2) :
    |doublingBoundaryRegularCorrection a| ≤ doublingBoundaryRegularSeriesBound := by
  have hs := summable_doublingBoundaryRegularTerm a ha₀ ha₁
  have hnorm : ‖doublingBoundaryRegularCorrection a‖ ≤
      ∑' n : ℕ, ‖doublingBoundaryRegularTerm a n‖ :=
    norm_tsum_le_tsum_norm hs.norm
  have hmajor : (∑' n : ℕ, ‖doublingBoundaryRegularTerm a n‖) ≤
      doublingBoundaryRegularSeriesBound := by
    exact hs.norm.tsum_mono summable_doublingBoundaryRegularMajorant
      (doublingBoundaryRegularTerm_norm_le a ha₀ ha₁)
  rw [← Real.norm_eq_abs]
  exact hnorm.trans hmajor

/-- The non-logarithmic boundary-kernel correction is uniformly bounded on
the exact positive-genus parameter range. Its angular factor has modulus at
most one, and its coefficients have the summable `O(n⁻²)` majorant already
used for the diagonal regularization. -/
theorem abs_articleBoundaryPoleKernelSeriesCorrection_le (a : ℝ)
    (ha₀ : -(1 / 2 : ℝ) ≤ a) (ha₁ : a ≤ 2)
    (θ : AddCircle (2 * Real.pi)) :
    |Interface.articleBoundaryPoleKernelSeriesCorrection a θ| ≤
      doublingBoundaryRegularSeriesBound := by
  let term : ℕ → ℝ := fun n => doublingBoundaryRegularTerm a n *
    Holder.circleCosine (2 * Real.pi) ((n + 1 : ℕ) : ℤ) θ
  have hbound (n : ℕ) : ‖term n‖ ≤ doublingBoundaryRegularMajorant n := by
    dsimp [term]
    rw [abs_mul]
    have hterm : |doublingBoundaryRegularTerm a n| ≤
        doublingBoundaryRegularMajorant n := by
      rw [← Real.norm_eq_abs]
      exact doublingBoundaryRegularTerm_norm_le a ha₀ ha₁ n
    have hcosAbs : |Holder.circleCosine (2 * Real.pi)
        ((n + 1 : ℕ) : ℤ) θ| ≤ 1 :=
      Holder.abs_circleCosine_le_one (2 * Real.pi)
        ((n + 1 : ℕ) : ℤ) θ
    calc
      |doublingBoundaryRegularTerm a n| *
          |Holder.circleCosine (2 * Real.pi) ((n + 1 : ℕ) : ℤ) θ|
        ≤ doublingBoundaryRegularMajorant n * 1 :=
          mul_le_mul hterm hcosAbs
            (abs_nonneg (Holder.circleCosine (2 * Real.pi)
              ((n + 1 : ℕ) : ℤ) θ)) (by
                dsimp [doublingBoundaryRegularMajorant]
                positivity)
      _ = doublingBoundaryRegularMajorant n := by ring
  have hs : Summable term :=
    summable_doublingBoundaryRegularMajorant.of_norm_bounded hbound
  have hnorm : ‖∑' n : ℕ, term n‖ ≤ ∑' n : ℕ, ‖term n‖ :=
    norm_tsum_le_tsum_norm hs.norm
  have hmajor : (∑' n : ℕ, ‖term n‖) ≤ doublingBoundaryRegularSeriesBound :=
    hs.norm.tsum_mono summable_doublingBoundaryRegularMajorant hbound
  have htsum :
      (∑' n : ℕ, term n) =
        Interface.articleBoundaryPoleKernelSeriesCorrection a θ := by
    simp [term, doublingBoundaryRegularTerm,
      Interface.articleBoundaryPoleKernelSeriesCorrection]
  rw [← Real.norm_eq_abs, ← htsum]
  exact hnorm.trans hmajor

def articleDoublingHalfBoundaryLowerIndex (d : ℝ) : ℝ :=
  filledDoublingC d - Real.sqrt (1 - (filledDoublingC d) ^ 2)

def articleDoublingHalfBoundaryUpperIndex (d : ℝ) : ℝ :=
  filledDoublingC d + Real.sqrt (1 - (filledDoublingC d) ^ 2)

theorem articleDoublingHalfBoundaryIndices_bounds {d : ℝ}
    (hd₀ : 0 < d) (hd : d ≤ 1 / 2) :
    -(1 / 2 : ℝ) ≤ articleDoublingHalfBoundaryLowerIndex d ∧
      articleDoublingHalfBoundaryLowerIndex d ≤ 2 ∧
      -(1 / 2 : ℝ) ≤ articleDoublingHalfBoundaryUpperIndex d ∧
      articleDoublingHalfBoundaryUpperIndex d ≤ 2 := by
  have hc₀ : (1 / 2 : ℝ) ≤ filledDoublingC d := filledDoublingC_lower hd
  have hc₁ : filledDoublingC d ≤ 1 := by
    exact (filledDoublingC_upper hd₀.le).trans (by norm_num)
  have hroot₀ : 0 ≤ Real.sqrt (1 - (filledDoublingC d) ^ 2) := Real.sqrt_nonneg _
  have hroot₁ : Real.sqrt (1 - (filledDoublingC d) ^ 2) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show 1 - (filledDoublingC d) ^ 2 ≤ 1 by nlinarith)
    simpa only [Real.sqrt_one] using h
  unfold articleDoublingHalfBoundaryLowerIndex articleDoublingHalfBoundaryUpperIndex
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem filledDoublingScale_at_boundary {d : ℝ}
    (hd₀ : 0 < d) (hd : d ≤ 1 / 2) :
    filledDoublingScale d (filledDoublingA d) = filledDoublingC d := by
  unfold filledDoublingScale
  rw [filledDoubling_sech_eq hd₀.le hd]
  have hc : Real.cosh (filledDoublingA d) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp

def articleDoublingHalfBoundaryRegularCorrection (d : ℝ) : ℝ :=
  (doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d) +
      doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)) / 2 -
    Real.log (filledDoublingScale d (filledDoublingA d))

theorem abs_articleDoublingHalfBoundaryRegularCorrection_le {d : ℝ}
    (hd₀ : 0 < d) (hd : d ≤ 1 / 2) :
    |articleDoublingHalfBoundaryRegularCorrection d| ≤
      doublingBoundaryRegularSeriesBound + Real.log 2 := by
  obtain ⟨hlow₀, hlow₁, hupp₀, hupp₁⟩ := articleDoublingHalfBoundaryIndices_bounds hd₀ hd
  have hminus := abs_doublingBoundaryRegularCorrection_le
    (articleDoublingHalfBoundaryLowerIndex d) hlow₀ hlow₁
  have hplus := abs_doublingBoundaryRegularCorrection_le
    (articleDoublingHalfBoundaryUpperIndex d) hupp₀ hupp₁
  have havg : |(doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d) +
      doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)) / 2| ≤
      doublingBoundaryRegularSeriesBound := by
    have hsum : |doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d) +
        doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)| ≤
        2 * doublingBoundaryRegularSeriesBound := by
      calc
        _ ≤ |doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d)| +
            |doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)| :=
          abs_add_le _ _
        _ ≤ doublingBoundaryRegularSeriesBound + doublingBoundaryRegularSeriesBound :=
          add_le_add hminus hplus
        _ = 2 * doublingBoundaryRegularSeriesBound := by ring
    calc
      _ = |doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d) +
          doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ doublingBoundaryRegularSeriesBound := by
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by nlinarith [hsum])
  have hc₀ : (1 / 2 : ℝ) ≤ filledDoublingC d := filledDoublingC_lower hd
  have hc₁ : filledDoublingC d ≤ 1 := by
    exact (filledDoublingC_upper hd₀.le).trans (by norm_num)
  unfold articleDoublingHalfBoundaryRegularCorrection
  rw [filledDoublingScale_at_boundary hd₀ hd]
  have hlog₀ : Real.log (1 / 2) ≤ Real.log (filledDoublingC d) :=
    Real.log_le_log (by norm_num) hc₀
  have hlog₁ : Real.log (filledDoublingC d) ≤ 0 := by
    calc
      Real.log (filledDoublingC d) ≤ Real.log 1 :=
        Real.log_le_log (by linarith) hc₁
      _ = 0 := Real.log_one
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog : |Real.log (filledDoublingC d)| ≤ Real.log 2 := by
    rw [abs_le]
    constructor <;> linarith [hlog₀, hlog₁, hloghalf]
  calc
    |(doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d) +
        doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)) / 2 -
        Real.log (filledDoublingC d)| ≤
        |(doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d) +
          doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)) / 2| +
          |Real.log (filledDoublingC d)| := by
      calc
        _ ≤ |((doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryLowerIndex d) +
            doublingBoundaryRegularCorrection (articleDoublingHalfBoundaryUpperIndex d)) / 2) - 0| +
            |0 - Real.log (filledDoublingC d)| := abs_sub_le _ _ _
        _ = _ := by simp [abs_neg]
    _ ≤ doublingBoundaryRegularSeriesBound + Real.log 2 := add_le_add havg hlog

/-- The explicit half-boundary pole regular-value candidate.  The two shifted
Fourier kernels have the same logarithmic singularity; their regular diagonal
corrections are the absolutely convergent series above. -/
def articleDoublingHalfBoundaryRegularConstant (d : ℝ) : ℝ :=
  filledDoublingC d / (2 * d) + articleDoublingHalfBoundaryRegularCorrection d

theorem articleDoublingHalfBoundaryRegularConstant_tendsto :
    Tendsto (fun d : ℝ => d * articleDoublingHalfBoundaryRegularConstant d)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hC := tendsto_filledDoublingC_zero
  have hmain : Tendsto (fun d : ℝ => filledDoublingC d / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) := hC.div_const 2
  have hbound : 0 ≤ doublingBoundaryRegularSeriesBound + Real.log 2 := by
    exact add_nonneg doublingBoundaryRegularSeriesBound_nonneg
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with d hd
    exact hd.le
  have herror : Tendsto (fun d : ℝ => d * articleDoublingHalfBoundaryRegularCorrection d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun d : ℝ =>
        (doublingBoundaryRegularSeriesBound + Real.log 2) * d)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_comm] using hid.const_mul
        (doublingBoundaryRegularSeriesBound + Real.log 2)
    have hlower : Tendsto (fun d : ℝ =>
        -((doublingBoundaryRegularSeriesBound + Real.log 2) * d))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hupper.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
      have hd₀ : 0 < d := by simpa using hd
      have hcorr := abs_articleDoublingHalfBoundaryRegularCorrection_le hd₀ hdsmall
      have hlow := (abs_le.mp hcorr).1
      have hmul := mul_le_mul_of_nonneg_left hlow hd₀.le
      calc
        -((doublingBoundaryRegularSeriesBound + Real.log 2) * d) =
            d * (-(doublingBoundaryRegularSeriesBound + Real.log 2)) := by ring
        _ ≤ d * articleDoublingHalfBoundaryRegularCorrection d := hmul
    · filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
      have hd₀ : 0 < d := by simpa using hd
      have hcorr := abs_articleDoublingHalfBoundaryRegularCorrection_le hd₀ hdsmall
      have hhigh := (abs_le.mp hcorr).2
      have hmul := mul_le_mul_of_nonneg_left hhigh hd₀.le
      calc
        d * articleDoublingHalfBoundaryRegularCorrection d ≤ d *
            (doublingBoundaryRegularSeriesBound + Real.log 2) := hmul
        _ = (doublingBoundaryRegularSeriesBound + Real.log 2) * d := by ring
  have hsum := hmain.add herror
  have heq : (fun d : ℝ => d * articleDoublingHalfBoundaryRegularConstant d) =ᶠ[
      𝓝[>] (0 : ℝ)] (fun d => filledDoublingC d / 2 +
        d * articleDoublingHalfBoundaryRegularCorrection d) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd₀ : 0 < d := by simpa using hd
    simp only [articleDoublingHalfBoundaryRegularConstant]
    field_simp [ne_of_gt hd₀]
  simpa only [add_zero] using (tendsto_congr' heq).mpr hsum

/-- The physical regular value obtained from the exact §4 boundary-pole
diagonal interface, including the boundary scale correction from §7. -/
def articleDoublingHalfBoundaryPhysicalRegularValue
    (P : Interface.ExactDoublingHalfBoundaryPoleRegularDiagonal) (d : ℝ) : ℝ :=
  P.regularDiagonal d - Real.log (filledDoublingScale d (filledDoublingA d))

/-- The §4 regular-diagonal input reduces, after the exact physical boundary
scale correction, to the explicit formula-level candidate. -/
theorem articleDoublingHalfBoundaryPhysicalRegularValue_eq_candidate
    (P : Interface.ExactDoublingHalfBoundaryPoleRegularDiagonal) {d : ℝ}
    (hd₀ : 0 < d) (hd : d ≤ 1 / 2) :
    articleDoublingHalfBoundaryPhysicalRegularValue P d =
      articleDoublingHalfBoundaryRegularConstant d := by
  have hseries (a : ℝ) :
      Interface.articleBoundaryPoleRegularSeriesCorrection a =
        doublingBoundaryRegularCorrection a := by
    rfl
  unfold articleDoublingHalfBoundaryPhysicalRegularValue
  rw [P.regularDiagonal_eq d hd₀ hd]
  unfold articleDoublingHalfBoundaryRegularConstant
    articleDoublingHalfBoundaryRegularCorrection
    articleDoublingHalfBoundaryLowerIndex
    articleDoublingHalfBoundaryUpperIndex
  rw [filledDoublingScale_at_boundary hd₀ hd]
  rw [hseries, hseries]
  ring

/-- Conditional half-boundary diagonal limit after the source §4 interface is
instantiated.  This is still the explicit boundary-pole candidate, not the
geometric matrix entry `K`. -/
theorem articleDoublingHalfBoundaryPhysicalRegularValue_tendsto
    (P : Interface.ExactDoublingHalfBoundaryPoleRegularDiagonal) :
    Tendsto (fun d : ℝ => d * articleDoublingHalfBoundaryPhysicalRegularValue P d)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with d hd
    exact hd.le
  have heq : (fun d : ℝ => d * articleDoublingHalfBoundaryPhysicalRegularValue P d) =ᶠ[
      𝓝[>] (0 : ℝ)] (fun d => d * articleDoublingHalfBoundaryRegularConstant d) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hdsmall
    have hd₀ : 0 < d := by simpa using hd
    rw [articleDoublingHalfBoundaryPhysicalRegularValue_eq_candidate P hd₀ hdsmall]
  exact (tendsto_congr' heq).mpr articleDoublingHalfBoundaryRegularConstant_tendsto


end Steklov.Realization.Analytic
