module

public import Mathlib.Analysis.Normed.Group.Tannery
public import SteklovLean.Realization.Analytic.ArticleDoublingFullPoleFieldAdapter
public import SteklovLean.Realization.Analytic.ArticleDoublingHalfBoundaryRegularLimit
public import SteklovLean.Realization.Analytic.ArticleDoublingHalfCentreSeparation
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfBoundaryPoleMatrix

@[expose] public section

/-! The positive-genus half/half block of the §4 boundary-pole regular-value
matrix. The conditional harmonic series is handled through its logarithmic
kernel, and only the `O(n⁻²)` remainder is represented by an unconditional
`tsum`. -/

noncomputable section
open Filter Topology

namespace Steklov.Realization.Analytic

/-- The physical half/half regular-value matrix from the exact §4 interface.
Diagonal entries receive the article's physical-radius correction; distinct
entries are the boundary-pole field values at the receiving centres. -/
def articleDoublingHalfBoundaryPhysicalRegularMatrixEntry
    {b : ℕ} (P : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (d : ℝ) (i j : Fin b) : ℝ :=
  if i = j then
    P.diagonal.regularDiagonal d -
      Real.log (filledDoublingScale d (filledDoublingA d))
  else P.regularValue d i j

/-- The exact §7 `Ω_C`-conjugated half/half candidate matrix. Its receiver
weight is the actual article weight at a half centre. -/
def articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix
    {b : ℕ} (P : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (d : ℝ) : Matrix (Fin b) (Fin b) ℝ := fun i j =>
      filledDoublingArticleOmega d (filledDoublingA d, 0) *
        articleDoublingHalfBoundaryPhysicalRegularMatrixEntry P d i j

theorem tendsto_d_mul_of_eventually_abs_le_const
    {C : ℝ} {f : ℝ → ℝ}
    (hbound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), |f d| ≤ C) :
    Tendsto (fun d : ℝ => d * f d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hupper : Tendsto (fun d : ℝ => C * d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [mul_comm] using hid.mul_const C
  have hlower : Tendsto (fun d : ℝ => -(C * d))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hupper.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [hbound, self_mem_nhdsWithin] with d hfd hd
    have hdpos : 0 < d := by simpa using hd
    calc
      -(C * d) = d * (-C) := by ring
      _ ≤ d * f d :=
        mul_le_mul_of_nonneg_left (abs_le.mp hfd).1 hdpos.le
  · filter_upwards [hbound, self_mem_nhdsWithin] with d hfd hd
    have hdpos : 0 < d := by simpa using hd
    calc
      d * f d ≤ d * C :=
        mul_le_mul_of_nonneg_left (abs_le.mp hfd).2 hdpos.le
      _ = C * d := by ring

/-- A uniform bound for the logarithmic term at distinct half centres,
obtained from their positive limiting angular separation. -/
def articleDoublingHalfBoundaryLogEnvelope (δ : ℝ) : ℝ :=
  max |Real.log δ| |Real.log (max (0 : ℝ) Real.pi)| +
    |Real.log (Real.exp Real.pi + Real.pi) + Real.pi / 2 + Real.log 2| +
    |-Real.log (1 - Real.exp (-Real.pi)) + Real.log 2|

/-- Every off-diagonal physical half/half entry has the `c*/2` scaling
limit. The source kernel is split into its zero mode, its logarithmic part,
and two uniformly bounded absolutely convergent corrections. -/
theorem articleDoublingHalfBoundaryPhysicalRegularMatrixEntry_offDiagonal_tendsto
    {b : ℕ} (P : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (i j : Fin b) (hij : i ≠ j) :
    Tendsto (fun d : ℝ => d *
      articleDoublingHalfBoundaryPhysicalRegularMatrixEntry P d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) := by
  obtain ⟨δ, hδ, hangle⟩ :=
    exact_doubling_half_centres_eventually_uniformly_angle_separated
      P.toExactDoublingHalfCentreAngles
  let L := articleDoublingHalfBoundaryLogEnvelope δ
  let S := doublingBoundaryRegularSeriesBound
  let C := L + S
  have hS : 0 ≤ S := by
    dsimp [S, doublingBoundaryRegularSeriesBound]
    apply tsum_nonneg
    intro n
    change 0 ≤ 4 / (((n + 1 : ℕ) : ℝ) ^ 2)
    positivity
  have hC : 0 ≤ C := by
    exact add_nonneg (by
      dsimp [L, articleDoublingHalfBoundaryLogEnvelope]
      positivity) hS
  have hlogBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      |filledGreenLogSingularOnCircle 0 0
        (P.angle d i - P.angle d j)| ≤ L := by
    filter_upwards [hangle] with d hsep
    have hlog := abs_filledGreenLogSingularOnCircle_le_of_angular_gap
      (t := (0 : ℝ)) (s := (0 : ℝ)) (δ := δ) (M := (0 : ℝ))
      (P.angle d i) (P.angle d j) hδ (hsep i j hij) (by norm_num)
    simpa [L, articleDoublingHalfBoundaryLogEnvelope] using hlog
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => le_of_lt hd)
  let rem : ℝ → ℝ := fun d => P.regularValue d i j -
    filledDoublingC d / (2 * d)
  have hremBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), |rem d| ≤ C := by
    filter_upwards [hsmall, hlogBound, hangle, self_mem_nhdsWithin]
      with d hdsmall hlog hsep hpos
    have hdpos : 0 < d := by simpa using hpos
    obtain ⟨hlo₀, hlo₁, hup₀, hup₁⟩ :=
      articleDoublingHalfBoundaryIndices_bounds hdpos hdsmall
    let θ := P.angle d i - P.angle d j
    let alow := articleDoublingHalfBoundaryLowerIndex d
    let aup := articleDoublingHalfBoundaryUpperIndex d
    have hlow := abs_articleBoundaryPoleKernelSeriesCorrection_le
      alow hlo₀ hlo₁ θ
    have hupp := abs_articleBoundaryPoleKernelSeriesCorrection_le
      aup hup₀ hup₁ θ
    have havg : |(Interface.articleBoundaryPoleKernelSeriesCorrection alow θ +
        Interface.articleBoundaryPoleKernelSeriesCorrection aup θ) / 2| ≤ S := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        |Interface.articleBoundaryPoleKernelSeriesCorrection alow θ +
            Interface.articleBoundaryPoleKernelSeriesCorrection aup θ| / 2
          ≤ (|Interface.articleBoundaryPoleKernelSeriesCorrection alow θ| +
              |Interface.articleBoundaryPoleKernelSeriesCorrection aup θ|) / 2 := by
                exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        _ ≤ (S + S) / 2 := by
          exact div_le_div_of_nonneg_right (add_le_add hlow hupp) (by norm_num)
        _ = S := by ring
    have hformula := P.regularValue_eq_offDiagonal_kernel d hdpos hdsmall
      i j hij
    have hremEq : rem d =
        filledGreenLogSingularOnCircle 0 0 θ +
          (Interface.articleBoundaryPoleKernelSeriesCorrection alow θ +
            Interface.articleBoundaryPoleKernelSeriesCorrection aup θ) / 2 := by
      dsimp [rem, θ, alow, aup]
      rw [hformula]
      simp only [articleDoublingHalfBoundaryLowerIndex,
        articleDoublingHalfBoundaryUpperIndex]
      ring
    rw [hremEq]
    calc
      |filledGreenLogSingularOnCircle 0 0 θ +
          (Interface.articleBoundaryPoleKernelSeriesCorrection alow θ +
            Interface.articleBoundaryPoleKernelSeriesCorrection aup θ) / 2|
        ≤ |filledGreenLogSingularOnCircle 0 0 θ| +
            |(Interface.articleBoundaryPoleKernelSeriesCorrection alow θ +
              Interface.articleBoundaryPoleKernelSeriesCorrection aup θ) / 2| :=
                abs_add_le _ _
      _ ≤ L + S := add_le_add hlog havg
      _ = C := by rfl
  have hremScaled : Tendsto (fun d : ℝ => d * rem d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_d_mul_of_eventually_abs_le_const hremBound
  have hzero : Tendsto (fun d : ℝ => filledDoublingC d / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) :=
    tendsto_filledDoublingC_zero.div_const 2
  have hsum := hzero.add hremScaled
  have heq : (fun d : ℝ => d *
      articleDoublingHalfBoundaryPhysicalRegularMatrixEntry P d i j) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun d : ℝ => filledDoublingC d / 2 + d * rem d) := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with d hdsmall hpos
    have hdpos : 0 < d := by simpa using hpos
    have hzeroMode : d * (filledDoublingC d / (2 * d)) =
        filledDoublingC d / 2 := by
      field_simp [ne_of_gt hdpos]
    have hentry : P.regularValue d i j =
        filledDoublingC d / (2 * d) + rem d := by
      dsimp [rem]
      ring
    have hphysical :
        articleDoublingHalfBoundaryPhysicalRegularMatrixEntry P d i j =
          P.regularValue d i j := by
      simp [articleDoublingHalfBoundaryPhysicalRegularMatrixEntry, hij]
    rw [hphysical, hentry]
    calc
      d * (filledDoublingC d / (2 * d) + rem d) =
          d * (filledDoublingC d / (2 * d)) + d * rem d := by ring
      _ = filledDoublingC d / 2 + d * rem d := by rw [hzeroMode]
  simpa only [add_zero] using (tendsto_congr' heq).mpr hsum

/-- The diagonal half/half physical entry has the `c*/2` scaling limit from
the exact §4 regular-diagonal interface and the §7 physical scale. -/
theorem articleDoublingHalfBoundaryPhysicalRegularMatrixEntry_diagonal_tendsto
    {b : ℕ} (P : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (i : Fin b) :
    Tendsto (fun d : ℝ => d *
      articleDoublingHalfBoundaryPhysicalRegularMatrixEntry P d i i)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) := by
  simpa [articleDoublingHalfBoundaryPhysicalRegularMatrixEntry,
    articleDoublingHalfBoundaryPhysicalRegularValue] using
    articleDoublingHalfBoundaryPhysicalRegularValue_tendsto P.diagonal

/-- Every entry of the physical half/half pole matrix has the `c*/2`
scaling limit, including its separately regularized diagonal. -/
theorem articleDoublingHalfBoundaryPhysicalRegularMatrixEntry_tendsto
    {b : ℕ} (P : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (i j : Fin b) :
    Tendsto (fun d : ℝ => d *
      articleDoublingHalfBoundaryPhysicalRegularMatrixEntry P d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) := by
  by_cases hij : i = j
  · simpa [hij] using
      articleDoublingHalfBoundaryPhysicalRegularMatrixEntry_diagonal_tendsto P i
  · exact articleDoublingHalfBoundaryPhysicalRegularMatrixEntry_offDiagonal_tendsto
      P i j hij


/-- The actual `Ω_C`-conjugated half/half entry has the same limit because
the article weight is exactly one at each unit-sphere receiver. -/
theorem articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix_entry_tendsto
    {b : ℕ} (P : Interface.ExactDoublingHalfBoundaryPoleRegularMatrix b)
    (i j : Fin b) :
    Tendsto (fun d : ℝ => d *
      articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix P d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (doublingModelCStar / 2)) := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => le_of_lt hd)
  have heq : (fun d : ℝ => d *
      articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix P d i j) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun d : ℝ => d *
        articleDoublingHalfBoundaryPhysicalRegularMatrixEntry P d i j) := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with d hd hpos
    have hd0 : 0 ≤ d := le_of_lt (by simpa using hpos)
    rw [articleDoublingOmegaConjugatedHalfHalfBoundaryPoleMatrix,
      filledDoublingArticleOmega_boundary hd0 hd, one_mul]
  exact (tendsto_congr' heq).mpr
    (articleDoublingHalfBoundaryPhysicalRegularMatrixEntry_tendsto P i j)


end Steklov.Realization.Analytic
