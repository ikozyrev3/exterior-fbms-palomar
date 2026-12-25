module

public import Mathlib.Analysis.Normed.Group.Tannery
public import SteklovLean.Realization.Analytic.ArticleDoublingFullPoleFieldAdapter

@[expose] public section

/-! The raw full/half block of the positive-genus doubling pole matrix.

The source pole is the article's boundary field `P_ϑ` from `def:poles`,
defined by its exact Fourier series. At full centres its zero mode gives
`1/2`; a uniform summable bound on the nonzero modes makes their scaled
contribution vanish. This module does not identify the raw field with the
normalized geometric monopole matrix `K`.
-/

noncomputable section

namespace Steklov.Realization.Analytic
open Filter Topology Holder Neck

/-- The `n`th nonzero Fourier coefficient of the article boundary pole
`P_ϑ`, indexed here by `n=0` for the article's mode `k=1`. -/
def articleDoublingBoundaryPoleMode (c d a t : ℝ) (n : ℕ) : ℝ :=
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  Real.exp (-k * (t - a)) * (k + zeroField t) / filledModeDenominator k c d

/-- The nonzero Fourier tail of the article boundary pole at receiver height
`t` and relative angle `ψ`. -/
def articleDoublingBoundaryPoleHigherSum (c d a t : ℝ)
    (ψ : AddCircle (2 * Real.pi)) : ℝ :=
  ∑' n : ℕ, articleDoublingBoundaryPoleMode c d a t n *
    circleCosine (2 * Real.pi) (n + 1) ψ

/-- The exact §4 Fourier formula for the article boundary pole `P_ϑ`, with
the boundary source angle represented by the relative circle coordinate. -/
def articleDoublingBoundaryPoleField (c d a t : ℝ)
    (ψ : AddCircle (2 * Real.pi)) : ℝ :=
  zeroField t / (2 * d) - articleDoublingBoundaryPoleHigherSum c d a t ψ

def articleDoublingBoundaryPoleMajorant (n : ℕ) : ℝ :=
  2 * Real.exp (-((n + 1 : ℕ) : ℝ))

theorem summable_articleDoublingBoundaryPoleMajorant :
    Summable articleDoublingBoundaryPoleMajorant := by
  have hbase : Summable (fun n : ℕ => Real.exp (-1 * (n : ℝ))) := by
    simpa only [pow_zero, one_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 0 (r := 1) (by norm_num))
  have hshift : Summable (fun n : ℕ =>
      Real.exp (-1 * ((n + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 1).mpr hbase
  have hshift' : Summable (fun n : ℕ =>
      Real.exp (-((n + 1 : ℕ) : ℝ))) := by
    apply hshift.congr
    intro n
    congr 1
    push_cast
    ring
  change Summable (fun n : ℕ => 2 * Real.exp (-((n + 1 : ℕ) : ℝ)))
  exact hshift'.mul_left 2

theorem abs_articleDoublingBoundaryPoleMode_le_majorant
    {c d a t : ℝ} (hc : 1 / 2 ≤ c) (hd : d ≤ 1 / 2)
    (ht : a + 1 ≤ t) (n : ℕ) :
    |articleDoublingBoundaryPoleMode c d a t n| ≤
      Real.exp (-((n + 1 : ℕ) : ℝ)) * (2 / ((n + 1 : ℕ) : ℝ)) := by
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hk : 1 ≤ k := by
    dsimp [k]
    exact_mod_cast Nat.le_add_left 1 n
  have hk0 : 0 ≤ k := le_trans (by norm_num : (0 : ℝ) ≤ 1) hk
  have hden : k ^ 2 ≤ filledModeDenominator k c d :=
    filledModeDenominator_lower hk hc hd
  have hden0 : 0 < filledModeDenominator k c d := by
    have : 0 < k ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hk)
    exact lt_of_lt_of_le this hden
  have hzero : |zeroField t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have hnum : |k + zeroField t| ≤ 2 * k := by
    calc
      |k + zeroField t| ≤ |k| + |zeroField t| := abs_add_le _ _
      _ = k + |zeroField t| := by rw [abs_of_nonneg hk0]
      _ ≤ 2 * k := by linarith
  have hratio : |k + zeroField t| / filledModeDenominator k c d ≤ 2 / k := by
    rw [div_le_div_iff₀ hden0 (lt_of_lt_of_le (by norm_num) hk)]
    have hleft : |k + zeroField t| * k ≤ 2 * k ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hnum hk0
      nlinarith
    have hright : 2 * k ^ 2 ≤ 2 * filledModeDenominator k c d := by nlinarith
    nlinarith
  have hgap : 1 ≤ t - a := by linarith
  have hexp : Real.exp (-k * (t - a)) ≤ Real.exp (-k) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmode : |articleDoublingBoundaryPoleMode c d a t n| =
      Real.exp (-k * (t - a)) *
        (|k + zeroField t| / filledModeDenominator k c d) := by
    change |Real.exp (-k * (t - a)) * (k + zeroField t) /
        filledModeDenominator k c d| = _
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden0]
    ring
  rw [hmode]
  calc
    Real.exp (-k * (t - a)) *
        (|k + zeroField t| / filledModeDenominator k c d)
      ≤ Real.exp (-k * (t - a)) * (2 / k) :=
        mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
    _ ≤ Real.exp (-k) * (2 / k) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = Real.exp (-((n + 1 : ℕ) : ℝ)) * (2 / ((n + 1 : ℕ) : ℝ)) := by
        dsimp [k]

theorem abs_articleDoublingBoundaryPoleTerm_le_majorant
    {c d a t : ℝ} (hc : 1 / 2 ≤ c) (hd : d ≤ 1 / 2)
    (ht : a + 1 ≤ t) (ψ : AddCircle (2 * Real.pi)) (n : ℕ) :
    |articleDoublingBoundaryPoleMode c d a t n *
        circleCosine (2 * Real.pi) (n + 1) ψ| ≤
      articleDoublingBoundaryPoleMajorant n := by
  have hm := abs_articleDoublingBoundaryPoleMode_le_majorant hc hd ht n
  have hcoss := Holder.abs_circleCosine_le_one (2 * Real.pi) (n + 1) ψ
  rw [abs_mul]
  calc
    |articleDoublingBoundaryPoleMode c d a t n| *
        |circleCosine (2 * Real.pi) (n + 1) ψ|
      ≤ (Real.exp (-((n + 1 : ℕ) : ℝ)) *
          (2 / ((n + 1 : ℕ) : ℝ))) * 1 :=
        mul_le_mul hm hcoss (abs_nonneg _) (by positivity)
    _ ≤ 2 * Real.exp (-((n + 1 : ℕ) : ℝ)) := by
      have hk : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
      have hdiv : 2 / ((n + 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
        nlinarith
      calc
        _ = Real.exp (-((n + 1 : ℕ) : ℝ)) * (2 / ((n + 1 : ℕ) : ℝ)) := by
          simp only [mul_one]
        _ ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)
        _ = articleDoublingBoundaryPoleMajorant n := by
          simp [articleDoublingBoundaryPoleMajorant, mul_comm]

/-- Once the receiver is one unit beyond the boundary, the entire nonzero
Fourier tail of the boundary pole is bounded uniformly in its angular
coordinate and in the doubling parameter. -/
theorem abs_articleDoublingBoundaryPoleHigherSum_le
    {c d a t : ℝ} (hc : 1 / 2 ≤ c) (hd : d ≤ 1 / 2)
    (ht : a + 1 ≤ t) (ψ : AddCircle (2 * Real.pi)) :
    |articleDoublingBoundaryPoleHigherSum c d a t ψ| ≤
      (∑' n : ℕ, articleDoublingBoundaryPoleMajorant n) := by
  let term : ℕ → ℝ := fun n => articleDoublingBoundaryPoleMode c d a t n *
    circleCosine (2 * Real.pi) (n + 1) ψ
  have hbound (n : ℕ) : ‖term n‖ ≤ articleDoublingBoundaryPoleMajorant n := by
    rw [Real.norm_eq_abs]
    exact abs_articleDoublingBoundaryPoleTerm_le_majorant hc hd ht ψ n
  have hsum : Summable term :=
    summable_articleDoublingBoundaryPoleMajorant.of_norm_bounded hbound
  have hnorm : ‖∑' n : ℕ, term n‖ ≤ ∑' n : ℕ, ‖term n‖ :=
    norm_tsum_le_tsum_norm hsum.norm
  have hseries : (∑' n : ℕ, ‖term n‖) ≤
      ∑' n : ℕ, articleDoublingBoundaryPoleMajorant n :=
    hsum.norm.tsum_mono summable_articleDoublingBoundaryPoleMajorant hbound
  rw [Real.norm_eq_abs] at hnorm
  have htail : articleDoublingBoundaryPoleHigherSum c d a t ψ = ∑' n : ℕ, term n := by
    rfl
  rw [htail]
  exact hnorm.trans hseries

theorem articleDoublingBoundaryPoleMajorant_nonneg :
    0 ≤ (∑' n : ℕ, articleDoublingBoundaryPoleMajorant n) := by
  apply tsum_nonneg
  intro n
  simp only [articleDoublingBoundaryPoleMajorant]
  positivity

/-- The exact full-centre height tends to infinity, so the zero mode of the
article boundary pole contributes `1/2` after scaling by `d`; the uniformly
bounded nonzero-mode sum contributes zero. -/
theorem articleDoublingBoundaryPoleField_fullCentre_tendsto
    {γ : ℕ}
    (centres : Interface.ExactDoublingCentreOffsets (Fin γ))
    (j : Fin γ) (relativeAngle : ℝ → AddCircle (2 * Real.pi)) :
    Tendsto
      (fun d : ℝ => d * articleDoublingBoundaryPoleField
        (filledDoublingC d) d (filledDoublingA d)
        (articleDoublingFullCentreHeight centres d j) (relativeAngle d))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  let s : ℝ → ℝ := fun d => articleDoublingFullCentreHeight centres d j
  let tail : ℝ → ℝ := fun d => articleDoublingBoundaryPoleHigherSum
    (filledDoublingC d) d (filledDoublingA d) (s d) (relativeAngle d)
  have hheight : Tendsto s (𝓝[>] (0 : ℝ)) atTop := by
    simpa [s] using tendsto_articleDoublingFullCentreHeight_atTop centres j
  have hzero : Tendsto (fun d : ℝ => zeroField (s d) / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    simpa using (Neck.tendsto_zeroField_atTop.comp hheight).div_const 2
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => hd.le)
  have hfar := eventually_articleDoublingFullCentreHeight_ge_A_add_twelve
    centres j
  have htailBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      |tail d| ≤ ∑' n : ℕ, articleDoublingBoundaryPoleMajorant n := by
    filter_upwards [hsmall, hfar] with d hd hsd
    exact abs_articleDoublingBoundaryPoleHigherSum_le
      (filledDoublingC_lower hd) hd (by dsimp [s] at hsd ⊢; linarith)
      (relativeAngle d)
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  let B : ℝ := ∑' n : ℕ, articleDoublingBoundaryPoleMajorant n
  have hB : 0 ≤ B := by
    exact articleDoublingBoundaryPoleMajorant_nonneg
  have hupper : Tendsto (fun d : ℝ => d * B)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_mul, mul_zero] using hid.mul_const B
  have hlower : Tendsto (fun d : ℝ => -(d * B))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_mul, mul_zero, neg_zero] using hupper.neg
  have htailScaled : Tendsto (fun d : ℝ => d * tail d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [self_mem_nhdsWithin, htailBound] with d hd hbound
      have hdpos : 0 < d := by simpa using hd
      calc
        -(d * B) = d * (-B) := by ring
        _ ≤ d * tail d :=
          mul_le_mul_of_nonneg_left (abs_le.mp hbound).1 hdpos.le
    · filter_upwards [self_mem_nhdsWithin, htailBound] with d hd hbound
      have hdpos : 0 < d := by simpa using hd
      exact mul_le_mul_of_nonneg_left (abs_le.mp hbound).2 hdpos.le
  have hdecomp :
      (fun d : ℝ => d * articleDoublingBoundaryPoleField
          (filledDoublingC d) d (filledDoublingA d) (s d) (relativeAngle d)) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun d => zeroField (s d) / 2 - d * tail d) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hdpos : 0 < d := by simpa using hd
    simp only [articleDoublingBoundaryPoleField, tail]
    field_simp [hdpos.ne']
  have hsum : Tendsto (fun d : ℝ => zeroField (s d) / 2 - d * tail d)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    simpa using hzero.sub htailScaled
  exact (tendsto_congr' hdecomp).mpr hsum

/-- The raw §4 block with full-centre receivers as rows and boundary poles at
the exact half-centres as columns. -/
noncomputable def articleDoublingFullHalfBoundaryPoleFieldMatrix
    {γ b : ℕ}
    (centres : Interface.ExactDoublingCentreOffsets (Fin γ))
    (fullAngles : Interface.ExactDoublingFullCentreAngles γ)
    (halfAngles : Interface.ExactDoublingHalfCentreAngles b) (d : ℝ) :
    Matrix (Fin γ) (Fin b) ℝ := fun j i =>
      articleDoublingBoundaryPoleField (filledDoublingC d) d
        (filledDoublingA d) (articleDoublingFullCentreHeight centres d j)
        (fullAngles.angle d j - halfAngles.angle d i)

/-- Each raw full/half boundary-pole entry has the `1/2` limit from
`prop:matrixdouble`. The result is for the exact Fourier field and is not the
geometric regular-constant entry without the §7 monopole identification. -/
theorem articleDoublingFullHalfBoundaryPoleFieldMatrix_entry_tendsto
    {γ b : ℕ}
    (centres : Interface.ExactDoublingCentreOffsets (Fin γ))
    (fullAngles : Interface.ExactDoublingFullCentreAngles γ)
    (halfAngles : Interface.ExactDoublingHalfCentreAngles b)
    (j : Fin γ) (i : Fin b) :
    Tendsto (fun d : ℝ => d *
      articleDoublingFullHalfBoundaryPoleFieldMatrix centres fullAngles halfAngles d j i)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  simpa [articleDoublingFullHalfBoundaryPoleFieldMatrix] using
    articleDoublingBoundaryPoleField_fullCentre_tendsto centres j
      (fun d => fullAngles.angle d j - halfAngles.angle d i)


/-- The §7 conjugated field generated by a half-boundary pole.  The weight is
evaluated at the receiving full-centre height; the source boundary field is
the exact §4 Fourier pole. -/
noncomputable def articleDoublingOmegaConjugatedBoundaryPoleField
    (d t : ℝ) (ψ : AddCircle (2 * Real.pi)) : ℝ :=
  filledDoublingArticleOmega d (t, 0) *
    articleDoublingBoundaryPoleField (filledDoublingC d) d
      (filledDoublingA d) t ψ

/-- The full/half block after the article's `Ω_C` conjugation. -/
noncomputable def articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix
    {γ b : ℕ}
    (centres : Interface.ExactDoublingCentreOffsets (Fin γ))
    (fullAngles : Interface.ExactDoublingFullCentreAngles γ)
    (halfAngles : Interface.ExactDoublingHalfCentreAngles b) (d : ℝ) :
    Matrix (Fin γ) (Fin b) ℝ := fun j i =>
      articleDoublingOmegaConjugatedBoundaryPoleField d
        (articleDoublingFullCentreHeight centres d j)
        (fullAngles.angle d j - halfAngles.angle d i)

/-- At a receiving full centre the article weight is eventually one, so the
conjugated boundary-pole entries have the same `1/2` limit as the raw §4
Fourier fields. -/
theorem articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix_entry_tendsto
    {γ b : ℕ}
    (centres : Interface.ExactDoublingCentreOffsets (Fin γ))
    (fullAngles : Interface.ExactDoublingFullCentreAngles γ)
    (halfAngles : Interface.ExactDoublingHalfCentreAngles b)
    (j : Fin γ) (i : Fin b) :
    Tendsto (fun d : ℝ => d *
      articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix
        centres fullAngles halfAngles d j i)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => le_of_lt hd)
  have hfar := eventually_articleDoublingFullCentreHeight_ge_A_add_twelve
    centres j
  have heq : (fun d : ℝ => d *
      articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix
        centres fullAngles halfAngles d j i) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun d : ℝ => d *
        articleDoublingFullHalfBoundaryPoleFieldMatrix
          centres fullAngles halfAngles d j i) := by
    filter_upwards [hsmall, hfar, self_mem_nhdsWithin] with d hd hheight hpos
    have hd0 : 0 ≤ d := le_of_lt (by simpa using hpos)
    rw [articleDoublingOmegaConjugatedFullHalfBoundaryPoleFieldMatrix,
      articleDoublingOmegaConjugatedBoundaryPoleField,
      filledDoublingArticleOmega_far_height hd0 hd hheight 0,
      one_mul, articleDoublingFullHalfBoundaryPoleFieldMatrix]
  exact (tendsto_congr' heq).mpr
    (articleDoublingFullHalfBoundaryPoleFieldMatrix_entry_tendsto
      centres fullAngles halfAngles j i)


/-- The opposite mixed block samples a full pole at a boundary receiver.
There the actual article weight is exactly one, by its unit-sphere
normalization. -/
noncomputable def articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix
    {γ b : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (H : Interface.ExactDoublingHalfCentreAngles b) (d : ℝ) :
    Matrix (Fin b) (Fin γ) ℝ := fun i j =>
      articleDoublingOmegaConjugatedFullPoleField P d j
        (filledDoublingA d) (H.angle d i)

/-- The conjugated half/full block has the same scaling limit as the raw
full-pole block because every receiver is on the unit-sphere boundary. -/
theorem articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix_entry_tendsto
    {γ b : ℕ} (P : Interface.ExactDoublingFullPoleFieldFamily γ)
    (H : Interface.ExactDoublingHalfCentreAngles b) (i : Fin b) (j : Fin γ) :
    Tendsto (fun d : ℝ => d *
      articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix P H d i j)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 := by
    have h : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), d < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun _ hd => le_of_lt hd)
  have heq : (fun d : ℝ => d *
      articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix P H d i j) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun d : ℝ => d * articleDoublingHalfFullPoleFieldMatrix P H d i j) := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with d hd hpos
    have hd0 : 0 ≤ d := le_of_lt (by simpa using hpos)
    rw [articleDoublingOmegaConjugatedHalfFullPoleFieldMatrix,
      articleDoublingOmegaConjugatedFullPoleField,
      filledDoublingArticleOmega_boundary hd0 hd, one_mul,
      articleDoublingHalfFullPoleFieldMatrix]
  exact (tendsto_congr' heq).mpr
    (articleDoublingHalfFullPoleFieldMatrix_entry_tendsto P H i j)


end Steklov.Realization.Analytic
