module

public import SteklovLean.Realization.Analytic.FlatGraphFluxTraceRemainder

@[expose] public section

/-! A quantitative full-centre current expansion around a nonzero base graph.
The minimal-base flux cancellation is kept as an explicit hypothesis in the
circle theorem; the pointwise expansion itself is unconditional. -/
noncomputable section
open MeasureTheory
namespace Steklov.Realization.Analytic

local instance localInstance_d04add9a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The full-centre current paired with a cut normal, evaluated at a graph
gradient. -/
def fullCentreVectorGraphFlux (p k n : FullCentrePlane) : ℝ :=
  fullCentreGraphFluxDensity (‖p‖^2) (inner ℝ k n)
    (inner ℝ p k) (inner ℝ p n)

/-- The central second difference of the full-centre graph current about an
arbitrary base gradient. -/
def fullCentreVectorBaseCentralDifference
    (base increment k n : FullCentrePlane) : ℝ :=
  fullCentreVectorGraphFlux (base + increment) k n +
    fullCentreVectorGraphFlux (base - increment) k n -
      2 * fullCentreVectorGraphFlux base k n

/-- The scalar Taylor remainder after the constant and quadratic terms of the
full-centre graph current. -/
def fullCentreVectorCurrentTaylorRemainder
    (p k n : FullCentrePlane) : ℝ :=
  fullCentreVectorGraphFlux p k n - inner ℝ k n -
    (‖p‖^2 / 2) * inner ℝ k n + inner ℝ p k * inner ℝ p n

theorem fullCentreVectorCurrentTaylorRemainder_identity
    (p k n : FullCentrePlane) :
    fullCentreVectorCurrentCentralDifference p k n -
        fullCentreVectorQuadraticFlux p k n =
      2 * fullCentreVectorCurrentTaylorRemainder p k n := by
  unfold fullCentreVectorCurrentCentralDifference fullCentreVectorQuadraticFlux
    fullCentreVectorCurrentTaylorRemainder fullCentreVectorGraphFlux
  unfold fullCentreGraphFluxCentralDifference fullCentreGraphFluxQuadraticTerm
    fullCentreGraphFluxDensity
  ring

/-- For unit Killing and cut vectors, the pointwise Taylor remainder is bounded
by the fourth power of the gradient norm. -/
theorem fullCentreVectorCurrentTaylorRemainder_abs_le
    (p k n : FullCentrePlane) (hk : ‖k‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    |fullCentreVectorCurrentTaylorRemainder p k n| ≤ ‖p‖^4 := by
  have h := fullCentreGraphFluxCentralDifference_error_of_unit_vectors p k n hk hn
  have h' : |fullCentreVectorCurrentCentralDifference p k n -
      fullCentreVectorQuadraticFlux p k n| ≤ 2 * ‖p‖^4 := by
    calc
      _ ≤ 2 * (‖p‖^2)^2 := by
        simpa [fullCentreVectorCurrentCentralDifference,
          fullCentreVectorQuadraticFlux] using h
      _ = 2 * ‖p‖^4 := by ring
  rw [fullCentreVectorCurrentTaylorRemainder_identity] at h'
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h'
  nlinarith [h']

/-- A central difference about a nonzero base has the same quadratic term as
the zero-base difference. The error is bounded using the exact pointwise
fourth-order Taylor remainder. -/
theorem fullCentreVectorBaseCentralDifference_sub_quadratic_abs_le
    (base increment k n : FullCentrePlane)
    (hk : ‖k‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    |fullCentreVectorBaseCentralDifference base increment k n -
        fullCentreVectorQuadraticFlux increment k n| ≤
      18 * (‖base‖^4 + ‖increment‖^4) := by
  have hnorm : ‖base + increment‖^2 + ‖base - increment‖^2 -
      2 * ‖base‖^2 = 2 * ‖increment‖^2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hnormMul :
      (‖base + increment‖^2 + ‖base - increment‖^2 - 2 * ‖base‖^2) *
          inner ℝ k n = (2 * ‖increment‖^2) * inner ℝ k n :=
    congrArg (fun x : ℝ => x * inner ℝ k n) hnorm
  have hpkAdd : inner ℝ (base + increment) k =
      inner ℝ base k + inner ℝ increment k := inner_add_left _ _ _
  have hpkSub : inner ℝ (base - increment) k =
      inner ℝ base k - inner ℝ increment k := inner_sub_left _ _ _
  have hpnAdd : inner ℝ (base + increment) n =
      inner ℝ base n + inner ℝ increment n := inner_add_left _ _ _
  have hpnSub : inner ℝ (base - increment) n =
      inner ℝ base n - inner ℝ increment n := inner_sub_left _ _ _
  have hidentity :
      fullCentreVectorBaseCentralDifference base increment k n -
          fullCentreVectorQuadraticFlux increment k n =
        fullCentreVectorCurrentTaylorRemainder (base + increment) k n +
          fullCentreVectorCurrentTaylorRemainder (base - increment) k n -
            2 * fullCentreVectorCurrentTaylorRemainder base k n := by
    unfold fullCentreVectorBaseCentralDifference fullCentreVectorCurrentTaylorRemainder
      fullCentreVectorQuadraticFlux fullCentreGraphFluxQuadraticTerm
    rw [hpkAdd, hpkSub, hpnAdd, hpnSub]
    nlinarith [hnorm, hnormMul]
  have hbase : |fullCentreVectorCurrentTaylorRemainder base k n| ≤ ‖base‖^4 :=
    fullCentreVectorCurrentTaylorRemainder_abs_le base k n hk hn
  have hadd : (‖base‖ + ‖increment‖)^4 ≤
      8 * (‖base‖^4 + ‖increment‖^4) := by
    have hx := norm_nonneg base
    have hy := norm_nonneg increment
    have hsq : (‖base‖ + ‖increment‖)^2 ≤
        2 * (‖base‖^2 + ‖increment‖^2) := by nlinarith [sq_nonneg (‖base‖ - ‖increment‖)]
    have hsq2 : (‖base‖^2 + ‖increment‖^2)^2 ≤
        2 * (‖base‖^4 + ‖increment‖^4) := by
      nlinarith [sq_nonneg (‖base‖^2 - ‖increment‖^2)]
    calc
      (‖base‖ + ‖increment‖)^4 = ((‖base‖ + ‖increment‖)^2)^2 := by ring
      _ ≤ (2 * (‖base‖^2 + ‖increment‖^2))^2 := by gcongr
      _ = 4 * (‖base‖^2 + ‖increment‖^2)^2 := by ring
      _ ≤ 8 * (‖base‖^4 + ‖increment‖^4) := by nlinarith
  have hplus : |fullCentreVectorCurrentTaylorRemainder (base + increment) k n| ≤
      8 * (‖base‖^4 + ‖increment‖^4) := by
    calc
      _ ≤ ‖base + increment‖^4 :=
        fullCentreVectorCurrentTaylorRemainder_abs_le (base + increment) k n hk hn
      _ ≤ (‖base‖ + ‖increment‖)^4 := by
        gcongr
        exact norm_add_le base increment
      _ ≤ _ := hadd
  have hminus : |fullCentreVectorCurrentTaylorRemainder (base - increment) k n| ≤
      8 * (‖base‖^4 + ‖increment‖^4) := by
    calc
      _ ≤ ‖base - increment‖^4 :=
        fullCentreVectorCurrentTaylorRemainder_abs_le (base - increment) k n hk hn
      _ ≤ (‖base‖ + ‖increment‖)^4 := by
        gcongr
        exact norm_sub_le base increment
      _ ≤ _ := hadd
  rw [hidentity]
  calc
    |fullCentreVectorCurrentTaylorRemainder (base + increment) k n +
        fullCentreVectorCurrentTaylorRemainder (base - increment) k n -
          2 * fullCentreVectorCurrentTaylorRemainder base k n|
        ≤ |fullCentreVectorCurrentTaylorRemainder (base + increment) k n| +
          |fullCentreVectorCurrentTaylorRemainder (base - increment) k n| +
            2 * |fullCentreVectorCurrentTaylorRemainder base k n| := by
              calc
                _ = |fullCentreVectorCurrentTaylorRemainder (base + increment) k n +
                    fullCentreVectorCurrentTaylorRemainder (base - increment) k n +
                    (-2) * fullCentreVectorCurrentTaylorRemainder base k n| := by
                      congr 1
                      ring
                _ ≤ _ := by
                  calc
                    _ ≤ |fullCentreVectorCurrentTaylorRemainder (base + increment) k n +
                        fullCentreVectorCurrentTaylorRemainder (base - increment) k n| +
                          |(-2) * fullCentreVectorCurrentTaylorRemainder base k n| := abs_add_le _ _
                    _ ≤ _ := by
                      exact add_le_add (abs_add_le _ _) (by simp)
    _ ≤ 8 * (‖base‖^4 + ‖increment‖^4) +
        8 * (‖base‖^4 + ‖increment‖^4) + 2 * ‖base‖^4 := by
          exact add_le_add (add_le_add hplus hminus)
            (mul_le_mul_of_nonneg_left hbase (by norm_num))
    _ ≤ 18 * (‖base‖^4 + ‖increment‖^4) := by nlinarith [sq_nonneg ‖base‖]


set_option maxHeartbeats 500000

/-- The exact full-centre current is Lipschitz in the gradient, with a
gradient-weighted modulus. The estimate is global and assumes only unit cut
and Killing vectors. -/
theorem fullCentreVectorGraphFlux_sub_abs_le
    (p q k n : FullCentrePlane) (hk : ‖k‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    |fullCentreVectorGraphFlux p k n - fullCentreVectorGraphFlux q k n| ≤
      3 * ‖p - q‖ * (‖p‖ + ‖q‖) := by
  let wp : ℝ := Real.sqrt (1 + ‖p‖^2)
  let wq : ℝ := Real.sqrt (1 + ‖q‖^2)
  have hwp2 : wp^2 = 1 + ‖p‖^2 := by
    dsimp [wp]
    rw [Real.sq_sqrt]
    positivity
  have hwq2 : wq^2 = 1 + ‖q‖^2 := by
    dsimp [wq]
    rw [Real.sq_sqrt]
    positivity
  have hwp0 : 0 ≤ wp := by positivity
  have hwq0 : 0 ≤ wq := by positivity
  have hwpPos : 0 < wp := by dsimp [wp]; positivity
  have hwqPos : 0 < wq := by dsimp [wq]; positivity
  have hwp1 : 1 ≤ wp := by nlinarith [hwp2]
  have hwq1 : 1 ≤ wq := by nlinarith [hwq2]
  have hwpNorm : ‖p‖ ≤ wp := by nlinarith [hwp2, norm_nonneg p]
  have hwqNorm : ‖q‖ ≤ wq := by nlinarith [hwq2, norm_nonneg q]
  have hsumPos : 0 < wp + wq := by positivity
  have hsum2 : 2 ≤ wp + wq := by linarith
  have hnormSqDiff : |‖p‖^2 - ‖q‖^2| ≤
      ‖p - q‖ * (‖p‖ + ‖q‖) := by
    have hfactor : ‖p‖^2 - ‖q‖^2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
    rw [hfactor, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg q))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le p q)
      (add_nonneg (norm_nonneg p) (norm_nonneg q))
  have hrootProduct : (wp - wq) * (wp + wq) = ‖p‖^2 - ‖q‖^2 := by
    nlinarith [hwp2, hwq2]
  have hrootDiff : |wp - wq| =
      |‖p‖^2 - ‖q‖^2| / (wp + wq) := by
    calc
      |wp - wq| = |(wp - wq) * (wp + wq)| / (wp + wq) := by
        rw [abs_mul, abs_of_pos hsumPos]
        field_simp
      _ = |‖p‖^2 - ‖q‖^2| / (wp + wq) := by rw [hrootProduct]
  have hrootBound : |wp - wq| ≤
      (‖p - q‖ * (‖p‖ + ‖q‖)) / 2 := by
    calc
      |wp - wq| = |‖p‖^2 - ‖q‖^2| / (wp + wq) := hrootDiff
      _ ≤ |‖p‖^2 - ‖q‖^2| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hsum2
      _ ≤ (‖p - q‖ * (‖p‖ + ‖q‖)) / 2 := by
        gcongr
  have hkn : |inner ℝ k n| ≤ 1 := by
    calc
      |inner ℝ k n| ≤ ‖k‖ * ‖n‖ := abs_real_inner_le_norm k n
      _ ≤ 1 * 1 := mul_le_mul hk hn (norm_nonneg n) (by norm_num)
      _ = 1 := by norm_num
  have hpk : |inner ℝ p k| ≤ ‖p‖ := by
    calc
      |inner ℝ p k| ≤ ‖p‖ * ‖k‖ := abs_real_inner_le_norm p k
      _ ≤ ‖p‖ * 1 := mul_le_mul_of_nonneg_left hk (norm_nonneg p)
      _ = ‖p‖ := by ring
  have hqk : |inner ℝ q k| ≤ ‖q‖ := by
    calc
      |inner ℝ q k| ≤ ‖q‖ * ‖k‖ := abs_real_inner_le_norm q k
      _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hk (norm_nonneg q)
      _ = ‖q‖ := by ring
  have hpn : |inner ℝ p n| ≤ ‖p‖ := by
    calc
      |inner ℝ p n| ≤ ‖p‖ * ‖n‖ := abs_real_inner_le_norm p n
      _ ≤ ‖p‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg p)
      _ = ‖p‖ := by ring
  have hqn : |inner ℝ q n| ≤ ‖q‖ := by
    calc
      |inner ℝ q n| ≤ ‖q‖ * ‖n‖ := abs_real_inner_le_norm q n
      _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg q)
      _ = ‖q‖ := by ring
  have hpkDiff : |inner ℝ p k - inner ℝ q k| ≤ ‖p - q‖ := by
    rw [← inner_sub_left]
    calc
      |inner ℝ (p - q) k| ≤ ‖p - q‖ * ‖k‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p - q‖ * 1 := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = ‖p - q‖ := by ring
  have hpnDiff : |inner ℝ p n - inner ℝ q n| ≤ ‖p - q‖ := by
    rw [← inner_sub_left]
    calc
      |inner ℝ (p - q) n| ≤ ‖p - q‖ * ‖n‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p - q‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = ‖p - q‖ := by ring
  have hcrossDiff :
      |inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n| ≤
        ‖p - q‖ * (‖p‖ + ‖q‖) := by
    have hid : inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n =
        (inner ℝ p k - inner ℝ q k) * inner ℝ p n +
          inner ℝ q k * (inner ℝ p n - inner ℝ q n) := by ring
    rw [hid]
    calc
      _ ≤ |(inner ℝ p k - inner ℝ q k) * inner ℝ p n| +
          |inner ℝ q k * (inner ℝ p n - inner ℝ q n)| := abs_add_le _ _
      _ = |inner ℝ p k - inner ℝ q k| * |inner ℝ p n| +
          |inner ℝ q k| * |inner ℝ p n - inner ℝ q n| := by
            rw [abs_mul, abs_mul]
      _ ≤ ‖p - q‖ * ‖p‖ + ‖q‖ * ‖p - q‖ :=
        add_le_add (mul_le_mul hpkDiff hpn (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hqk hpnDiff (abs_nonneg _) (norm_nonneg _))
      _ = ‖p - q‖ * (‖p‖ + ‖q‖) := by ring
  let Ap : ℝ := inner ℝ p k * inner ℝ p n
  let Aq : ℝ := inner ℝ q k * inner ℝ q n
  have hAq : |Aq| ≤ ‖q‖^2 := by
    dsimp [Aq]
    calc
      |inner ℝ q k * inner ℝ q n| =
          |inner ℝ q k| * |inner ℝ q n| := abs_mul _ _
      _ ≤ ‖q‖ * ‖q‖ := mul_le_mul hqk hqn (abs_nonneg _) (norm_nonneg _)
      _ = ‖q‖^2 := by ring
  have hdenom : ‖q‖^2 ≤ wp * wq * (wp + wq) := by
    have hqSq : ‖q‖^2 ≤ wq^2 := by nlinarith [hwq2]
    have hwqSum : wq ≤ wp + wq := by linarith
    have hmul₁ := mul_le_mul_of_nonneg_left hwqSum hwq0
    have hmul₂ := mul_le_mul_of_nonneg_right hwp1
      (mul_nonneg hwq0 (add_nonneg hwp0 hwq0))
    nlinarith [hqSq, hwq2]
  have hdenomPos : 0 < wp * wq * (wp + wq) := by positivity
  have hInvDiff : |wp⁻¹ - wq⁻¹| =
      |‖p‖^2 - ‖q‖^2| / (wp * wq * (wp + wq)) := by
    have hid : wp⁻¹ - wq⁻¹ = (wq - wp) / (wp * wq) := by
      field_simp [ne_of_gt hwpPos, ne_of_gt hwqPos]
    calc
      |wp⁻¹ - wq⁻¹| = |wq - wp| / (wp * wq) := by
        rw [hid, abs_div, abs_of_pos (mul_pos hwpPos hwqPos)]
      _ = |wp - wq| / (wp * wq) := by
        rw [show wq - wp = -(wp - wq) by ring, abs_neg]
      _ = (|‖p‖^2 - ‖q‖^2| / (wp + wq)) / (wp * wq) := by
        rw [hrootDiff]
      _ = |‖p‖^2 - ‖q‖^2| / (wp * wq * (wp + wq)) := by
        field_simp [ne_of_gt hsumPos, ne_of_gt hwpPos, ne_of_gt hwqPos]
  have hAqInv : ‖q‖^2 * |wp⁻¹ - wq⁻¹| ≤
      ‖p - q‖ * (‖p‖ + ‖q‖) := by
    rw [hInvDiff]
    calc
      ‖q‖^2 * (|‖p‖^2 - ‖q‖^2| / (wp * wq * (wp + wq)))
          = |‖p‖^2 - ‖q‖^2| *
              (‖q‖^2 / (wp * wq * (wp + wq))) := by ring
      _ ≤ |‖p‖^2 - ‖q‖^2| * 1 := by
        gcongr
        exact div_le_one_of_le₀ hdenom (le_of_lt hdenomPos)
      _ ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by simpa using hnormSqDiff
  have hfirstFlux :
      |(wp - wq) * inner ℝ k n| ≤
        (‖p - q‖ * (‖p‖ + ‖q‖)) / 2 := by
    calc
      |(wp - wq) * inner ℝ k n| = |wp - wq| * |inner ℝ k n| := abs_mul _ _
      _ ≤ (‖p - q‖ * (‖p‖ + ‖q‖) / 2) * 1 :=
        mul_le_mul hrootBound hkn (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hfirstProduct : |(Ap - Aq) / wp| ≤
      ‖p - q‖ * (‖p‖ + ‖q‖) := by
    calc
      |(Ap - Aq) / wp| = |Ap - Aq| / wp := by rw [abs_div, abs_of_pos hwpPos]
      _ ≤ |Ap - Aq| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hwp1
      _ = |Ap - Aq| := by simp
      _ = |inner ℝ p k * inner ℝ p n - inner ℝ q k * inner ℝ q n| := by
        rfl
      _ ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := hcrossDiff
  have hsecondProduct : |Aq * (wp⁻¹ - wq⁻¹)| ≤
      ‖p - q‖ * (‖p‖ + ‖q‖) := by
    calc
      |Aq * (wp⁻¹ - wq⁻¹)| = |Aq| * |wp⁻¹ - wq⁻¹| := abs_mul _ _
      _ ≤ ‖q‖^2 * |wp⁻¹ - wq⁻¹| :=
        mul_le_mul_of_nonneg_right hAq (abs_nonneg _)
      _ ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := hAqInv
  have hprodDecomp : Ap / wp - Aq / wq =
      (Ap - Aq) / wp + Aq * (wp⁻¹ - wq⁻¹) := by
    dsimp [Ap, Aq]
    field_simp [ne_of_gt hwpPos, ne_of_gt hwqPos]
    ring
  change |wp * inner ℝ k n - Ap / wp -
      (wq * inner ℝ k n - Aq / wq)| ≤
    3 * ‖p - q‖ * (‖p‖ + ‖q‖)
  rw [show wp * inner ℝ k n - Ap / wp -
      (wq * inner ℝ k n - Aq / wq) =
      (wp - wq) * inner ℝ k n - (Ap / wp - Aq / wq) by ring]
  rw [hprodDecomp]
  calc
    |(wp - wq) * inner ℝ k n -
        ((Ap - Aq) / wp + Aq * (wp⁻¹ - wq⁻¹))|
        ≤ |(wp - wq) * inner ℝ k n| +
          |(Ap - Aq) / wp| + |Aq * (wp⁻¹ - wq⁻¹)| := by
            calc
              _ = |(wp - wq) * inner ℝ k n +
                  -((Ap - Aq) / wp + Aq * (wp⁻¹ - wq⁻¹))| := by congr 1
              _ ≤ _ := abs_add_le _ _
              _ ≤ |(wp - wq) * inner ℝ k n| +
                  (|(Ap - Aq) / wp| + |Aq * (wp⁻¹ - wq⁻¹)|) := by
                    rw [abs_neg]
                    exact add_le_add le_rfl (abs_add_le _ _)
              _ = _ := by ring
    _ ≤ ‖p - q‖ * (‖p‖ + ‖q‖) / 2 +
        ‖p - q‖ * (‖p‖ + ‖q‖) + ‖p - q‖ * (‖p‖ + ‖q‖) :=
      add_le_add (add_le_add hfirstFlux hfirstProduct) hsecondProduct
    _ ≤ 3 * ‖p - q‖ * (‖p‖ + ‖q‖) := by
      nlinarith [mul_nonneg (norm_nonneg (p - q))
        (add_nonneg (norm_nonneg p) (norm_nonneg q))]

set_option maxHeartbeats 200000

/-- The full-centre current, paired against the radial cut normal, varies
continuously with the graph gradient and normal when the Killing vector is
fixed. -/
theorem continuous_fullCentreVectorGraphFlux (k : FullCentrePlane) :
    Continuous (fun x : FullCentrePlane × FullCentrePlane =>
      fullCentreVectorGraphFlux x.1 k x.2) := by
  have hp : Continuous (fun x : FullCentrePlane × FullCentrePlane => x.1) := continuous_fst
  have hn : Continuous (fun x : FullCentrePlane × FullCentrePlane => x.2) := continuous_snd
  have hr : Continuous (fun x : FullCentrePlane × FullCentrePlane => ‖x.1‖^2) :=
    (continuous_norm.comp hp).pow 2
  have hw : Continuous (fun x : FullCentrePlane × FullCentrePlane =>
      Real.sqrt (1 + ‖x.1‖^2)) := Real.continuous_sqrt.comp (continuous_const.add hr)
  have hwpos (x : FullCentrePlane × FullCentrePlane) :
      0 < Real.sqrt (1 + ‖x.1‖^2) := by
    apply Real.sqrt_pos.2
    positivity
  have hwinv : Continuous (fun x : FullCentrePlane × FullCentrePlane =>
      (Real.sqrt (1 + ‖x.1‖^2))⁻¹) := hw.inv₀ (fun x => (hwpos x).ne')
  have hkn : Continuous (fun x : FullCentrePlane × FullCentrePlane => inner ℝ k x.2) :=
    continuous_const.inner hn
  have hpk : Continuous (fun x : FullCentrePlane × FullCentrePlane => inner ℝ x.1 k) :=
    hp.inner continuous_const
  have hpn : Continuous (fun x : FullCentrePlane × FullCentrePlane => inner ℝ x.1 x.2) :=
    hp.inner hn
  have hcont := (hw.mul hkn).sub (hpk.mul (hpn.mul hwinv))
  have hfun : (fun x : FullCentrePlane × FullCentrePlane =>
      fullCentreVectorGraphFlux x.1 k x.2) =
    (fun x => Real.sqrt (1 + ‖x.1‖^2) * inner ℝ k x.2 -
      inner ℝ x.1 k * (inner ℝ x.1 x.2 *
        (Real.sqrt (1 + ‖x.1‖^2))⁻¹)) := by
    funext x
    simp [fullCentreVectorGraphFlux, fullCentreGraphFluxDensity, div_eq_mul_inv]
    ring
  rw [hfun]
  exact hcont


end Steklov.Realization.Analytic


