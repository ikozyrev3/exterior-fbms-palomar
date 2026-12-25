module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledLogPolarJet

@[expose] public section

/-! For lem:lift: from log-polar coordinates back to coordinates on the sheet. Unit `C^{2,α}` bounds in
log-polar coordinates around a centre give pointwise and Hölder bounds of the second derivatives at a point at
distance `r` from that centre, with the loss `r^{-3}`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_ba072e6d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The second derivatives in Cartesian coordinates, times `r²`, in terms of the log-polar ones. -/
def polarSecond (c s V1 V2 V3 V4 V5 : ℝ) : Fin 3 → ℝ :=
  ![c ^ 2 * (V3 + V1) + s ^ 2 * (V5 - V1) + 2 * (c * s) * (V4 + V2),
    c * s * (V3 + 2 * V1 - V5) - (c ^ 2 - s ^ 2) * (V4 + V2),
    s ^ 2 * (V3 + V1) + c ^ 2 * (V5 - V1) - 2 * (c * s) * (V4 + V2)]

/-- Inversion of the formulas for the log-polar derivatives. -/
theorem polarSecond_eq {r c s w1 w2 w3 w4 w5 : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    polarSecond c s (-(r * c * w1 + r * s * w2)) (r * c * w2 - r * s * w1)
      (r * c * (r * c) * w3 + 2 * (r * c * (r * s) * w4) + r * s * (r * s) * w5 + (r * c * w1 + r * s * w2))
      (r * s * w1 - r * c * w2 + r * c * (r * s) * w3 - r * c * (r * c) * w4 + r * s * (r * s) * w4 -
        r * c * (r * s) * w5)
      (r * s * (r * s) * w3 - 2 * (r * c * (r * s) * w4) + r * c * (r * c) * w5 - (r * c * w1 + r * s * w2)) =
    ![r ^ 2 * w3, r ^ 2 * w4, r ^ 2 * w5] := by
  have hh : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [h, one_pow]
  ext i
  fin_cases i
  · change c ^ 2 * _ + s ^ 2 * _ + 2 * (c * s) * _ = r ^ 2 * w3
    linear_combination (r ^ 2 * w3) * hh
  · change c * s * _ - (c ^ 2 - s ^ 2) * _ = r ^ 2 * w4
    linear_combination (r ^ 2 * w4) * hh
  · change s ^ 2 * _ + c ^ 2 * _ - 2 * (c * s) * _ = r ^ 2 * w5
    linear_combination (r ^ 2 * w5) * hh

/-- `polarSecond` at `(c, s)` compared with its value at `(-1, 0)`. -/
theorem abs_polarSecond_sub_le {c s M E V1 V2 V3 V4 V5 W1 W2 W3 W4 W5 : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (b1 : |V1| ≤ M) (b2 : |V2| ≤ M) (b3 : |V3| ≤ M) (b4 : |V4| ≤ M) (b5 : |V5| ≤ M)
    (e1 : |V1 - W1| ≤ E) (e2 : |V2 - W2| ≤ E) (e3 : |V3 - W3| ≤ E) (e4 : |V4 - W4| ≤ E)
    (e5 : |V5 - W5| ≤ E) (i : Fin 3) :
    |polarSecond c s V1 V2 V3 V4 V5 i - polarSecond (-1) 0 W1 W2 W3 W4 W5 i| ≤ 2 * E + 8 * M * |s| := by
  have hs1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg c])
  have hc1 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg s])
  have hs0 := abs_nonneg s
  have hM : 0 ≤ M := (abs_nonneg _).trans b1
  have hss : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith
  have hcs : |c * s| ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_left hs0 hc1
  have two {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) : |x + y| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  have twos {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) : |x - y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  have sq2 {x : ℝ} (hx : |x| ≤ 2 * M) : |s ^ 2 * x| ≤ |s| * (2 * M) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul hss hx (abs_nonneg _) hs0
  have csx {x B : ℝ} (hx : |x| ≤ B) : |c * s * x| ≤ |s| * B := by
    rw [abs_mul]; exact mul_le_mul hcs hx (abs_nonneg _) hs0
  have p31 := sq2 (two b3 b1)
  have p51 := sq2 (twos b5 b1)
  have p42 := sq2 (two b4 b2)
  have q42 := csx (two b4 b2)
  have q3 : |c * s * (V3 + 2 * V1 - V5)| ≤ |s| * (4 * M) := csx (by
    have := abs_le.mp b1; have := abs_le.mp b3; have := abs_le.mp b5
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  simp only [abs_le] at p31 p51 p42 q42 q3 e1 e2 e3 e4 e5
  fin_cases i
  · change |(c ^ 2 * (V3 + V1) + s ^ 2 * (V5 - V1) + 2 * (c * s) * (V4 + V2)) -
      ((-1) ^ 2 * (W3 + W1) + 0 ^ 2 * (W5 - W1) + 2 * (-1 * 0) * (W4 + W2))| ≤ _
    have e : c ^ 2 * (V3 + V1) + s ^ 2 * (V5 - V1) + 2 * (c * s) * (V4 + V2) -
        ((-1) ^ 2 * (W3 + W1) + 0 ^ 2 * (W5 - W1) + 2 * (-1 * 0) * (W4 + W2)) =
        (V3 - W3) + (V1 - W1) - s ^ 2 * (V3 + V1) + s ^ 2 * (V5 - V1) + 2 * (c * s * (V4 + V2)) := by
      linear_combination (V3 + V1) * h
    rw [e]
    refine abs_le.mpr ?_
    constructor <;> linarith [p31.1, p31.2, p51.1, p51.2, q42.1, q42.2, e3.1, e3.2, e1.1, e1.2]
  · change |(c * s * (V3 + 2 * V1 - V5) - (c ^ 2 - s ^ 2) * (V4 + V2)) -
      (-1 * 0 * (W3 + 2 * W1 - W5) - ((-1) ^ 2 - 0 ^ 2) * (W4 + W2))| ≤ _
    have e : c * s * (V3 + 2 * V1 - V5) - (c ^ 2 - s ^ 2) * (V4 + V2) -
        (-1 * 0 * (W3 + 2 * W1 - W5) - ((-1) ^ 2 - 0 ^ 2) * (W4 + W2)) =
        c * s * (V3 + 2 * V1 - V5) - (V4 - W4) - (V2 - W2) + 2 * (s ^ 2 * (V4 + V2)) := by
      linear_combination (-(V4 + V2)) * h
    rw [e]
    refine abs_le.mpr ?_
    constructor <;> linarith [q3.1, q3.2, p42.1, p42.2, e4.1, e4.2, e2.1, e2.2]
  · change |(s ^ 2 * (V3 + V1) + c ^ 2 * (V5 - V1) - 2 * (c * s) * (V4 + V2)) -
      (0 ^ 2 * (W3 + W1) + (-1) ^ 2 * (W5 - W1) - 2 * (-1 * 0) * (W4 + W2))| ≤ _
    have e : s ^ 2 * (V3 + V1) + c ^ 2 * (V5 - V1) - 2 * (c * s) * (V4 + V2) -
        (0 ^ 2 * (W3 + W1) + (-1) ^ 2 * (W5 - W1) - 2 * (-1 * 0) * (W4 + W2)) =
        s ^ 2 * (V3 + V1) + (V5 - W5) - (V1 - W1) - s ^ 2 * (V5 - V1) - 2 * (c * s * (V4 + V2)) := by
      linear_combination (V5 - V1) * h
    rw [e]
    refine abs_le.mpr ?_
    constructor <;> linarith [p31.1, p31.2, p51.1, p51.2, q42.1, q42.2, e5.1, e5.2, e1.1, e1.2]

theorem abs_polarSecond_base_le {M W1 W2 W3 W4 W5 : ℝ} (b1 : |W1| ≤ M) (b2 : |W2| ≤ M) (b3 : |W3| ≤ M)
    (b4 : |W4| ≤ M) (b5 : |W5| ≤ M) (i : Fin 3) : |polarSecond (-1) 0 W1 W2 W3 W4 W5 i| ≤ 2 * M := by
  simp only [abs_le] at b1 b2 b3 b4 b5
  fin_cases i
  · change |(-1) ^ 2 * (W3 + W1) + 0 ^ 2 * (W5 - W1) + 2 * (-1 * 0) * (W4 + W2)| ≤ _
    refine abs_le.mpr ?_
    constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]
  · change |-1 * 0 * (W3 + 2 * W1 - W5) - ((-1) ^ 2 - 0 ^ 2) * (W4 + W2)| ≤ _
    refine abs_le.mpr ?_
    constructor <;> linarith [b2.1, b2.2, b4.1, b4.2]
  · change |0 ^ 2 * (W3 + W1) + (-1) ^ 2 * (W5 - W1) - 2 * (-1 * 0) * (W4 + W2)| ≤ _
    refine abs_le.mpr ?_
    constructor <;> linarith [b1.1, b1.2, b5.1, b5.2]

/-- Polar coordinates of a point near `(-r, 0)`: `r' = r m`, angle `π + η`. -/
theorem exists_polar_near {r y1 y2 v : ℝ} (hr : 0 < r) (hy1 : |y1| ≤ r * v) (hy2 : |y2| ≤ r * v)
    (hv : v ≤ 1 / 6) :
    ∃ ξ η : ℝ, |ξ| ≤ 3 * v ∧ |η| ≤ 3 * v ∧
      r * Real.exp ξ * Real.cos (Real.pi + η) = -r + y1 ∧ r * Real.exp ξ * Real.sin (Real.pi + η) = y2 := by
  let u : ℂ := ⟨-(y1 / r), -(y2 / r)⟩
  have hc {y : ℝ} (hy : |y| ≤ r * v) : |-(y / r)| ≤ v := by
    rw [abs_neg, abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  have hu : ‖u‖ ≤ 2 * v :=
    (Complex.norm_le_abs_re_add_abs_im u).trans (by linarith [hc hy1, hc hy2])
  have hu1 : ‖u‖ < 1 := by linarith
  have hne : 1 + u ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hu1
    exact lt_irrefl _ hu1
  have hl : ‖Complex.log (1 + u)‖ ≤ 3 * v :=
    (Complex.norm_log_one_add_half_le_self (by linarith)).trans (by linarith)
  have he := Complex.exp_log hne
  set L := Complex.log (1 + u)
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  rw [Complex.exp_re] at hre
  rw [Complex.exp_im] at him
  change _ = 1 + -(y1 / r) at hre
  change _ = 0 + -(y2 / r) at him
  refine ⟨L.re, L.im, (Complex.abs_re_le_norm L).trans hl, (Complex.abs_im_le_norm L).trans hl, ?_, ?_⟩
  · rw [add_comm Real.pi, Real.cos_add_pi, mul_neg, mul_assoc, hre]
    field_simp; ring
  · rw [add_comm Real.pi, Real.sin_add_pi, mul_neg, mul_assoc, him]
    field_simp; ring

theorem polarSecond_coordinates {a : ℝ} {α : ℝ≥0} (w : LogPolarDiskJet a α) (ha : 0 ≤ a)
    (hα1 : (α : ℝ) ≤ 1) (x : Ici a) (φ : ℝ) :
    let p : FilledCylinder a := (x, (φ : AddCircle (2 * Real.pi)))
    let r := Real.exp (-x.val)
    let z : ℝ × ℝ := (r * Real.cos φ, r * Real.sin φ)
    let U := w.jet ha hα1
    polarSecond (Real.cos φ) (Real.sin φ) (values (U.val 1) p) (values (U.val 2) p) (values (U.val 3) p)
      (values (U.val 4) p) (values (U.val 5) p) = ![r ^ 2 * w.f 3 z, r ^ 2 * w.f 4 z, r ^ 2 * w.f 5 z] := by
  intro p r z U
  obtain ⟨-, c1, c2, c3, c4, c5⟩ := w.coordinates_real ha hα1 x φ
  change polarSecond (Real.cos φ) (Real.sin φ) (values (w.coordinates ha hα1 1) p)
    (values (w.coordinates ha hα1 2) p) (values (w.coordinates ha hα1 3) p)
    (values (w.coordinates ha hα1 4) p) (values (w.coordinates ha hα1 5) p) = _
  rw [c1, c2, c3, c4, c5]
  exact polarSecond_eq (Real.cos_sq_add_sin_sq φ)

/-- The unit size bounds the first derivatives. -/
theorem abs_first_le_filledUnitC2Size {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (t : Ici a) (φ : ℝ) :
    |values (U.val 1) (t, (φ : AddCircle (2 * Real.pi)))| ≤ filledUnitC2Size U t φ ∧
    |values (U.val 2) (t, (φ : AddCircle (2 * Real.pi)))| ≤ filledUnitC2Size U t φ := by
  set J := filledUnitJet U t φ with hJ
  have hsize : ‖coordinateDifferentialField (values (J 1)) (values (J 2))‖ ≤ filledUnitC2Size U t φ := by
    unfold filledUnitC2Size coordinateTensorC2Size
    rw [← hJ, one_pow, Real.one_rpow, one_mul, one_mul, one_mul]
    linarith [norm_nonneg (values (J 0)),
      norm_nonneg (coordinateHessianField (values (J 3)) (values (J 4)) (values (J 5))),
      norm_nonneg (coordinateHessianField (quotient (J 3)) (quotient (J 4)) (quotient (J 5)))]
  let o : FilledUnitPatch t.val := (⟨t.val, by constructor <;> linarith⟩, ⟨0, by constructor <;> norm_num⟩)
  have ho (i : Fin 6) : values (J i) o = values (U.val i) (t, (φ : AddCircle (2 * Real.pi))) := by
    change values (U.val i) (filledUnitPatchMap t φ o) = _
    congr 1
    refine Prod.ext (Subtype.ext rfl) ?_
    change ((φ + 0 : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [add_zero]
  constructor
  · rw [← ho 1]
    exact ((values (J 1)).norm_coe_le_norm o).trans
      ((norm_fst_le_coordinateDifferentialField _ _).trans hsize)
  · rw [← ho 2]
    exact ((values (J 2)).norm_coe_le_norm o).trans
      ((norm_snd_le_coordinateDifferentialField _ _).trans hsize)

/-- The unit sizes bound the Hölder differences of the second derivatives at distance at most one. -/
theorem abs_second_sub_le_filledUnitC2Size {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) {l M : ℝ}
    (hM : ∀ x : Ici a, l ≤ x.val → ∀ φ : ℝ, filledUnitC2Size U x φ ≤ M) (p q : FilledCylinder a)
    (hp : l + 1 ≤ p.1.val) (hd : dist p q ≤ 1) (i : Fin 6) (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    |values (U.val i) p - values (U.val i) q| ≤ M * dist p q ^ (α : ℝ) := by
  obtain ⟨t, θ, x, y, hx, hy⟩ := filledUnitPatches_cover_near_pair p q hd
  have ht : l ≤ t.val := by
    have h1 : p.1.val = x.1.val := by rw [← hx]; rfl
    linarith [x.1.property.2]
  have hsize : ‖coordinateHessianField (quotient (filledUnitJet U t θ 3)) (quotient (filledUnitJet U t θ 4))
      (quotient (filledUnitJet U t θ 5))‖ ≤ M := by
    refine le_trans ?_ (hM t ht θ)
    unfold filledUnitC2Size coordinateTensorC2Size
    rw [one_pow, Real.one_rpow, one_mul, one_mul, one_mul]
    linarith [norm_nonneg (values (filledUnitJet U t θ 0)),
      norm_nonneg (coordinateDifferentialField (values (filledUnitJet U t θ 1)) (values (filledUnitJet U t θ 2))),
      norm_nonneg (coordinateHessianField (values (filledUnitJet U t θ 3)) (values (filledUnitJet U t θ 4))
        (values (filledUnitJet U t θ 5)))]
  have hq : ‖quotient (filledUnitJet U t θ i)‖ ≤ M := by
    rcases hi with rfl | rfl | rfl
    · exact (norm_radial_le_coordinateHessianField _ _ _).trans hsize
    · exact (norm_mixed_le_coordinateHessianField _ _ _).trans hsize
    · exact (norm_angular_le_coordinateHessianField _ _ _).trans hsize
  have h := abs_values_sub_le_quotient_norm (filledUnitJet U t θ i) x y
  rw [← filledUnitPatchMap_dist t θ x y, hx, hy] at h
  change |values (U.val i) (filledUnitPatchMap t θ x) - values (U.val i) (filledUnitPatchMap t θ y)| ≤ _ at h
  rw [hx, hy] at h
  exact h.trans (mul_le_mul_of_nonneg_right hq (by positivity))

/-- Scalar part of the comparison: change of the factor `r²`. -/
theorem scaled_difference_arithmetic {r ξ v vα M A B w w0 : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 6)
    (hvα : v ≤ vα) (hM : 0 ≤ M) (hξ : |ξ| ≤ 3 * v) (hA : (r * Real.exp ξ) ^ 2 * w = A) (hB : r ^ 2 * w0 = B)
    (hAB : |A - B| ≤ 36 * M * vα) (hB2 : |B| ≤ 2 * M) : r ^ 2 * |w - w0| ≤ 132 * M * vα := by
  have h2 : |-(2 * ξ)| ≤ 6 * v := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have he : Real.exp (-(2 * ξ)) * Real.exp ξ ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 : Real.exp (-(2 * ξ)) ≤ 3 := by
    refine le_trans (Real.exp_le_exp.mpr ((le_abs_self _).trans (h2.trans (by linarith)))) Real.exp_one_lt_three.le
  have h4 : |Real.exp (-(2 * ξ)) - 1| ≤ 12 * v :=
    (Real.abs_exp_sub_one_le (h2.trans (by linarith))).trans (by linarith)
  have e : r ^ 2 * (w - w0) = Real.exp (-(2 * ξ)) * (A - B) + (Real.exp (-(2 * ξ)) - 1) * B := by
    rw [← hA, ← hB]
    linear_combination (-(r ^ 2 * w)) * he
  rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul, e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h5 := mul_le_mul h3 hAB (abs_nonneg _) (by norm_num)
  have h6 := mul_le_mul h4 hB2 (abs_nonneg _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hvα hM]

end Steklov.Realization.Analytic
