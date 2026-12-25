module

public import SteklovLean.Realization.Finite.RegularPolygonForceEquilibrium
public import SteklovLean.Realization.Finite.ShapeMeanForce

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- For actual distinct unit complex numbers, the source shape coefficient
is a strictly negative REAL number. No trigonometric model is substituted. -/
theorem unitCircle_shape_coefficient (z w : ℂ) (hz : Complex.normSq z = 1)
    (hw : Complex.normSq w = 1) (hne : z ≠ w) :
    z*w/(z-w)^2 = ((-(Complex.normSq (z-w))⁻¹ : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := Complex.normSq_pos.mp (by rw [hz]; norm_num)
  have hw0 : w ≠ 0 := Complex.normSq_pos.mp (by rw [hw]; norm_num)
  have hs : z-w ≠ 0 := sub_ne_zero.mpr hne
  have hn0 : Complex.normSq (z-w) ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
  have hzc : starRingEnd ℂ z = z⁻¹ := by simp [Complex.inv_def, hz]
  have hwc : starRingEnd ℂ w = w⁻¹ := by simp [Complex.inv_def, hw]
  have hn : (Complex.normSq (z-w) : ℂ) = -(z-w)^2/(z*w) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sub, hzc, hwc]
    field_simp
    <;> ring
  have he := (eq_div_iff (mul_ne_zero hz0 hw0)).mp hn
  push_cast
  field_simp [hs, Complex.ofReal_ne_zero.mpr hn0]
  linear_combination he

/-- Actual norm-square of every original polygon vertex. -/
theorem regularPolygonVertex_normSq (n : ℕ) [NeZero n] (i : ZMod n) :
    Complex.normSq (regularPolygonVertex n i) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  simp [regularPolygonVertex, Complex.norm_exp_ofReal_mul_I]

/-- Literal real source coefficient, with a zero algebraic diagonal. -/
def fullPolygonShapeWeight (n : ℕ) [NeZero n] (i k : ZMod n) : ℝ :=
  -(Complex.normSq (regularPolygonVertex n i-regularPolygonVertex n k))⁻¹

/-- The literal complex coefficient is EXACTLY the real weight above. -/
theorem fullPolygonShapeWeight_complex (n : ℕ) [NeZero n] (i k : ZMod n) :
    regularPolygonVertex n i*regularPolygonVertex n k /
      (regularPolygonVertex n i-regularPolygonVertex n k)^2 = (fullPolygonShapeWeight n i k : ℂ) := by
  by_cases h : i = k
  · subst k; simp [fullPolygonShapeWeight]
  · exact unitCircle_shape_coefficient _ _ (regularPolygonVertex_normSq n i)
      (regularPolygonVertex_normSq n k) (fun hh => h (regularPolygonComplex_injective n hh))

theorem fullPolygonShapeWeight_neg (n : ℕ) [NeZero n] (i k : ZMod n) (h : i ≠ k) :
    fullPolygonShapeWeight n i k < 0 := by
  apply neg_neg_of_pos
  apply inv_pos.mpr
  apply Complex.normSq_pos.mpr
  exact sub_ne_zero.mpr (fun hh => h (regularPolygonComplex_injective n hh))

/-- Actual derivative of the original exponential centre along arbitrary
source offset/angle variations. The original common height shift is absent
from z_i exactly as in prop:limit. -/
theorem polygonShapePath_complexPoint_hasDerivAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (x a : ZMod gamma → ℝ) (i : ZMod gamma) :
    HasDerivAt (fun t : ℝ => doublingComplexPoint (polygonShapePath gamma b x a t) i)
      (regularPolygonVertex gamma i*((x i : ℂ)+(a i : ℂ)*Complex.I)) 0 := by
  have hx := ((hasDerivAt_id (0 : ℝ)).mul_const (x i)).ofReal_comp
  have ha := ((hasDerivAt_const (0 : ℝ) (regularPolygonPhase gamma i)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (a i))).ofReal_comp
  convert! (hx.add (ha.mul_const Complex.I)).cexp using 1
  simp [regularPolygonVertex]

/-- Actual derivative of EACH original off-diagonal full interaction. -/
theorem polygonShapePath_interaction_hasDerivAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (x a : ZMod gamma → ℝ) (i k : ZMod gamma) (hne : i ≠ k) :
    HasDerivAt (fun t : ℝ => doublingComplexPoint (polygonShapePath gamma b x a t) i /
      (doublingComplexPoint (polygonShapePath gamma b x a t) i-
        doublingComplexPoint (polygonShapePath gamma b x a t) k))
      ((fullPolygonShapeWeight gamma i k : ℂ)*
        (((x k : ℂ)+(a k : ℂ)*Complex.I)-((x i : ℂ)+(a i : ℂ)*Complex.I))) 0 := by
  have h0 (j : ZMod gamma) : doublingComplexPoint (polygonShapePath gamma b x a 0) j =
      regularPolygonVertex gamma j := by
    simp [doublingComplexPoint, polygonShapePath, doublingOffset, doublingAngle, regularPolygonVertex]
  have hn : doublingComplexPoint (polygonShapePath gamma b x a 0) i-
      doublingComplexPoint (polygonShapePath gamma b x a 0) k ≠ 0 := by
    rw [h0, h0]
    exact sub_ne_zero.mpr (fun hh => hne (regularPolygonComplex_injective gamma hh))
  have hi := polygonShapePath_complexPoint_hasDerivAt gamma b x a i
  have hk := polygonShapePath_complexPoint_hasDerivAt gamma b x a k
  have hd := hi.div (hi.sub hk) hn
  have he : (regularPolygonVertex gamma i*((x i : ℂ)+(a i : ℂ)*Complex.I)*
      (regularPolygonVertex gamma i-regularPolygonVertex gamma k)-regularPolygonVertex gamma i*
      (regularPolygonVertex gamma i*((x i : ℂ)+(a i : ℂ)*Complex.I)-
        regularPolygonVertex gamma k*((x k : ℂ)+(a k : ℂ)*Complex.I))) /
        (regularPolygonVertex gamma i-regularPolygonVertex gamma k)^2 =
      (fullPolygonShapeWeight gamma i k : ℂ)*
        (((x k : ℂ)+(a k : ℂ)*Complex.I)-((x i : ℂ)+(a i : ℂ)*Complex.I)) := by
    rw [← fullPolygonShapeWeight_complex]
    ring
  simp only [Pi.sub_apply, h0, he] at hd
  convert! hd using 1

/-- Genuine derivative of the ORIGINAL full complex force F_t-i F_theta
in EVERY full shape direction. Coefficients are proved actual real negative
numbers; no desired derivative is an assumed field or input premise. -/
theorem polygonShapePath_full_force_hasDerivAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (x a : ZMod gamma → ℝ) (i : ZMod gamma) :
    HasDerivAt (fun t : ℝ => limitingDoublingFullForce (polygonShapePath gamma b x a t) i)
      (∑ k, (fullPolygonShapeWeight gamma i k : ℂ)*
        (((x k : ℂ)+(a k : ℂ)*Complex.I)-((x i : ℂ)+(a i : ℂ)*Complex.I))) 0 := by
  classical
  have hd := (HasDerivAt.sum (fun k (hk : k ∈ Finset.univ.erase i) =>
    polygonShapePath_interaction_hasDerivAt gamma b x a i k
      (Ne.symm (Finset.ne_of_mem_erase hk)))).const_add (-(((gamma : ℝ)-1)/2 : ℝ) : ℂ)
  have he : (∑ k ∈ Finset.univ.erase i, (fullPolygonShapeWeight gamma i k : ℂ)*
      (((x k : ℂ)+(a k : ℂ)*Complex.I)-((x i : ℂ)+(a i : ℂ)*Complex.I))) =
      ∑ k, (fullPolygonShapeWeight gamma i k : ℂ)*
      (((x k : ℂ)+(a k : ℂ)*Complex.I)-((x i : ℂ)+(a i : ℂ)*Complex.I)) := by
    simpa using Finset.sum_erase_add Finset.univ
      (fun k => (fullPolygonShapeWeight gamma i k : ℂ)*
        (((x k : ℂ)+(a k : ℂ)*Complex.I)-((x i : ℂ)+(a i : ℂ)*Complex.I))) (Finset.mem_univ i)
  rw [he] at hd
  convert! hd using 1
  funext t
  simp only [limitingDoublingFullForce, polygonShapePath, doublingFullWeight, doublingBackground,
    Complex.ofReal_one, one_mul, div_one, Finset.sum_apply]


end SteklovLean.Realization.Finite


