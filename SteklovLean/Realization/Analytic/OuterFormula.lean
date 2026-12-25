module

public import SteklovLean.Realization.Analytic.ParametricInverse

@[expose] public section

/-! **lem:continuity: the sheet over the tangent plane of a full centre.** Near a full centre the sheet of height `h` is `pos + h n`. Its horizontal and vertical components in the frame of the
centre are explicit functions of the height of the centre, the value `h` and the increment `w` of the coordinates. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The horizontal component; the argument is `(t, h, w)`. -/
def outerPlane (c : ℝ) (y : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ :=
  annulusRadius c y.1 • physicalRadiusNormalizedCoordinates y.1 y.2.2 + y.2.1 •
    (Real.tanh (y.1 + y.2.2.1) / Real.cosh y.1 - Real.tanh y.1 * Real.cos y.2.2.2 / Real.cosh (y.1 + y.2.2.1), -Real.sin y.2.2.2 / Real.cosh (y.1 + y.2.2.1))

/-- The vertical component. -/
def outerVert (c : ℝ) (y : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  middleHeight c (y.1, y.2.2) + y.2.1 * (Real.cos y.2.2.2 / (Real.cosh (y.1 + y.2.2.1) * Real.cosh y.1) + Real.tanh (y.1 + y.2.2.1) * Real.tanh y.1)

theorem contDiff_tanh' : ContDiff ℝ ∞ Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem outerPlane_contDiff (c : ℝ) : ContDiff ℝ ∞ (outerPlane c) := by
  have s : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => y.1 + y.2.2.1 := by fun_prop
  have n (f : ℝ × ℝ × ℝ × ℝ → ℝ) (y) : Real.cosh (f y) ≠ 0 := (Real.cosh_pos _).ne'
  have N : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => physicalRadiusNormalizedCoordinates y.1 y.2.2 := normalizedCoordinates_joint.comp (contDiff_fst.prodMk contDiff_snd.snd)
  have cL : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => annulusRadius c y.1 := contDiff_const.mul contDiff_fst.cosh
  have a1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.tanh (y.1 + y.2.2.1) := contDiff_tanh'.comp s
  have a2 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.tanh y.1 := contDiff_tanh'.comp contDiff_fst
  have co : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.cos y.2.2.2 := by fun_prop
  have si : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.sin y.2.2.2 := by fun_prop
  exact (cL.smul N).add (contDiff_snd.fst.smul (((a1.div contDiff_fst.cosh (n _)).sub ((a2.mul co).div s.cosh (n _))).prodMk (si.neg.div s.cosh (n _))))

theorem outerVert_contDiff (c : ℝ) : ContDiff ℝ ∞ (outerVert c) := by
  have s : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => y.1 + y.2.2.1 := by fun_prop
  have M : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => middleHeight c (y.1, y.2.2) := (middleHeight_contDiff c).comp (contDiff_fst.prodMk contDiff_snd.snd)
  have a1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.tanh (y.1 + y.2.2.1) := contDiff_tanh'.comp s
  have a2 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.tanh y.1 := contDiff_tanh'.comp contDiff_fst
  have co : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => Real.cos y.2.2.2 := by fun_prop
  exact M.add (contDiff_snd.fst.mul ((co.div (s.cosh.mul contDiff_fst.cosh) fun y => (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne').add (a1.mul a2)))

/-- The components depend on the angle modulo `2 π`. -/
theorem outer_congr (c t h a : ℝ) {b b' : ℝ} (e : (b : Real.Angle) = b') : outerPlane c (t, h, (a, b)) = outerPlane c (t, h, (a, b')) ∧ outerVert c (t, h, (a, b)) = outerVert c (t, h, (a, b')) := by
  have h1 : Real.cos b = Real.cos b' := by rw [← Real.Angle.cos_coe, e, Real.Angle.cos_coe]
  have h2 : Real.sin b = Real.sin b' := by rw [← Real.Angle.sin_coe, e, Real.Angle.sin_coe]
  simp only [outerPlane, outerVert, middleHeight, physicalRadiusNormalizedCoordinates, h1, h2, and_self]

/-- **The components of `pos + h n` in the frame at `(t, θ)`.** -/
theorem frame_components {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ a b h : ℝ) :
    let Z := annulusPosition c (t + a) (θ + b) - annulusPosition c t θ + h • annulusNormal (t + a) (θ + b)
    ((inner ℝ Z (annulusTimeVector c t θ) / annulusRadius c t, inner ℝ Z (annulusAngleVector c t θ) / annulusRadius c t) : ℝ × ℝ) = outerPlane c (t, h, (a, b)) ∧
      inner ℝ Z (annulusNormal t θ) = outerVert c (t, h, (a, b)) := by
  intro Z
  have n := (neckScale_pos hc hc1).ne'
  have k (x : ℝ) : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have P := Real.sin_sq_add_cos_sq θ
  have Q := Real.cosh_sq t
  have i1 : inner ℝ (annulusNormal (t + a) (θ + b)) (annulusTimeVector c t θ) = neckScale c * (Real.tanh (t + a) - Real.sinh t * Real.cos b / Real.cosh (t + a)) := by
    simp only [annulusNormal, annulusTimeVector, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_add, Real.sin_add]
    have := k (t + a)
    field_simp
    linear_combination (-(Real.sinh t) * Real.cos b) * P
  have i2 : inner ℝ (annulusNormal (t + a) (θ + b)) (annulusAngleVector c t θ) = -(annulusRadius c t * Real.sin b / Real.cosh (t + a)) := by
    simp only [annulusNormal, annulusAngleVector, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_add, Real.sin_add]
    have := k (t + a)
    field_simp
    linear_combination (-(annulusRadius c t) * Real.sin b) * P
  have i3 : inner ℝ (annulusNormal (t + a) (θ + b)) (annulusNormal t θ) = Real.cos b / (Real.cosh (t + a) * Real.cosh t) + Real.tanh (t + a) * Real.tanh t := by
    simp only [annulusNormal, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_add, Real.sin_add]
    have := k (t + a)
    have := k t
    field_simp
    linear_combination (Real.cos b) * P
  have i4 : inner ℝ (annulusPosition c (t + a) (θ + b) - annulusPosition c t θ) (annulusNormal t θ) = middleHeight c (t, (a, b)) := by
    simp only [annulusPosition, annulusCoordinates, annulusNormal, middleHeight, annulusHeight, annulusRadius, inner_sub_left, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_add, Real.sin_add]
    have := k t
    field_simp
    linear_combination (neckScale c * Real.cosh t - neckScale c * Real.cosh (t + a) * Real.cos b) * P
  constructor
  · have j1 := annulusDisplacement_inner_time c t θ (a, b)
    have j2 := annulusDisplacement_inner_angle c t θ (a, b)
    simp only at j1 j2
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, i1, i2, j1, j2]
    unfold outerPlane physicalRadiusNormalizedCoordinates annulusRadius
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul, Real.cosh_add, Real.sinh_add, Real.tanh_eq_sinh_div_cosh]
    have h1 := k t
    have h2 : Real.cosh t * Real.cosh a + Real.sinh t * Real.sinh a ≠ 0 := by rw [← Real.cosh_add]; exact k _
    constructor <;> field_simp <;> ring
  · rw [inner_add_left, real_inner_smul_left, i3, i4]
    rfl


end Steklov.Realization.Analytic
