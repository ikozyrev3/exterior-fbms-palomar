module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import SteklovLean.Realization.Assembly.EllipticMean

@[expose] public section

/-!
# Third differences of a function of class `C²`

The third differences are bounded by the supremum of the function and the supremum of its Laplacian.
-/

noncomputable section
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The second difference of a function. -/
def secondDiff {E : Type*} [AddCommGroup E] (f : E → ℝ) (a b z : E) : ℝ := (f (z+a+b) - f (z+a)) - (f (z+b) - f z)

/-- The third difference of a function of class `C²` is bounded by its supremum
and the supremum of its Laplacian. -/
theorem third_difference_bound : ∃ C : ℝ, 0 < C ∧ ∀ (v : ℂ → ℝ), ContDiff ℝ 2 v →
    ∀ A G : ℝ, (∀ y ∈ closedBall (0:ℂ) 4, |v y| ≤ A) → (∀ y ∈ closedBall (0:ℂ) 4, |Δ v y| ≤ G) →
    ∀ a b h : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖h‖ ≤ 1 →
      |secondDiff v a b h - secondDiff v a b 0| ≤ C * (A * ‖a‖ * ‖b‖ * ‖h‖ + G) := by
  obtain ⟨C, hC0, hC⟩ := third_difference radialPhi_smooth radialPhi_compact
  let c := ∫ y, radialPhi y
  let B := ∫ y, radialTheta y
  let m := volume.real (closedBall (0:ℂ) 4)
  have hc : 0 < c := radialPhi_integral_pos
  have hB : 0 ≤ B := integral_nonneg radialTheta_nonneg
  have hm : 0 ≤ m := measureReal_nonneg
  refine ⟨c⁻¹ * (C*m + 8*B + 1), by positivity, fun v hv A G hA hG a b h ha hb hh => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (mem_closedBall_self (by norm_num)))
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (mem_closedBall_self (by norm_num)))
  let I (p : ℂ) : ℝ := ∫ z, radialPhi (z - p) * v z
  have hcv := hv.continuous
  have hint (p : ℂ) : Integrable fun z => radialPhi (z - p) * v z := by
    refine Continuous.integrable_of_hasCompactSupport
      ((radialPhi_smooth.continuous.comp (continuous_id.sub continuous_const)).mul hcv) ?_
    exact (radialPhi_compact.comp_homeomorph (Homeomorph.subRight p)).mul_right
  have hI (p : ℂ) : I p = radialMean v p 1 := by
    have h1 := integral_add_right_eq_self (μ := volume) (fun z => radialPhi (z - p) * v z) p
    change ∫ z, radialPhi (z - p) * v z = _
    rw [← h1, radialMean]
    simp only [add_sub_cancel_right, one_smul, add_comm p]
  have hp {p : ℂ} (hp : ‖p‖ ≤ 3) : |I p - c * v p| ≤ G * B := by
    rw [hI]
    refine radialMean_sub_le hv p fun y hy => hG y ?_
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ 1 + 3 := (norm_add_le _ _).trans (add_le_add hy hp)
      _ = 4 := by norm_num
  let K (z : ℂ) : ℝ := ((radialPhi (z-(h+a+b)) - radialPhi (z-(h+a))) -
      (radialPhi (z-(h+b)) - radialPhi (z-h))) -
    ((radialPhi (z-(0+a+b)) - radialPhi (z-(0+a))) - (radialPhi (z-(0+b)) - radialPhi (z-0)))
  have s2 (p q : ℂ) : Integrable fun z => radialPhi (z - p) * v z - radialPhi (z - q) * v z :=
    (hint p).sub (hint q)
  have s4 (p q r t : ℂ) : Integrable fun z =>
      (radialPhi (z - p) * v z - radialPhi (z - q) * v z) -
        (radialPhi (z - r) * v z - radialPhi (z - t) * v z) := (s2 p q).sub (s2 r t)
  have hsum : ((I (h+a+b) - I (h+a)) - (I (h+b) - I h)) -
      ((I (0+a+b) - I (0+a)) - (I (0+b) - I 0)) = ∫ z, K z * v z := by
    simp only [I]
    rw [← integral_sub (hint _) (hint _), ← integral_sub (hint _) (hint _),
      ← integral_sub (hint _) (hint _), ← integral_sub (hint _) (hint _),
      ← integral_sub (s2 _ _) (s2 _ _), ← integral_sub (s2 _ _) (s2 _ _),
      ← integral_sub (s4 _ _ _ _) (s4 _ _ _ _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [K]
    ring
  have hKb (z : ℂ) : |K z| ≤ C * ‖a‖ * ‖b‖ * ‖h‖ := by
    have h1 := hC (-a) (-b) (-h) z
    rw [norm_neg, norm_neg, norm_neg, Real.norm_eq_abs] at h1
    convert h1 using 2
    simp only [K, sub_eq_add_neg, neg_add_rev, neg_zero, add_zero, zero_add]
    ring_nf
  have hK0 {z : ℂ} (hz : z ∉ closedBall (0:ℂ) 4) : K z = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have h1 {p : ℂ} (hp : ‖p‖ ≤ 3) : radialPhi (z - p) = 0 := by
      refine radialPhi_zero ?_
      rw [mem_closedBall_zero_iff, not_le]
      linarith [norm_sub_norm_le z p]
    have n1 := norm_add_le h a
    have n2 := norm_add_le (h+a) b
    have n3 := norm_add_le h b
    have n4 := norm_add_le a b
    simp only [K, zero_add]
    rw [h1 (by linarith), h1 (by linarith), h1 (by linarith), h1 (by linarith), h1 (by linarith),
      h1 (by linarith), h1 (by linarith), h1 (by simp)]
    ring
  have hKint : |∫ z, K z * v z| ≤ C * ‖a‖ * ‖b‖ * ‖h‖ * A * m := by
    have h1 : ∫ z, K z * v z = ∫ z in closedBall (0:ℂ) 4, K z * v z := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      rw [hK0 hz, zero_mul]
    rw [h1, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
      fun z hz => ?_
    rw [norm_mul]
    exact mul_le_mul (hKb z) (hA z hz) (norm_nonneg _) (by positivity)
  have n1 := norm_add_le h a
  have n2 := norm_add_le (h+a) b
  have n3 := norm_add_le h b
  have n4 := norm_add_le a b
  have e1 := abs_le.mp (hp (p := h+a+b) (by linarith))
  have e2 := abs_le.mp (hp (p := h+a) (by linarith))
  have e3 := abs_le.mp (hp (p := h+b) (by linarith))
  have e4 := abs_le.mp (hp (p := h) (by linarith))
  have e5 := abs_le.mp (hp (p := 0+a+b) (by rw [zero_add]; linarith))
  have e6 := abs_le.mp (hp (p := 0+a) (by rw [zero_add]; linarith))
  have e7 := abs_le.mp (hp (p := 0+b) (by rw [zero_add]; linarith))
  have e8 := abs_le.mp (hp (p := 0) (by simp))
  rw [← hsum] at hKint
  have e9 := abs_le.mp hKint
  have hfin : |c * (secondDiff v a b h - secondDiff v a b 0)| ≤
      C * ‖a‖ * ‖b‖ * ‖h‖ * A * m + 8 * (G * B) := by
    rw [abs_le, secondDiff, secondDiff]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1,
      e6.2, e7.1, e7.2, e8.1, e8.2, e9.1, e9.2]
  rw [abs_mul, abs_of_pos hc] at hfin
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  refine hfin.trans ?_
  have p1 : 0 ≤ A * ‖a‖ * ‖b‖ * ‖h‖ := by positivity
  nlinarith [mul_nonneg hC0 hm, mul_nonneg (mul_nonneg hC0 hm) hG0, mul_nonneg hB p1,
    mul_nonneg hG0 hB]


/-- A rescaled function near a point, extended to the plane. -/
theorem scaled_global {u : ℂ → ℝ} (hu : ContDiffOn ℝ 2 u (ball (0:ℂ) 1)) {x : ℂ} {R : ℝ}
    (hR : 0 < R) (hx : 10*R ≤ 1 - ‖x‖) : ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧
      ∀ y ∈ closedBall (0:ℂ) 4, v y = u (x + R • y) ∧
        fderiv ℝ v y = R • fderiv ℝ u (x + R • y) ∧ D2 v y = R^2 • D2 u (x + R • y) ∧
        Δ v y = R^2 * Δ u (x + R • y) := by
  have hmem {y : ℂ} (hy : ‖y‖ < 6) : x + R • y ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have h1 : ‖R • y‖ = R * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
    have h2 := norm_add_le x (R • y)
    nlinarith
  have hat {y : ℂ} (hy : ‖y‖ < 6) : ContDiffAt ℝ 2 u (x + R • y) :=
    hu.contDiffAt (isOpen_ball.mem_nhds (hmem hy))
  let b : ContDiffBump (0:ℂ) := ⟨9/2, 5, by norm_num, by norm_num⟩
  let v : ℂ → ℝ := fun y => b y * u (x + R • y)
  have hv : ContDiff ℝ 2 v := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : ‖y‖ < 6
    · exact b.contDiff.contDiffAt.mul ((hat hy).comp y (scaled_contDiff x R).contDiffAt)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      have h1 : y ∉ tsupport b := by
        rw [b.tsupport_eq, mem_closedBall_zero_iff]
        exact fun h => hy (lt_of_le_of_lt h (by norm_num [b]))
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h1] with z hz
      simp only [v, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  refine ⟨v, hv, fun y hy => ?_⟩
  have hy4 := mem_closedBall_zero_iff.mp hy
  have he : v =ᶠ[𝓝 y] fun y => u (x + R • y) := by
    have h1 : ball (0:ℂ) (9/2) ∈ 𝓝 y :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))
    filter_upwards [h1] with z hz
    simp only [v, b.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  have hc := hat (y := y) (by linarith)
  refine ⟨he.eq_of_nhds, ?_, ?_, ?_⟩
  · rw [he.fderiv_eq, fderiv_scaled (hc.differentiableAt (by simp))]
  · rw [he.fderiv.fderiv_eq, fderiv_two_scaled hc]
  · rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_scaled hc]

end SteklovLean.Realization.Assembly
