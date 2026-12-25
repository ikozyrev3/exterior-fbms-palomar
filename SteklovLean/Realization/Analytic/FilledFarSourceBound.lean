module

public import SteklovLean.Realization.Analytic.FilledSourceStripBound

@[expose] public section

/-! For lem:lift: the source of the correction away from the half centre that carries the data. At
distance `≥ 2ρ` from the centre the periodized residual has at most three nonzero terms and its `C^{0,α}`
size is at most a constant times `M ρ^{-2-α}`, where `M` is of order `R ‖f‖`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_0c09c269_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The residual outside the disk of radius `ρ`. -/
theorem residual_exterior_bounds {α : ℝ≥0} {R M ρ : ℝ} (hR : 0 < R) (q : Source ℂ α)
    {S : Set ℂ} (hconv : Convex ℝ S) (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (hglob : R ^ 2 * sourceScaledHolderNorm R q ≤ M)
    (hann : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
      {z : ℂ | z ∈ S ∧ s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q) ≤ M)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {z w : ℂ} (hz : z ∈ S) (hzρ : ρ ≤ ‖z‖)
    (hw : w ∈ S) (hwρ : ρ ≤ ‖w‖) :
    |values q z| ≤ M / ρ ^ 2 ∧
      |values q z - values q w| ≤ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ))) * dist z w ^ (α : ℝ) := by
  have hρα : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  have hval {z : ℂ} (hz : z ∈ S) (hzρ : ρ ≤ ‖z‖) : |values q z| ≤ M / ρ ^ 2 := by
    by_cases h2 : 2 ≤ ‖z‖
    · rw [hzero z h2, abs_zero]; positivity
    · obtain ⟨s, hs0, hs1, h1, h3, h4⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ρ ≤ s ∧ s ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s := by
        rcases le_total ‖z‖ 1 with h | h
        · exact ⟨‖z‖, hρ.trans_le hzρ, h, hzρ, le_rfl, by linarith [norm_nonneg z]⟩
        · exact ⟨1, one_pos, le_rfl, hρ1, h, by linarith [not_le.mp h2]⟩
      have hb := (residual_scale_bounds hR q S hglob hann hs0 hs1 hz h3 h4 hz h3 h4).1
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine le_trans ?_ hb
      gcongr
  have hnear {z w : ℂ} (hz : z ∈ S) (hzρ : ρ ≤ ‖z‖) (hw : w ∈ S) (hzw : ‖z‖ ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2)
      (hd : ‖w‖ ≤ 2 * ‖z‖) :
      |values q z - values q w| ≤ M / (ρ ^ 2 * ρ ^ (α : ℝ)) * dist z w ^ (α : ℝ) := by
    obtain ⟨s, hs0, hs1, h1, h3, h4⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ρ ≤ s ∧ s ≤ ‖z‖ ∧ ‖w‖ ≤ 2 * s := by
      rcases le_total ‖z‖ 1 with h | h
      · exact ⟨‖z‖, hρ.trans_le hzρ, h, hzρ, le_rfl, hd⟩
      · exact ⟨1, one_pos, le_rfl, hρ1, h, by linarith⟩
    have hb := (residual_scale_bounds hR q S hglob hann hs0 hs1 hz h3 (hzw.trans h4) hw
      (h3.trans hzw) h4).2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hb
    calc _ = ρ ^ 2 * (ρ ^ (α : ℝ) * |values q z - values q w|) := by ring
      _ ≤ _ := by
        have := Real.rpow_le_rpow hρ.le h1 α.coe_nonneg
        gcongr
  have hord {z w : ℂ} (hz : z ∈ S) (hzρ : ρ ≤ ‖z‖) (hw : w ∈ S) (hzw : ‖z‖ ≤ ‖w‖) :
      |values q z - values q w| ≤ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ))) * dist z w ^ (α : ℝ) := by
    have hC : 0 ≤ M / (ρ ^ 2 * ρ ^ (α : ℝ)) := by positivity
    have hdα : 0 ≤ dist z w ^ (α : ℝ) := by positivity
    by_cases hdist : dist z w ≤ ‖z‖
    · have hwz : ‖w‖ ≤ 2 * ‖z‖ := by
        have := norm_le_norm_add_norm_sub z w
        rw [dist_eq_norm] at hdist
        linarith
      by_cases hw2 : ‖w‖ ≤ 2
      · exact (hnear hz hzρ hw hzw hw2 hwz).trans (by nlinarith [mul_nonneg hC hdα])
      · by_cases hz2 : 2 ≤ ‖z‖
        · rw [hzero z hz2, hzero w (by linarith), sub_self, abs_zero]; positivity
        · -- a point of norm two on the segment
          obtain ⟨u, hu, hun⟩ : ∃ u ∈ segment ℝ z w, ‖u‖ = 2 := by
            have hc : IsPreconnected (segment ℝ z w) := (convex_segment z w).isPreconnected
            obtain ⟨u, hu, h⟩ := hc.intermediate_value (left_mem_segment ℝ z w)
              (right_mem_segment ℝ z w) (f := fun u => ‖u‖) continuous_norm.continuousOn
              (show (2 : ℝ) ∈ Icc ‖z‖ ‖w‖ from ⟨by linarith, by linarith⟩)
            exact ⟨u, hu, h⟩
          have hdu : dist z u ≤ dist z w := by
            have := (convex_closedBall z (dist z w)).segment_subset
              (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr (dist_comm w z).le) hu
            rwa [Metric.mem_closedBall, dist_comm] at this
          have h1 := hnear hz hzρ (hconv.segment_subset hz hw hu) (by rw [hun]; linarith) hun.le
            (by rw [hun]; linarith)
          rw [hzero u hun.ge] at h1
          rw [hzero w (by linarith)]
          have h2 : dist z u ^ (α : ℝ) ≤ dist z w ^ (α : ℝ) :=
            Real.rpow_le_rpow dist_nonneg hdu α.coe_nonneg
          nlinarith [mul_le_mul_of_nonneg_left h2 hC, mul_nonneg hC hdα]
    · have h1 : ρ ^ (α : ℝ) ≤ dist z w ^ (α : ℝ) :=
        Real.rpow_le_rpow hρ.le (hzρ.trans (not_le.mp hdist).le) α.coe_nonneg
      have h2 : |values q z - values q w| ≤ 2 * (M / ρ ^ 2) := by
        have := abs_sub (values q z) (values q w)
        linarith [hval hz hzρ, hval hw (hzρ.trans hzw)]
      refine h2.trans ?_
      have h3 : M / ρ ^ 2 = M / (ρ ^ 2 * ρ ^ (α : ℝ)) * ρ ^ (α : ℝ) := by field_simp
      rw [h3, mul_assoc]
      gcongr
  refine ⟨hval hz hzρ, ?_⟩
  rcases le_total ‖z‖ ‖w‖ with h | h
  · exact hord hz hzρ hw h
  · rw [abs_sub_comm, dist_comm]; exact hord hw hwρ hz h

section
variable {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t0 : Ici (filledDoublingA d))
  (hcentre : t0.val = filledDoublingA d) (θ0 : ℝ)

/-- The physical point of the `n`-th period. -/
def physicalShift (k t0 θ0 t φ : ℝ) (n : ℤ) : ℂ :=
  (⟨k * (t - t0), k * (φ - θ0)⟩ : ℂ) + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I

theorem physicalShift_re (k t0 θ0 t φ : ℝ) (n : ℤ) :
    (physicalShift k t0 θ0 t φ n).re = k * (t - t0) := by
  simp [physicalShift]

theorem physicalShift_im (k t0 θ0 t φ : ℝ) (n : ℤ) :
    (physicalShift k t0 θ0 t φ n).im = k * (φ - θ0 + n * (2 * Real.pi)) := by
  simp [physicalShift]
  ring

/-- Only three periods contribute if the angle is within one period of the centre. -/
theorem periodizedForcing_three_terms {k : ℝ} (hk : k = filledDoublingScale d t0.val) (hk2 : 1 / 2 ≤ k)
    (q : Source ℂ α) (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0) (t : Ici (filledDoublingA d)) {φ : ℝ}
    (hφ : |φ - θ0| ≤ 2 * Real.pi) :
    filledPhysicalPeriodizedForcing t0 θ0 q (t, (φ : AddCircle (2 * Real.pi))) =
      ∑ n ∈ ({-1, 0, 1} : Finset ℤ), values q (physicalShift k t0.val θ0 t.val φ n) := by
  rw [filledPhysicalPeriodizedForcing_real, ← hk]
  refine tsum_eq_sum fun n hn => hzero _ ?_
  have hn2 : (2 : ℝ) ≤ |(n : ℝ)| := by
    have h : 2 ≤ |n| := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rcases abs_cases n with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact_mod_cast h
  have him := physicalShift_im k t0.val θ0 t.val φ n
  refine le_trans ?_ (Complex.abs_im_le_norm (physicalShift k t0.val θ0 t.val φ n))
  rw [him, abs_mul, abs_of_pos (by linarith : 0 < k)]
  have h1 : |(n : ℝ) * (2 * Real.pi)| = |(n : ℝ)| * (2 * Real.pi) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have h2 := abs_sub_abs_le_abs_sub ((n : ℝ) * (2 * Real.pi)) (-(φ - θ0))
  rw [abs_neg, h1, sub_neg_eq_add, add_comm ((n : ℝ) * (2 * Real.pi))] at h2
  have h3 : 4 ≤ |φ - θ0 + (n : ℝ) * (2 * Real.pi)| := by
    nlinarith [Real.pi_gt_three]
  nlinarith

include hd0 hd hcentre in
/-- The periodized residual away from its centre. -/
theorem periodizedResidual_far_bounds (hα1 : (α : ℝ) ≤ 1) {R M ρ : ℝ} (hR : 0 < R) (q : Source ℂ α)
    (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (hglob : R ^ 2 * sourceScaledHolderNorm R q ≤ M)
    (hann : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
      {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0) ∧
        s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q) ≤ M)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {p p' : FilledCylinder (filledDoublingA d)}
    (hp : 2 * ρ ≤ dist p (t0, (θ0 : AddCircle (2 * Real.pi))))
    (hp' : 2 * ρ ≤ dist p' (t0, (θ0 : AddCircle (2 * Real.pi)))) :
    |filledPhysicalPeriodizedForcing t0 θ0 q p| ≤ 3 * (M / ρ ^ 2) ∧
    |filledPhysicalPeriodizedForcing t0 θ0 q p - filledPhysicalPeriodizedForcing t0 θ0 q p'| ≤
      12 * (M / (ρ ^ 2 * ρ ^ (α : ℝ))) * dist p p' ^ (α : ℝ) := by
  set k := filledDoublingScale d t0.val with hk
  have hkC : k = filledDoublingC d := by rw [hk, hcentre]; exact filledDoublingScale_boundary hd0 hd
  have hk2 : 1 / 2 ≤ k := hkC ▸ filledDoublingC_lower hd
  have hk1 : k ≤ 1 := hkC ▸ (filledDoublingC_upper hd0).trans (by norm_num)
  have hk0 : 0 < k := by linarith
  have hconv := convex_filledDoublingComplexEndDomain (d := d) hk0 (t0.val, θ0)
  have hhalf (u v : AddCircle (2 * Real.pi)) : dist u v ≤ Real.pi := by
    have h := AddCircle.norm_le_half_period (2 * Real.pi) (x := u - v) (by positivity)
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
    rw [dist_eq_norm]
    linarith
  -- membership and lower bound for every period
  have hmem (t : Ici (filledDoublingA d)) (φ : ℝ) (n : ℤ) : physicalShift k t0.val θ0 t.val φ n ∈
      filledDoublingComplexEndDomain d k (t0.val, θ0) := by
    rw [mem_filledDoublingComplexEndDomain_iff hk0, physicalShift_re]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.property _) hk0.le
  have hlow (t : Ici (filledDoublingA d)) (φ : ℝ) (n : ℤ)
      (h : 2 * ρ ≤ dist ((t, (φ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
        (t0, (θ0 : AddCircle (2 * Real.pi)))) : ρ ≤ ‖physicalShift k t0.val θ0 t.val φ n‖ := by
    have h1 : k * |t.val - t0.val| ≤ ‖physicalShift k t0.val θ0 t.val φ n‖ := by
      have := Complex.abs_re_le_norm (physicalShift k t0.val θ0 t.val φ n)
      rwa [physicalShift_re, abs_mul, abs_of_pos hk0] at this
    have h2 : k * dist (φ : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi)) ≤
        ‖physicalShift k t0.val θ0 t.val φ n‖ := by
      have := Complex.abs_im_le_norm (physicalShift k t0.val θ0 t.val φ n)
      rw [physicalShift_im, abs_mul, abs_of_pos hk0] at this
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hk0.le) this
      have e : (φ : AddCircle (2 * Real.pi)) - (θ0 : AddCircle (2 * Real.pi)) =
          ((φ - θ0 + (n : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_add, AddCircle.coe_sub]
        have h0 : (((n : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
          rw [AddCircle.coe_eq_zero_iff]
          exact ⟨n, by simp⟩
        rw [h0, add_zero]
      rw [dist_eq_norm, e]
      exact QuotientAddGroup.norm_mk_le_norm
    rw [Prod.dist_eq] at h
    rcases le_max_iff.mp h with h3 | h3
    · rw [Subtype.dist_eq, Real.dist_eq] at h3
      change 2 * ρ ≤ |t.val - t0.val| at h3
      nlinarith
    · change 2 * ρ ≤ dist (φ : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi)) at h3
      nlinarith
  -- lifts of the two angles
  obtain ⟨t, ψ⟩ := p
  obtain ⟨t', ψ'⟩ := p'
  obtain ⟨h, hh, hhd⟩ := exists_circle_difference_lift ψ (θ0 : AddCircle (2 * Real.pi))
  obtain ⟨φ, hφ, hφd⟩ : ∃ φ : ℝ, (φ : AddCircle (2 * Real.pi)) = ψ ∧ |φ - θ0| ≤ Real.pi :=
    ⟨θ0 + h, by rw [AddCircle.coe_add, ← hh, sub_add_cancel], by
      rw [add_sub_cancel_left, hhd]; exact hhalf _ _⟩
  subst hφ
  obtain ⟨h', hh', hhd'⟩ := exists_circle_difference_lift (φ : AddCircle (2 * Real.pi)) ψ'
  rw [← AddCircle.coe_sub] at hh'
  subst hh'
  have hφ1 : |φ - θ0| ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hφ2 : |φ - h' - θ0| ≤ 2 * Real.pi := by
    have h1 : |h'| ≤ Real.pi := hhd' ▸ hhalf _ _
    have h2 := abs_sub (φ - θ0) h'
    rw [show φ - h' - θ0 = φ - θ0 - h' by ring]
    linarith
  rw [periodizedForcing_three_terms t0 θ0 hk hk2 q hzero t hφ1,
    periodizedForcing_three_terms t0 θ0 hk hk2 q hzero t' hφ2]
  have hcard : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  have hb (n : ℤ) := residual_exterior_bounds hR q hconv hzero hglob hann hM hρ hρ1
    (hmem t φ n) (hlow t φ n hp) (hmem t' (φ - h') n) (hlow t' (φ - h') n hp')
  set D := dist ((t, (φ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
    (t', ((φ - h' : ℝ) : AddCircle (2 * Real.pi))) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hd1 : |t.val - t'.val| ≤ D := by
    rw [hD, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |h'| ≤ D := by rw [hhd', hD, Prod.dist_eq]; exact le_max_right _ _
  have hzz (n : ℤ) : dist (physicalShift k t0.val θ0 t.val φ n)
      (physicalShift k t0.val θ0 t'.val (φ - h') n) ^ (α : ℝ) ≤ 2 * D ^ (α : ℝ) := by
    have h1 : dist (physicalShift k t0.val θ0 t.val φ n)
        (physicalShift k t0.val θ0 t'.val (φ - h') n) ≤ 2 * D := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, physicalShift_re, physicalShift_re, physicalShift_im,
        physicalShift_im, show k * (t.val - t0.val) - k * (t'.val - t0.val) = k * (t.val - t'.val) by ring,
        show k * (φ - θ0 + n * (2 * Real.pi)) - k * (φ - h' - θ0 + n * (2 * Real.pi)) = k * h' by ring,
        abs_mul, abs_mul, abs_of_pos hk0]
      have e1 := mul_le_mul hk1 hd1 (abs_nonneg _) zero_le_one
      have e2 := mul_le_mul hk1 hd2 (abs_nonneg _) zero_le_one
      linarith
    refine (Real.rpow_le_rpow dist_nonneg h1 α.coe_nonneg).trans ?_
    rw [Real.mul_rpow (by norm_num) hD0]
    have e2 : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
    gcongr
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (M / ρ ^ 2) fun n _ => (hb n).1).trans ?_
    rw [hcard, nsmul_eq_mul]
    norm_num
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hC : 0 ≤ M / (ρ ^ 2 * ρ ^ (α : ℝ)) := by
      have : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
      positivity
    refine (Finset.sum_le_card_nsmul _ _ (4 * (M / (ρ ^ 2 * ρ ^ (α : ℝ))) * D ^ (α : ℝ))
      fun n _ => (hb n).2.trans ?_).trans ?_
    · calc _ ≤ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ))) * (2 * D ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hzz n) (by positivity)
        _ = _ := by ring
    · rw [hcard, nsmul_eq_mul]
      exact le_of_eq (by push_cast; ring)

end

section
variable {b a : ℝ} {α : ℝ≥0}

/-- The folded disk of radius `e^{-a}` stays within distance `e^{-a}` of its centre. -/
theorem dist_centreFoldMap_le (s θ : ℝ) (hs : b ≤ s) (ha : 0 ≤ a) (p : FilledCylinder a) :
    dist (centreFoldMap b s θ ha p) ((⟨s, hs⟩ : Ici b), (θ : AddCircle (2 * Real.pi))) ≤ Real.exp (-a) := by
  obtain ⟨x, ψ⟩ := p
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
  have hx : a ≤ x.val := x.property
  have hr : Real.exp (-x.val) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have hr0 := Real.exp_pos (-x.val)
  have hm : centreFoldMap b s θ ha (x, (φ : AddCircle (2 * Real.pi))) =
      filledCylinderFold b (s + Real.exp (-x.val) * Real.cos φ,
        ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi))) := by
    change filledCylinderFold b (s + (logPolarMap ha _).val.1,
      ((θ + (logPolarMap ha _).val.2 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [logPolarMap_real]
  have hf : filledCylinderFold b (s, (θ : AddCircle (2 * Real.pi))) =
      ((⟨s, hs⟩ : Ici b), (θ : AddCircle (2 * Real.pi))) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change b + |s - b| = s
    rw [abs_of_nonneg (sub_nonneg.mpr hs), add_sub_cancel]
  change dist (centreFoldMap b s θ ha (x, (φ : AddCircle (2 * Real.pi)))) _ ≤ _
  rw [hm, ← hf]
  refine ((filledCylinderFold_lipschitz b).dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  refine max_le ?_ ?_
  · change dist (s + Real.exp (-x.val) * Real.cos φ) s ≤ _
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one φ)).trans hr
  · change dist ((θ + Real.exp (-x.val) * Real.sin φ : ℝ) : AddCircle (2 * Real.pi)) (θ : AddCircle _) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one φ)).trans hr

/-- Hölder bounds on the image of the folded disk give a bound for the source in log-polar coordinates. -/
theorem norm_centrePull_le_on (hα1 : (α : ℝ) ≤ 1) (s θ : ℝ) (ha : 0 ≤ a) (g : FilledCylinderSource b α)
    {H : ℝ} (hH : 0 ≤ H) (D : Set (FilledCylinder b)) (hD : ∀ p, centreFoldMap b s θ ha p ∈ D)
    (h0 : ∀ p ∈ D, |values g p| ≤ H)
    (h1 : ∀ p ∈ D, ∀ q ∈ D, |values g p - values g q| ≤ H * dist p q ^ (α : ℝ)) :
    ‖centrePull b s θ ha g‖ ≤ 6 * H := by
  refine norm_source_le_of_real_bounds _ (by positivity) (fun p => ?_) (fun p q => ?_)
  · exact (h0 _ (hD p)).trans (by linarith)
  · refine (h1 _ (hD p) _ (hD q)).trans ?_
    have h2 := Real.rpow_le_rpow dist_nonneg ((centreFoldMap_lipschitz b s θ ha).dist_le_mul p q)
      α.coe_nonneg
    rw [Real.mul_rpow (by positivity) dist_nonneg] at h2
    have h3 : ((6 : ℝ≥0) : ℝ) ^ (α : ℝ) ≤ 6 := by
      calc ((6 : ℝ≥0) : ℝ) ^ (α : ℝ) ≤ ((6 : ℝ≥0) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 6 := by norm_num
    have hd : 0 ≤ dist p q ^ (α : ℝ) := by positivity
    calc _ ≤ H * (((6 : ℝ≥0) : ℝ) ^ (α : ℝ) * dist p q ^ (α : ℝ)) := by gcongr
      _ ≤ H * (6 * dist p q ^ (α : ℝ)) := by gcongr
      _ = _ := by ring

theorem norm_strip_square_centrePull_le (hα1 : (α : ℝ) ≤ 1) (s θ : ℝ) (ha : 0 ≤ a)
    (g : FilledCylinderSource b α) {N : ℝ} (hN : ‖centrePull b s θ ha g‖ ≤ N) (l l' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a l l')
      (sourceProduct (logPolarSquare ha hα1) (centrePull b s θ ha g))‖ ≤ 288 * N := by
  refine (norm_nonexpandingSourcePullback_le _ _ _).trans ((norm_sourceProduct_le _ _).trans ?_)
  have h1 := norm_logPolarSquare_le (a := a) ha hα1
  calc _ ≤ 2 * 144 * N := by gcongr
    _ = _ := by ring

end

section
variable {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)

include hd0 hd in
/-- `k(t)²` on `a ≤ t ≤ τ`: value and Lipschitz bounds by `k(τ)²`. -/
theorem filledDoublingScale_sq_bounds {t t' τ : ℝ} (ht : filledDoublingA d ≤ t) (hτ : t ≤ τ)
    (ht' : filledDoublingA d ≤ t') (hτ' : t' ≤ τ) :
    filledDoublingScale d t ^ 2 ≤ filledDoublingScale d τ ^ 2 ∧
    |filledDoublingScale d t ^ 2 - filledDoublingScale d t' ^ 2| ≤
      2 * filledDoublingScale d τ ^ 2 * |t - t'| := by
  have hA : 0 ≤ filledDoublingA d := filledDoublingA_nonneg hd
  set w := filledDoublingC d * Real.sqrt (1 - filledDoublingC d ^ 2) with hw
  have hw0 : 0 ≤ w := mul_nonneg (filledDoublingC_pos hd).le (Real.sqrt_nonneg _)
  have hmono {u : ℝ} (h1 : filledDoublingA d ≤ u) (h2 : u ≤ τ) :
      0 ≤ w * Real.cosh u ∧ w * Real.cosh u ≤ w * Real.cosh τ := by
    refine ⟨mul_nonneg hw0 (Real.cosh_pos _).le, mul_le_mul_of_nonneg_left ?_ hw0⟩
    rw [Real.cosh_le_cosh, abs_of_nonneg (hA.trans h1), abs_of_nonneg (hA.trans (h1.trans h2))]
    exact h2
  have hlip : |w * Real.cosh t - w * Real.cosh t'| ≤ w * Real.cosh τ * |t - t'| := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => w * Real.cosh y) (f' := fun y => w * Real.sinh y) (C := w * Real.cosh τ)
      (s := Icc (filledDoublingA d) τ)
      (fun y _ => ((Real.hasDerivAt_cosh y).const_mul w).hasDerivWithinAt)
      (fun y hy => by
        have h0 : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr (hA.trans hy.1)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 h0)]
        exact (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le hw0).trans (hmono hy.1 hy.2).2)
      (convex_Icc _ _) ⟨ht', hτ'⟩ ⟨ht, hτ⟩
    exact hm
  obtain ⟨p0, p1⟩ := hmono ht hτ
  obtain ⟨q0, q1⟩ := hmono ht' hτ'
  change (w * Real.cosh t) ^ 2 ≤ (w * Real.cosh τ) ^ 2 ∧
    |(w * Real.cosh t) ^ 2 - (w * Real.cosh t') ^ 2| ≤ 2 * (w * Real.cosh τ) ^ 2 * |t - t'|
  set A := w * Real.cosh t
  set B := w * Real.cosh t'
  set W := w * Real.cosh τ
  refine ⟨by gcongr, ?_⟩
  rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + B)]
  calc _ ≤ W * |t - t'| * (2 * W) :=
        mul_le_mul hlip (by linarith) (by linarith) (mul_nonneg (p0.trans p1) (abs_nonneg _))
    _ = _ := by ring

end


end Steklov.Realization.Analytic
