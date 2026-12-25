module

public import SteklovLean.Realization.Analytic.FullCorrectionAnnulusSchauder
public import SteklovLean.Realization.Analytic.HalfCorrectionCompactBound

@[expose] public section

/-! For lem:lift, full centres: the correction of the canonical lift away from its centre. Compared with half centres
the conformal scale `k` at the centre is only bounded below by `1/2`; it enters the Hölder bounds of the periodized
residual through the factor `max 1 k`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d6668a44_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem filledDoublingScale_ge_half {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {t : ℝ} (ht : filledDoublingA d ≤ t) :
    1 / 2 ≤ filledDoublingScale d t := by
  have h1 := (filledDoublingScale_sq_bounds hd0 hd le_rfl ht le_rfl ht).1
  have h2 := filledDoublingScale_pos hd0 hd ht
  have h3 : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [filledDoublingScale_boundary hd0 hd]; exact filledDoublingC_lower hd
  exact h3.trans ((pow_le_pow_iff_left₀ (by linarith) h2.le (by norm_num)).mp h1)

section
variable {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)

include hd0 hd in
/-- The periodized residual away from its centre. -/
theorem periodizedResidual_far_bounds_general (hα1 : (α : ℝ) ≤ 1) {R M ρ : ℝ} (hR : 0 < R) (q : Source ℂ α)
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
      12 * (M * max 1 (filledDoublingScale d t0.val) / (ρ ^ 2 * ρ ^ (α : ℝ))) * dist p p' ^ (α : ℝ) := by
  set k := filledDoublingScale d t0.val with hk
  have hk2 : 1 / 2 ≤ k := filledDoublingScale_ge_half hd0 hd t0.property
  set κ := max 1 k with hκ
  have hk1 : k ≤ κ := le_max_right _ _
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 < κ := by linarith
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
      (physicalShift k t0.val θ0 t'.val (φ - h') n) ^ (α : ℝ) ≤ 2 * κ * D ^ (α : ℝ) := by
    have h1 : dist (physicalShift k t0.val θ0 t.val φ n)
        (physicalShift k t0.val θ0 t'.val (φ - h') n) ≤ 2 * κ * D := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, physicalShift_re, physicalShift_re, physicalShift_im,
        physicalShift_im, show k * (t.val - t0.val) - k * (t'.val - t0.val) = k * (t.val - t'.val) by ring,
        show k * (φ - θ0 + n * (2 * Real.pi)) - k * (φ - h' - θ0 + n * (2 * Real.pi)) = k * h' by ring,
        abs_mul, abs_mul, abs_of_pos hk0]
      have e1 := mul_le_mul hk1 hd1 (abs_nonneg _) hκ0.le
      have e2 := mul_le_mul hk1 hd2 (abs_nonneg _) hκ0.le
      linarith
    refine (Real.rpow_le_rpow dist_nonneg h1 α.coe_nonneg).trans ?_
    rw [Real.mul_rpow (by positivity) hD0]
    have e2 : (2 * κ) ^ (α : ℝ) ≤ 2 * κ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 * κ) hα1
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
    refine (Finset.sum_le_card_nsmul _ _ (4 * (M * κ / (ρ ^ 2 * ρ ^ (α : ℝ))) * D ^ (α : ℝ))
      fun n _ => (hb n).2.trans ?_).trans ?_
    · calc _ ≤ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ))) * (2 * κ * D ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hzz n) (by positivity)
        _ = _ := by ring
    · rw [hcard, nsmul_eq_mul]
      exact le_of_eq (by push_cast; ring)

include hd0 hd in
/-- The strip bound for the source of the correction around a point away from the centre of the data. -/
theorem periodizedSource_far_strip_bound_general (hα1 : (α : ℝ) ≤ 1) {R M ρ : ℝ} (hR : 0 < R) (q : Source ℂ α)
    (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → values q z = 0)
    (hglob : R ^ 2 * sourceScaledHolderNorm R q ≤ M)
    (hann : ∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val ^ 2 • sourceRestriction
      {z : ℂ | z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val, θ0) ∧
        s.val ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * s.val} q) ≤ M)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (g : FilledCylinderSource (filledDoublingA d) α)
    (hg : ∀ p, values g p = filledDoublingScale d p.1.val ^ 2 * filledPhysicalPeriodizedForcing t0 θ0 q p)
    {a : ℝ} (ha : 0 ≤ a) (s : Ici (filledDoublingA d)) (θ : ℝ)
    (hfar : 2 * ρ + Real.exp (-a) ≤ dist ((s, (θ : AddCircle (2 * Real.pi))) :
      FilledCylinder (filledDoublingA d)) (t0, (θ0 : AddCircle (2 * Real.pi)))) (l l' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a l l') (sourceProduct (logPolarSquare ha hα1)
      (centrePull (filledDoublingA d) s.val θ ha g))‖ ≤
      41472 * (filledDoublingScale d (s.val + 1) ^ 2 *
        (M * max 1 (filledDoublingScale d t0.val) / (ρ ^ 2 * ρ ^ (α : ℝ)))) := by
  set W := filledDoublingScale d (s.val + 1) with hW
  set κ := max 1 (filledDoublingScale d t0.val) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  set C := M * κ / (ρ ^ 2 * ρ ^ (α : ℝ)) with hC
  have hρα : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  have hC0 : 0 ≤ C := by positivity
  have hMC : M / ρ ^ 2 ≤ C := by
    refine (div_le_div_of_nonneg_right (le_mul_of_one_le_right hM hκ1) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hρ.le hρ1 α.coe_nonneg)
  have ha1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let c : FilledCylinder (filledDoublingA d) := (s, (θ : AddCircle (2 * Real.pi)))
  let D : Set (FilledCylinder (filledDoublingA d)) := {p | dist p c ≤ Real.exp (-a)}
  have hDt {p : FilledCylinder (filledDoublingA d)} (hp : p ∈ D) : p.1.val ≤ s.val + 1 := by
    have h1 : |p.1.val - s.val| ≤ dist p c := by
      rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have h2 : dist p c ≤ Real.exp (-a) := hp
    linarith [le_abs_self (p.1.val - s.val)]
  have hDf {p : FilledCylinder (filledDoublingA d)} (hp : p ∈ D) :
      2 * ρ ≤ dist p (t0, (θ0 : AddCircle (2 * Real.pi))) := by
    have h1 : dist p c ≤ Real.exp (-a) := hp
    have h2 := dist_triangle c p (t0, (θ0 : AddCircle (2 * Real.pi)))
    rw [dist_comm c p] at h2
    linarith
  have hpull : ‖centrePull (filledDoublingA d) s.val θ ha g‖ ≤ 6 * (24 * (W ^ 2 * C)) := by
    refine norm_centrePull_le_on hα1 s.val θ ha g (by positivity) D
      (fun p => dist_centreFoldMap_le s.val θ s.property ha p) (fun p hp => ?_) (fun p hp p' hp' => ?_)
    · obtain ⟨b1, -⟩ := periodizedResidual_far_bounds_general hd0 hd t0 θ0 hα1 hR q hzero hglob hann hM hρ
        hρ1 (hDf hp) (hDf hp)
      obtain ⟨k1, -⟩ := filledDoublingScale_sq_bounds hd0 hd p.1.property (hDt hp) p.1.property (hDt hp)
      rw [hg, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc _ ≤ W ^ 2 * (3 * C) := mul_le_mul k1 (b1.trans (by linarith)) (abs_nonneg _) (sq_nonneg _)
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg W) hC0]
    · obtain ⟨b1, b2⟩ := periodizedResidual_far_bounds_general hd0 hd t0 θ0 hα1 hR q hzero hglob hann hM hρ
        hρ1 (hDf hp) (hDf hp')
      obtain ⟨-, k2⟩ := filledDoublingScale_sq_bounds hd0 hd p.1.property (hDt hp) p'.1.property (hDt hp')
      obtain ⟨k1, -⟩ := filledDoublingScale_sq_bounds hd0 hd p'.1.property (hDt hp') p'.1.property (hDt hp')
      set δ := dist p p' with hδ
      have hδ0 : 0 ≤ δ := dist_nonneg
      have hδ2 : δ ≤ 2 := by
        have h1 : dist p c ≤ Real.exp (-a) := hp
        have h2 : dist p' c ≤ Real.exp (-a) := hp'
        have h3 := dist_triangle_right p p' c
        linarith
      have hδα : δ ≤ 2 * δ ^ (α : ℝ) := by
        have h1 : δ / 2 ≤ (δ / 2) ^ (α : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (by positivity) (by linarith) α.coe_nonneg hα1
        have h2 : (δ / 2) ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) α.coe_nonneg
        linarith
      have ht : |p.1.val - p'.1.val| ≤ δ := by
        rw [hδ, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
      rw [hg, hg]
      set u := filledDoublingScale d p.1.val ^ 2
      set u' := filledDoublingScale d p'.1.val ^ 2 with hu'
      set P := filledPhysicalPeriodizedForcing t0 θ0 q p
      set P' := filledPhysicalPeriodizedForcing t0 θ0 q p'
      have e : u * P - u' * P' = (u - u') * P + u' * (P - P') := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _ : 0 ≤ u')]
      have t1 : |u - u'| * |P| ≤ 2 * W ^ 2 * (2 * δ ^ (α : ℝ)) * (3 * C) := by
        refine mul_le_mul (k2.trans ?_) (b1.trans (by linarith)) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (ht.trans hδα) (by positivity)
      have t2 : u' * |P - P'| ≤ W ^ 2 * (12 * C * δ ^ (α : ℝ)) :=
        mul_le_mul k1 b2 (abs_nonneg _) (sq_nonneg _)
      calc _ ≤ 2 * W ^ 2 * (2 * δ ^ (α : ℝ)) * (3 * C) + W ^ 2 * (12 * C * δ ^ (α : ℝ)) :=
            add_le_add t1 t2
        _ = _ := by ring
  exact (norm_strip_square_centrePull_le hα1 s.val θ ha g hpull l l').trans_eq (by ring)

end

/-- **The correction of the canonical lift from a full centre, around every point away from the centre.** `T` bounds the
gradient constant `4P (1 + |log R|)²` at height `s + 1` and the source, which is polynomial in `ρ⁻¹`; `K`
bounds the crude norm. In log-polar coordinates around `(s, θ)` the unit `C^{2,α}` size of the correction
at `-log r ≥ a + 5k`, `α^k log (K/T) ≤ 1`, is at most `Λ T`, and `Λ` depends only on `α`. -/
theorem fullCorrection_far_schauder {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L ρ a : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ)
      (hδ1 : δ < 1), t.val ≤ filledDoublingT d + L → 0 < ρ → ρ ≤ 1 → ∀ (ha : 0 ≤ a)
      (s : Ici (filledDoublingA d)) (θ : ℝ),
      2 * ρ + Real.exp (-a) ≤ dist ((s, (θ : AddCircle (2 * Real.pi))) :
        FilledCylinder (filledDoublingA d)) (t, (θ0 : AddCircle (2 * Real.pi))) →
      ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ},
      let J := fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
      let hB := fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
      0 < T → T ≤ K →
      4 * holeGlobalNativeStripLogRateConstant α δ L d t.val (s.val + 1) ‖f‖ *
        (1 + |Real.log R|) ^ 2 ≤ T →
      41472 * (filledDoublingScale d (s.val + 1) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ *
          max 1 (filledDoublingScale d t.val) /
          (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      ∀ x : Ici a, a + 5 * (k : ℝ) ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB s.val θ a).jet ha hα1.le) x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := nativeCorrection_centre_schauder hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L ρ a hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht hρ hρ1 ha s θ hfar f T K J hB hT hTK hP hS hK
    k hk x hx φ
  have hb := fullCorrectionJet_first_bounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 ht f (s.val + 1)
  have hP0 := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val (s.val + 1) ‖f‖
  set P := holeGlobalNativeStripLogRateConstant α δ L d t.val (s.val + 1) ‖f‖ with hPdef
  have h0 : P * R * (1 + |Real.log R|) ^ 2 ≤ T := by
    refine le_trans ?_ hP
    have h1 : 0 ≤ P * (1 + |Real.log R|) ^ 2 := by positivity
    nlinarith
  have hq := fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfull hR hR1 hα hα1 f
  have hc := fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
  have hcut := cut_scale_arithmetic hR (holeResidualSharpCompactConstant_nonneg hα)
    (holeGlobalMetricResidualConstant_nonneg hα) (norm_nonneg f) hq.2.2.2.2.2.1
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)
  refine h hd0.le hd hδ.le hδ1.le _ _ hc.2.1 s.val θ s.property ha hT hTK
    ((mul_le_mul_of_nonneg_left (norm_fullCorrectionJet_le hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 ht f)
      (by norm_num)).trans hK)
    (fun p hp => (hb p hp).1.trans h0) (fun p hp => (hb p hp).2.1.trans hP)
    (fun p hp => (hb p hp).2.2.trans hP) (fun x _ => ?_) k hk x hx φ
  exact (periodizedSource_far_strip_bound_general hd0.le hd t θ0 hα1.le hR
    (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfull hR hR1 hα hα1 f).val hq.2.2.2.2.2.2.2.2 hcut.1
    (fun s => (hq.2.2.2.2.2.2.2.1 s).trans hcut.2) hM0 hρ hρ1 _
    (nativeCorrectionSource_values hd0.le hd hα1.le hδ.le hδ1.le _ _ _ hc.1) ha s θ hfar _ _).trans hS


/-- **The correction of the canonical full-centre lift on the compact part of the sheet.** On the part of
`t ≤ b` at distance `≥ 4ρ` from the centre the scaled `C^{2,α}` norm of the correction, at any scale `h`,
is at most `Λ max(1, h)³ ρ^{-3} e^{15k} T`, and `Λ` depends only on `α`. `T` bounds the gradient constant at
heights in `[a + 1, b + 2]` and the source, `K` the crude norm, `α^k log (K/T) ≤ 1`. -/
theorem fullCorrection_compact_bound {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L ρ b h : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1),
      t.val ≤ filledDoublingT d + L → 0 < ρ → ρ ≤ 1 → 0 ≤ h → ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ},
      0 < T → T ≤ K →
      (∀ u ∈ Icc (filledDoublingA d + 1) (b + 2),
        4 * holeGlobalNativeStripLogRateConstant α δ L d t.val u ‖f‖ * (1 + |Real.log R|) ^ 2 ≤ T) →
      41472 * (filledDoublingScale d (b + 2) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ *
          max 1 (filledDoublingScale d t.val) /
          (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      filledScaledPatchC2Norm h {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ b ∧
          4 * ρ ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))}
        (fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) ≤
        Λ * (max 1 h ^ 3 * ((ρ⁻¹) ^ 3 * Real.exp (15 * k) * T)) := by
  obtain ⟨Λ, hΛ, hfar⟩ := fullCorrection_far_schauder hα hα1
  refine ⟨9 * (132 * Λ * Real.exp 6), ?_, ?_⟩
  · nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)]
  intro d δ R L ρ b h hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht hρ hρ1 hh f T K hT hTK hP hS hK k hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha : 0 ≤ Real.log ρ⁻¹ := Real.log_nonneg ((one_le_inv₀ hρ).mpr hρ1)
  have hea : Real.exp (-Real.log ρ⁻¹) = ρ := by
    rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hρ), inv_inv]
  have hr0 := Real.exp_pos (-(Real.log ρ⁻¹ + 5 * k + 2))
  have hrρ : Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) ≤ ρ :=
    (Real.exp_le_exp.mpr (by linarith)).trans hea.le
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)
  refine compact_patch_norm_le hα hα1.le _
    (fullCorrectionJet_neumann hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) hρ ha hh hΛ hT.le k _ ?_ ?_
  · intro u θ hp x hx φ
    have hu : filledDoublingA d ≤ u.val := u.property
    have hub : u.val ≤ b := hp.1
    let s : Ici (filledDoublingA d) :=
      ⟨u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)), by simp only [mem_Ici]; linarith⟩
    have hs : s.val + 1 ∈ Icc (filledDoublingA d + 1) (b + 2) := by
      change filledDoublingA d + 1 ≤ u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) + 1 ∧
        u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) + 1 ≤ b + 2
      constructor <;> linarith
    refine hfar hd0 hd t θ0 hfull hR hR1 hδ hδ1 ht hρ hρ1 ha s θ ?_ f hT hTK (hP _ hs)
      (scale_source_monotone_of_le hd0.le hd α (mul_nonneg hM0 (zero_le_one.trans (le_max_left _ _))) hρ
        (by linarith [hs.1]) hs.2 hS) hK k hk x hx φ
    have h1 : dist ((u, (θ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
        (s, (θ : AddCircle (2 * Real.pi))) ≤ ρ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      change |u.val - (u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)))| ≤ ρ
      rw [sub_add_cancel_left, abs_neg, abs_of_pos hr0]
      exact hrρ
    have h2 := dist_triangle ((u, (θ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
      (s, (θ : AddCircle (2 * Real.pi))) (t, (θ0 : AddCircle (2 * Real.pi)))
    rw [hea]
    linarith [hp.2]
  · intro p hp
    have hpb : p.1.val ≤ b := hp.1
    have hpa : filledDoublingA d ≤ p.1.val := p.1.property
    have hb2 := hP (b + 2) ⟨by linarith, le_rfl⟩
    obtain ⟨f0, f1, f2⟩ := fullCorrectionJet_first_bounds hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 ht f
      (b + 2) p (by linarith)
    exact ⟨f0.trans (value_bound_arithmetic (holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val
      (b + 2) ‖f‖) hR1 (sq_nonneg _) hb2), f1.trans hb2, f2.trans hb2⟩


end Steklov.Realization.Analytic
