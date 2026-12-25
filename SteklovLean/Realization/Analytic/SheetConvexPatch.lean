module

public import SteklovLean.Realization.Analytic.SheetJetDifference

@[expose] public section

/-! **Convex patches on a sheet with holes.** The comparisons of charts hold on convex patches. Two nearby points of the sheet, close to a hole, need not lie in a common convex
patch, but each of them lies in a convex patch together with a third point, which is the first one moved away from the centre of the hole. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric
set_option autoImplicit false
local instance localInstance_baf3492b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **Moving away from the centre.** `w`, `w'` are two points outside the disk of radius `s`, at distance `e ≤ |w|/8`. The point `(1 + e/|w|) w` lies in both half planes
`⟨w, ·⟩ > s |w|` and `⟨w', ·⟩ > s |w'|`. -/
theorem half_planes {w₁ w₂ w₁' w₂' R R' e s : ℝ} (hR : 0 < R) (hR' : 0 < R') (e0 : 0 ≤ e) (h : R ^ 2 = w₁ ^ 2 + w₂ ^ 2) (h' : R' ^ 2 = w₁' ^ 2 + w₂' ^ 2)
    (he : e ^ 2 = (w₁ - w₁') ^ 2 + (w₂ - w₂') ^ 2) (h1 : 8 * e ≤ R) (h2 : 7 * e ≤ R') (hs : s < R) (hs' : s < R') :
    s * R < w₁ * ((1 + e / R) * w₁) + w₂ * ((1 + e / R) * w₂) ∧ s * R' < w₁' * ((1 + e / R) * w₁) + w₂' * ((1 + e / R) * w₂) := by
  have q0 : 0 ≤ e / R := div_nonneg e0 hR.le
  have q1 : e / R ≤ 1 := by rw [div_le_one hR]; linarith
  have q2 : e / R * R = e := div_mul_cancel₀ _ hR.ne'
  constructor
  · have e1 : w₁ * ((1 + e / R) * w₁) + w₂ * ((1 + e / R) * w₂) = (1 + e / R) * R ^ 2 := by rw [h]; ring
    rw [e1]
    nlinarith [mul_nonneg q0 (sq_nonneg R), mul_lt_mul_of_pos_right hs hR]
  · set I := w₁' * w₁ + w₂' * w₂ with hI
    have e1 : w₁' * ((1 + e / R) * w₁) + w₂' * ((1 + e / R) * w₂) = (1 + e / R) * I := by rw [hI]; ring
    have e2 : 2 * I = R ^ 2 + R' ^ 2 - e ^ 2 := by rw [h, h', he, hI]; ring
    have e3 : R * R' - e ^ 2 / 2 ≤ I := by nlinarith [sq_nonneg (R - R')]
    have e4 : R * R' ≤ (1 + e / R) * I := by
      have k1 : (1 + e / R) * (R * R' - e ^ 2 / 2) ≤ (1 + e / R) * I := mul_le_mul_of_nonneg_left e3 (by linarith)
      have k2 : (1 + e / R) * (R * R' - e ^ 2 / 2) = R * R' + e * R' - (1 + e / R) * (e ^ 2 / 2) := by
        linear_combination R' * q2
      have k3 : (1 + e / R) * (e ^ 2 / 2) ≤ e ^ 2 := by nlinarith [sq_nonneg e]
      nlinarith
    rw [e1]
    nlinarith [mul_lt_mul_of_pos_right hs hR']

/-- A point of the half plane lies outside the disk. -/
theorem half_plane_outside {w₁ w₂ v₁ v₂ R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (h : R ^ 2 = w₁ ^ 2 + w₂ ^ 2) (hv : s * R < w₁ * v₁ + w₂ * v₂) : s < √(v₁ ^ 2 + v₂ ^ 2) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  have h1 : (s * R) ^ 2 < (w₁ * v₁ + w₂ * v₂) ^ 2 := pow_lt_pow_left₀ hv (by positivity) two_ne_zero
  have h2 : (w₁ * v₁ + w₂ * v₂) ^ 2 ≤ R ^ 2 * (v₁ ^ 2 + v₂ ^ 2) := by rw [h]; nlinarith [sq_nonneg (w₁ * v₂ - w₂ * v₁)]
  have h3 : R ^ 2 * s ^ 2 < R ^ 2 * (v₁ ^ 2 + v₂ ^ 2) := by linarith [mul_pow s R 2]
  exact lt_of_mul_lt_mul_left h3 (sq_nonneg R)

theorem half_plane_self {w₁ w₂ R s : ℝ} (hR : 0 < R) (h : R ^ 2 = w₁ ^ 2 + w₂ ^ 2) (hs : s < R) : s * R < w₁ * w₁ + w₂ * w₂ := by
  linarith [mul_lt_mul_of_pos_right hs hR, sq R, sq w₁, sq w₂]

theorem convex_half_plane (w₁ w₂ t c m : ℝ) : Convex ℝ {y : ℝ × ℝ | m < w₁ * (y.1 - t) + w₂ * (y.2 - c)} := by
  have e : {y : ℝ × ℝ | m < w₁ * (y.1 - t) + w₂ * (y.2 - c)} =
      (w₁ • LinearMap.fst ℝ ℝ ℝ + w₂ • LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioi (m + w₁ * t + w₂ * c) := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, mem_Ioi, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [e]
  exact (convex_Ioi _).linear_preimage _

variable {ι : Type*} {a S : ℝ} {τ c Sh κ : ι → ℝ}

set_option maxHeartbeats 600000 in
/-- **Two nearby points of the sheet are joined by two convex patches** inside the sheet. -/
theorem exists_convex_patches (hP : SheetPieces a S τ c Sh κ) {p p' : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) (hp' : p' ∈ openSheet a τ c Sh) {s η : ℝ}
    (hs : IsScaleAt τ c s p) (h0 : 0 < η) (hη : 16 * η ≤ s) (hd : 8 * dist p p' < η) :
    ∃ (x : ℝ × ℝ) (D D' : Set (ℝ × ℝ)), (IsOpen D ∧ Convex ℝ D ∧ D ⊆ ball p η ∧ D ⊆ openSheet a τ c Sh ∧ p ∈ D ∧ x ∈ D) ∧
      (IsOpen D' ∧ Convex ℝ D' ∧ D' ⊆ ball p η ∧ D' ⊆ openSheet a τ c Sh ∧ p' ∈ D' ∧ x ∈ D') ∧ dist p x ≤ 2 * dist p p' ∧ dist p' x ≤ 4 * dist p p' := by
  have d0 : 0 ≤ dist p p' := dist_nonneg
  have op : IsOpen {y : ℝ × ℝ | a < y.1} := isOpen_lt continuous_const continuous_fst
  have cp : Convex ℝ {y : ℝ × ℝ | a < y.1} := (convex_Ioi a).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have pb : p' ∈ ball p η := by rw [mem_ball, dist_comm]; linarith
  have far (j) (y) (hy : y ∈ ball p η) : holeDist (τ j) (c j) p - 2 * η < holeDist (τ j) (c j) y := by
    have h1 := holeDist_sub_le (τ j) (c j) p y
    rw [mem_ball, dist_comm] at hy
    linarith
  by_cases hi : ∃ i, holeDist (τ i) (c i) p < Sh i + 2 * η
  · obtain ⟨i, hi⟩ := hi
    have hSi := hP.hole_pos i
    have hg := hP.gap i
    have hκ1 := hP.le_one i
    have hsi := hs.le_dist i
    have hs1 := hs.le_one
    have hiκ : holeDist (τ i) (c i) p ≤ κ i := by linarith
    have hother (j) (hj : i ≠ j) (y) (hy : y ∈ ball p η) : Sh j < holeDist (τ j) (c j) y := by
      have h1 := hP.disjoint i j hj p hiκ
      linarith [far j y hy, hs.le_dist j, hP.gap j, hP.hole_pos j]
    obtain ⟨n, hn1, hn2⟩ := exists_centre_image (τ i) (c i) p
    set c' := c i + n * (2 * Real.pi) with hc'
    set R := holeDist (τ i) (c i) p with hRd
    have hR : 0 < R := hSi.trans (hp.2 i)
    have hRsq : R ^ 2 = (p.1 - τ i) ^ 2 + (p.2 - c') ^ 2 := by rw [hn2, Real.sq_sqrt (by positivity)]
    have hle2 : |p.2 - c'| ≤ R := by rw [hn2]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 - τ i)])
    have hle1 : |p.1 - τ i| ≤ R := by rw [hn2]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.2 - c')])
    have hdist (y) (hy : y ∈ ball p η) : holeDist (τ i) (c i) y = √((y.1 - τ i) ^ 2 + (y.2 - c') ^ 2) := by
      rw [← holeDist_centre_shift (τ i) (c i) n, ← hc', holeDist_of_abs_lt]
      have h1 : |y.2 - p.2| < η := (by rw [← Real.dist_eq]; exact le_max_right _ _ : |y.2 - p.2| ≤ dist y p).trans_lt hy
      have h2 := abs_sub_le y.2 p.2 c'
      linarith [Real.pi_gt_three]
    set R' := holeDist (τ i) (c i) p' with hRd'
    have hR' : 0 < R' := hSi.trans (hp'.2 i)
    have hRsq' : R' ^ 2 = (p'.1 - τ i) ^ 2 + (p'.2 - c') ^ 2 := by rw [hRd', hdist p' pb, Real.sq_sqrt (by positivity)]
    set e := √(((p.1 - τ i) - (p'.1 - τ i)) ^ 2 + ((p.2 - c') - (p'.2 - c')) ^ 2) with hed
    have e0 : 0 ≤ e := Real.sqrt_nonneg _
    have hesq : e ^ 2 = ((p.1 - τ i) - (p'.1 - τ i)) ^ 2 + ((p.2 - c') - (p'.2 - c')) ^ 2 := Real.sq_sqrt (by positivity)
    have m1 : |p.1 - p'.1| ≤ dist p p' := by rw [← Real.dist_eq]; exact le_max_left _ _
    have m2 : |p.2 - p'.2| ≤ dist p p' := by rw [← Real.dist_eq]; exact le_max_right _ _
    have he2 : e ≤ 2 * dist p p' := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have a1 := sq_le_sq' (abs_le.mp m1).1 (abs_le.mp m1).2
      have a2 := sq_le_sq' (abs_le.mp m2).1 (abs_le.mp m2).2
      nlinarith
    have hRR' : R - 2 * dist p p' ≤ R' := holeDist_sub_le (τ i) (c i) p p'
    obtain ⟨x1, x2⟩ := half_planes hR hR' e0 hRsq hRsq' hesq (by linarith) (by linarith) (hp.2 i) (hp'.2 i)
    let x : ℝ × ℝ := (τ i + (1 + e / R) * (p.1 - τ i), c' + (1 + e / R) * (p.2 - c'))
    have q0 : 0 ≤ e / R := div_nonneg e0 hR.le
    have q2 : e / R * R = e := div_mul_cancel₀ _ hR.ne'
    have hpx : dist p x ≤ e := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · rw [show p.1 - x.1 = -(e / R * (p.1 - τ i)) by simp only [x]; ring, abs_neg, abs_mul, abs_of_nonneg q0]
        exact (mul_le_mul_of_nonneg_left hle1 q0).trans q2.le
      · rw [show p.2 - x.2 = -(e / R * (p.2 - c')) by simp only [x]; ring, abs_neg, abs_mul, abs_of_nonneg q0]
        exact (mul_le_mul_of_nonneg_left hle2 q0).trans q2.le
    have hxb : x ∈ ball p η := by rw [mem_ball, dist_comm]; linarith
    have hxa : a < x.1 := by
      rcases hP.side i with h | h
      · have h1 : 0 ≤ e / R * (p.1 - τ i) := mul_nonneg q0 (by rw [h]; linarith [hp.1])
        have h2 : x.1 = p.1 + e / R * (p.1 - τ i) := by simp only [x]; ring
        rw [h2]; linarith [hp.1]
      · have h1 : |p.1 - x.1| ≤ dist p x := by rw [← Real.dist_eq]; exact le_max_left _ _
        linarith [(abs_le.mp h1).2, (abs_le.mp hle1).1]
    let H : ℝ → ℝ → ℝ → Set (ℝ × ℝ) := fun w₁ w₂ R => {y | Sh i * R < w₁ * (y.1 - τ i) + w₂ * (y.2 - c')}
    have oH (w₁ w₂ R) : IsOpen (H w₁ w₂ R) := isOpen_lt continuous_const (by fun_prop)
    have cH (w₁ w₂ R) : Convex ℝ (H w₁ w₂ R) := convex_half_plane _ _ _ _ _
    have sub {w₁ w₂ R : ℝ} (hR : 0 < R) (hw : R ^ 2 = w₁ ^ 2 + w₂ ^ 2) : ball p η ∩ {y | a < y.1} ∩ H w₁ w₂ R ⊆ openSheet a τ c Sh := by
      rintro y ⟨⟨hy, hya⟩, hyH⟩
      refine ⟨hya, fun j => ?_⟩
      by_cases hj : i = j
      · subst hj
        rw [hdist y hy]
        exact half_plane_outside hR hSi.le hw hyH
      · exact hother j hj y hy
    refine ⟨x, ball p η ∩ {y | a < y.1} ∩ H (p.1 - τ i) (p.2 - c') R, ball p η ∩ {y | a < y.1} ∩ H (p'.1 - τ i) (p'.2 - c') R',
      ⟨(isOpen_ball.inter op).inter (oH _ _ _), ((convex_ball _ _).inter cp).inter (cH _ _ _), fun y hy => hy.1.1, sub hR hRsq,
        ⟨⟨mem_ball_self h0, hp.1⟩, ?_⟩, ⟨hxb, hxa⟩, ?_⟩,
      ⟨(isOpen_ball.inter op).inter (oH _ _ _), ((convex_ball _ _).inter cp).inter (cH _ _ _), fun y hy => hy.1.1, sub hR' hRsq',
        ⟨⟨pb, hp'.1⟩, ?_⟩, ⟨hxb, hxa⟩, ?_⟩, hpx.trans he2, ?_⟩
    · change Sh i * R < (p.1 - τ i) * (p.1 - τ i) + (p.2 - c') * (p.2 - c')
      exact half_plane_self hR hRsq (hp.2 i)
    · change Sh i * R < (p.1 - τ i) * (x.1 - τ i) + (p.2 - c') * (x.2 - c')
      simpa only [x, add_sub_cancel_left] using x1
    · change Sh i * R' < (p'.1 - τ i) * (p'.1 - τ i) + (p'.2 - c') * (p'.2 - c')
      exact half_plane_self hR' hRsq' (hp'.2 i)
    · change Sh i * R' < (p'.1 - τ i) * (x.1 - τ i) + (p'.2 - c') * (x.2 - c')
      simpa only [x, add_sub_cancel_left] using x2
    · have := dist_triangle p' p x
      rw [dist_comm p' p] at this
      linarith only [this, hpx, he2, d0]
  · push Not at hi
    have sub : ball p η ∩ {y | a < y.1} ⊆ openSheet a τ c Sh := fun y hy => ⟨hy.2, fun j => by linarith [far j y hy.1, hi j]⟩
    have o := isOpen_ball.inter op (s := ball p η)
    have cv := (convex_ball p η).inter cp
    refine ⟨p', ball p η ∩ {y | a < y.1}, ball p η ∩ {y | a < y.1}, ⟨o, cv, inter_subset_left, sub, ⟨mem_ball_self h0, hp.1⟩, pb, hp'.1⟩,
      ⟨o, cv, inter_subset_left, sub, ⟨pb, hp'.1⟩, pb, hp'.1⟩, by linarith, by rw [dist_self]; linarith⟩


end Steklov.Realization.Analytic
