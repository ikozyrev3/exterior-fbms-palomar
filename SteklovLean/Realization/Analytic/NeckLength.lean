module

public import SteklovLean.Realization.Analytic.NeckChange
public import SteklovLean.Realization.Analytic.NeckStretch

@[expose] public section

/-! **prop:operator, lem:continuity: the neck spaces for different lengths are isomorphic**, uniformly in the lengths. `neckStretch` and its inverse are changes of variable in the sense of
`NeckChange`, with absolute bounds, if `S₀ ≥ 4` and `|S - S₀|` is at most a small multiple of `S₀ - 2`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic.Neck
open Holder Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_0767dcb5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- An increasing change of variable has an inverse of the same kind. -/
theorem NeckChange.exists_inverse {S₀ S : ℝ} {h h1 h2 : ℝ → ℝ} (H : NeckChange S₀ S 2 h h1 h2) (low : ∀ x, 1 / 2 ≤ h1 x) (left : h (-S₀) = -S) (right : h S₀ = S) :
    ∃ k k1 k2 : ℝ → ℝ, NeckChange S S₀ 512 k k1 k2 ∧ (∀ x, k (h x) = x) ∧ (∀ x, h (k x) = x) ∧ ∀ x, k1 x = (h1 (k x))⁻¹ := by
  have mono : Monotone fun x => h x - x / 2 := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun x => h1 x - 1 / 2) (fun x => (H.deriv1 x).sub ((hasDerivAt_id x).div_const 2)) fun x => ?_
    change 0 ≤ h1 x - 1 / 2
    linarith [low x]
  have grow {x y : ℝ} (hxy : x ≤ y) : (y - x) / 2 ≤ h y - h x := by have := mono hxy; change h x - x / 2 ≤ h y - y / 2 at this; linarith
  have lower (x y : ℝ) : |x - y| ≤ 2 * |h x - h y| := by
    rcases le_total x y with hxy | hxy
    · have := grow hxy
      rw [abs_sub_comm x y, abs_sub_comm (h x), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have := grow hxy
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have inj : Function.Injective h := fun x y e => by
    have := lower x y
    rw [e, sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have surj : Function.Surjective h := by
    refine H.continuous0.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun x hx => ?_) (tendsto_atTop_add_const_right atTop (h 0) (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
      have := grow hx
      change x / 2 + h 0 ≤ h x
      linarith
    · refine tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun x hx => ?_) (tendsto_atBot_add_const_right atBot (h 0) (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2)))
      have := grow hx
      change h x ≤ x / 2 + h 0
      linarith
  let k := Function.invFun h
  have kh (x : ℝ) : k (h x) = x := Function.leftInverse_invFun inj x
  have hk (x : ℝ) : h (k x) = x := Function.rightInverse_invFun surj x
  have klip (x y : ℝ) : |k x - k y| ≤ 2 * |x - y| := by have := lower (k x) (k y); rwa [hk, hk] at this
  have kc : Continuous k := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => klip x y).continuous
  let k1 : ℝ → ℝ := fun x => (h1 (k x))⁻¹
  have pos (x : ℝ) : 0 < h1 x := by linarith [low x]
  have b1 (x : ℝ) : 0 < k1 x ∧ k1 x ≤ 2 := ⟨inv_pos.mpr (pos _), by
    have := inv_anti₀ (by norm_num) (low (k x))
    change (h1 (k x))⁻¹ ≤ 2
    linarith [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]⟩
  have d1 (x : ℝ) : HasDerivAt k (k1 x) x := HasDerivAt.of_local_left_inverse kc.continuousAt (H.deriv1 (k x)) (pos _).ne' (Eventually.of_forall hk)
  let k2 : ℝ → ℝ := fun x => -(h2 (k x) * k1 x ^ 3)
  have d2 (x : ℝ) : HasDerivAt k1 (k2 x) x := by
    refine (((H.deriv2 (k x)).comp x (d1 x)).inv (pos _).ne').congr_deriv ?_
    change -(h2 (k x) * (h1 (k x))⁻¹) / h1 (k x) ^ 2 = -(h2 (k x) * (h1 (k x))⁻¹ ^ 3)
    have := (pos (k x)).ne'
    field_simp
  have b2 (x : ℝ) : |k2 x| ≤ 16 := by
    change |-(h2 (k x) * k1 x ^ 3)| ≤ 16
    rw [abs_neg, abs_mul, abs_of_pos (pow_pos (b1 x).1 3)]
    calc _ ≤ 2 * (2 : ℝ) ^ 3 := mul_le_mul (H.bound2 _) (pow_le_pow_left₀ (b1 x).1.le (b1 x).2 3) (pow_pos (b1 x).1 3).le (by norm_num)
      _ = 16 := by norm_num
  have l1 (x y : ℝ) : |k1 x - k1 y| ≤ 2 * (2 * |h1 (k x) - h1 (k y)|) := by
    have e : k1 x - k1 y = k1 x * (k1 y * (h1 (k y) - h1 (k x))) := by
      change (h1 (k x))⁻¹ - (h1 (k y))⁻¹ = (h1 (k x))⁻¹ * ((h1 (k y))⁻¹ * (h1 (k y) - h1 (k x)))
      have := (pos (k x)).ne'
      have := (pos (k y)).ne'
      field_simp
    rw [e, abs_mul, abs_mul, abs_of_pos (b1 x).1, abs_of_pos (b1 y).1, abs_sub_comm (h1 (k y))]
    exact mul_le_mul (b1 x).2 (mul_le_mul_of_nonneg_right (b1 y).2 (abs_nonneg _)) (mul_nonneg (b1 y).1.le (abs_nonneg _)) (by norm_num)
  refine ⟨k, k1, k2, ⟨fun x hx => ?_, d1, d2, by norm_num, fun x => ?_, fun x => (b2 x).trans (by norm_num), fun x y => ?_⟩, kh, hk, fun _ => rfl⟩
  · have mon {x y : ℝ} (hxy : x ≤ y) : k x ≤ k y := by
      by_contra hc
      have := grow (not_le.mp hc).le
      rw [hk, hk] at this
      linarith [not_le.mp hc]
    have e1 := kh (-S₀)
    have e2 := kh S₀
    rw [left] at e1
    rw [right] at e2
    exact ⟨e1 ▸ mon hx.1, e2 ▸ mon hx.2⟩
  · rw [abs_of_pos (b1 x).1]; linarith [(b1 x).2]
  · have t0 := abs_nonneg (x - y)
    have t1 : |h2 (k x) - h2 (k y)| ≤ 4 * |x - y| := (H.lip2 _ _).trans (by linarith [klip x y])
    have t2 : |k1 x - k1 y| ≤ 16 * |x - y| := (l1 x y).trans (by linarith [H.lip1 (k x) (k y), klip x y])
    have p := b1 x
    have q := b1 y
    have t3 : |k1 x ^ 3 - k1 y ^ 3| ≤ 192 * |x - y| := by
      rw [show k1 x ^ 3 - k1 y ^ 3 = (k1 x - k1 y) * (k1 x ^ 2 + k1 x * k1 y + k1 y ^ 2) by ring, abs_mul]
      have s0 : 0 ≤ k1 x ^ 2 + k1 x * k1 y + k1 y ^ 2 := by have := p.1; have := q.1; positivity
      rw [abs_of_nonneg s0]
      have s1 : k1 x ^ 2 + k1 x * k1 y + k1 y ^ 2 ≤ 12 := by nlinarith [p.1, p.2, q.1, q.2, mul_nonneg p.1.le q.1.le]
      calc _ ≤ 16 * |x - y| * 12 := mul_le_mul t2 s1 s0 (by positivity)
        _ = _ := by ring
    have t4 : 0 ≤ k1 x ^ 3 ∧ k1 x ^ 3 ≤ 8 := ⟨pow_nonneg p.1.le 3, (pow_le_pow_left₀ p.1.le p.2 3).trans_eq (by norm_num)⟩
    have e : k2 x - k2 y = -((h2 (k x) - h2 (k y)) * k1 x ^ 3 + h2 (k y) * (k1 x ^ 3 - k1 y ^ 3)) := by
      change -(h2 (k x) * k1 x ^ 3) - -(h2 (k y) * k1 y ^ 3) = _
      ring
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg t4.1]
    have a1 : |h2 (k x) - h2 (k y)| * k1 x ^ 3 ≤ 4 * |x - y| * 8 := mul_le_mul t1 t4.2 t4.1 (by positivity)
    have a2 : |h2 (k y)| * |k1 x ^ 3 - k1 y ^ 3| ≤ 2 * (192 * |x - y|) := mul_le_mul (H.bound2 _) t3 (abs_nonneg _) (by norm_num)
    linarith

/-- The first three derivatives of the smooth step are bounded. -/
theorem smoothTransition_three_bounds : ∃ K : ℝ, 0 < K ∧ (∀ x, |deriv Real.smoothTransition x| ≤ K) ∧ (∀ x, |deriv (deriv Real.smoothTransition) x| ≤ K) ∧
    ∀ x y, |deriv (deriv Real.smoothTransition) x - deriv (deriv Real.smoothTransition) y| ≤ K * |x - y| := by
  obtain ⟨K, hK, b1, b2⟩ := smoothTransition_deriv_bounds
  have c3 : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff
  have c2 : ContDiff ℝ 2 (deriv Real.smoothTransition) := ((contDiff_succ_iff_deriv (n := 2)).mp c3).2.2
  have c1 : ContDiff ℝ 1 (deriv (deriv Real.smoothTransition)) := ((contDiff_succ_iff_deriv (n := 1)).mp c2).2.2
  have c0 : Continuous (deriv (deriv (deriv Real.smoothTransition))) := c1.continuous_deriv (by norm_num)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (c0.continuousOn (s := Icc (0 : ℝ) 1))
  have b3 (x : ℝ) : ‖deriv (deriv (deriv Real.smoothTransition)) x‖ ≤ max 0 L := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hL x hx).trans (le_max_right _ _)
    · have hc : ∃ c, Real.smoothTransition =ᶠ[𝓝 x] fun _ => c := by
        rcases lt_or_ge x 0 with h | h
        · exact ⟨0, (gt_mem_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)⟩
        · have h' : 1 < x := by
            by_contra hc
            exact hx ⟨h, not_lt.mp hc⟩
          exact ⟨1, (lt_mem_nhds h').mono fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)⟩
      obtain ⟨c, hc⟩ := hc
      rw [hc.deriv.deriv.deriv_eq]
      simp
  have l0 : 0 ≤ max 0 L := le_max_left _ _
  refine ⟨K + max 0 L + 1, by linarith, fun x => (b1 x).trans (by linarith), fun x => (b2 x).trans (by linarith), fun x y => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv (deriv Real.smoothTransition)) (fun x _ => c1.differentiable one_ne_zero x) (fun x _ => b3 x) (mem_univ y) (mem_univ x)
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **`neckStretch` is a change of variable with absolute bounds.** -/
theorem exists_neckStretch_change : ∃ κ : ℝ, 0 < κ ∧ ∀ {S₀ S : ℝ}, 4 ≤ S₀ → 0 < S → |S - S₀| ≤ κ →
    ∃ h1 h2 : ℝ → ℝ, NeckChange S₀ S 2 (neckStretch S₀ S) h1 h2 ∧ ∀ x, 1 / 2 ≤ h1 x := by
  obtain ⟨K, hK, b1, b2, b3⟩ := smoothTransition_three_bounds
  refine ⟨1 / (4 * K), by positivity, fun {S₀ S} h0 hS hd => ?_⟩
  let w := S₀ - 2
  have hw : 2 ≤ w := by change 2 ≤ S₀ - 2; linarith
  have w0 : 0 < w := by linarith
  let f := Real.smoothTransition
  let p : ℝ → ℝ := fun x => (x - 1) / w
  let m : ℝ → ℝ := fun x => (-x - 1) / w
  have dp (x : ℝ) : HasDerivAt p (1 / w) x := ((hasDerivAt_id x).sub_const 1).div_const w
  have dm (x : ℝ) : HasDerivAt m (-1 / w) x := ((hasDerivAt_id x).neg.sub_const 1).div_const w
  have c2 : ContDiff ℝ 2 f := Real.smoothTransition.contDiff
  have c1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp c2).2.2
  have df (x : ℝ) : HasDerivAt f (deriv f x) x := (c2.differentiable two_ne_zero x).hasDerivAt
  have ddf (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) x) x := (c1.differentiable one_ne_zero x).hasDerivAt
  let t := S - S₀
  have ht : |t| * K ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hd hK.le).trans_eq (by field_simp)
  have i0 : 0 < 1 / w := by positivity
  have i1 : 1 / w ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hw
  have small {a : ℝ} (ha : |a| ≤ K) : |t * (a * (1 / w))| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_pos i0, ← mul_assoc]
    have h3 : |t| * |a| ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ha (abs_nonneg t)).trans ht
    exact (mul_le_mul h3 i1 i0.le (by norm_num)).trans_eq (by norm_num)
  let h1 : ℝ → ℝ := fun x => 1 + (t * (deriv f (p x) * (1 / w)) + t * (deriv f (m x) * (1 / w)))
  let h2 : ℝ → ℝ := fun x => t * (deriv (deriv f) (p x) * (1 / w) * (1 / w)) - t * (deriv (deriv f) (m x) * (1 / w) * (1 / w))
  have d1 (x : ℝ) : HasDerivAt (neckStretch S₀ S) (h1 x) x := by
    refine ((hasDerivAt_id x).add ((((df (p x)).comp x (dp x)).sub ((df (m x)).comp x (dm x))).const_mul t)).congr_deriv ?_
    change 1 + t * (deriv f (p x) * (1 / w) - deriv f (m x) * (-1 / w)) = 1 + (t * (deriv f (p x) * (1 / w)) + t * (deriv f (m x) * (1 / w)))
    ring
  have d2 (x : ℝ) : HasDerivAt h1 (h2 x) x := by
    refine (((((ddf (p x)).comp x (dp x)).mul_const (1 / w)).const_mul t).add ((((ddf (m x)).comp x (dm x)).mul_const (1 / w)).const_mul t) |>.const_add 1).congr_deriv ?_
    change t * (deriv (deriv f) (p x) * (1 / w) * (1 / w)) + t * (deriv (deriv f) (m x) * (-1 / w) * (1 / w)) = t * (deriv (deriv f) (p x) * (1 / w) * (1 / w)) - t * (deriv (deriv f) (m x) * (1 / w) * (1 / w))
    ring
  have e1 (x : ℝ) : |h1 x - 1| ≤ 1 / 4 := by
    change |1 + (t * (deriv f (p x) * (1 / w)) + t * (deriv f (m x) * (1 / w))) - 1| ≤ 1 / 4
    rw [add_sub_cancel_left]
    exact (abs_add_le _ _).trans (by linarith [small (b1 (p x)), small (b1 (m x))])
  have low (x : ℝ) : 1 / 2 ≤ h1 x := by linarith [(abs_le.mp (e1 x)).1]
  have red (a : ℝ) : |t * (a * (1 / w) * (1 / w))| ≤ |t * (a * (1 / w))| := by
    rw [← mul_assoc, abs_mul _ (1 / w), abs_of_pos i0]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have mono : Monotone (neckStretch S₀ S) := monotone_of_hasDerivAt_nonneg d1 fun x => by
    change 0 ≤ h1 x
    linarith [low x]
  refine ⟨h1, h2, ⟨fun x hx => ?_, d1, d2, by norm_num, fun x => ?_, fun x => ?_, fun x y => ?_⟩, low⟩
  · rw [← neckStretch_left (by linarith : (2 : ℝ) < S₀) S]
    refine ⟨mono hx.1, ?_⟩
    conv_rhs => rw [← neckStretch_right (by linarith : (2 : ℝ) < S₀) S]
    exact mono hx.2
  · have := abs_le.mp (e1 x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact (abs_sub _ _).trans (by linarith [red (deriv (deriv f) (p x)), red (deriv (deriv f) (m x)), small (b2 (p x)), small (b2 (m x))])
  · have ed {u v D : ℝ} (hD : 0 ≤ D) (h : |u - v| ≤ D) : |t * ((deriv (deriv f) u - deriv (deriv f) v) * (1 / w) * (1 / w))| ≤ D := by
      have h4 := b3 u v
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos i0]
      have h5 : |t| * |deriv (deriv f) u - deriv (deriv f) v| ≤ 1 / 4 * D := by
        calc _ ≤ |t| * (K * D) := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h hK.le)) (abs_nonneg t)
          _ = |t| * K * D := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ht hD
      have h6 : 1 / w * (1 / w) ≤ 1 := by nlinarith
      calc |t| * (|deriv (deriv f) u - deriv (deriv f) v| * (1 / w) * (1 / w)) = |t| * |deriv (deriv f) u - deriv (deriv f) v| * (1 / w * (1 / w)) := by ring
        _ ≤ 1 / 4 * D * 1 := mul_le_mul h5 h6 (by positivity) (by positivity)
        _ ≤ D := by linarith
    have near (z : ℝ) : |z * (1 / w)| ≤ |z| := by
      rw [abs_mul, abs_of_pos i0]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    have n1 : |p x - p y| ≤ |x - y| := by
      rw [show p x - p y = (x - y) * (1 / w) by change (x - 1) / w - (y - 1) / w = _; ring]
      exact near _
    have n2 : |m x - m y| ≤ |x - y| := by
      rw [show m x - m y = (y - x) * (1 / w) by change (-x - 1) / w - (-y - 1) / w = _; ring, abs_sub_comm x y]
      exact near _
    have e : h2 x - h2 y = t * ((deriv (deriv f) (p x) - deriv (deriv f) (p y)) * (1 / w) * (1 / w)) - t * ((deriv (deriv f) (m x) - deriv (deriv f) (m y)) * (1 / w) * (1 / w)) := by
      change (t * (deriv (deriv f) (p x) * (1 / w) * (1 / w)) - t * (deriv (deriv f) (m x) * (1 / w) * (1 / w))) - (t * (deriv (deriv f) (p y) * (1 / w) * (1 / w)) - t * (deriv (deriv f) (m y) * (1 / w) * (1 / w))) = _
      ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [ed (abs_nonneg _) n1, ed (abs_nonneg _) n2])


end Steklov.Realization.Analytic.Neck
