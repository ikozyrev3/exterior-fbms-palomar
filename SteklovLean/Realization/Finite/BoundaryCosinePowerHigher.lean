module

public import SteklovLean.Realization.Finite.BoundaryCubicClosedSmooth

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The signed sine companion of the literal damped cosine power series. -/
def boundaryDampedSinePowerSeries (p : ℕ) (h φ : ℝ) : ℝ :=
  ∑' k : ℕ, -Real.exp (-(((k+1:ℕ):ℝ))*h) * Real.sin (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^p)

/-- Uniform frequency majorant for the actual signed sine companion. -/
theorem boundaryDampedSinePowerSeries_mode_bound (p : ℕ) {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) (k : ℕ) :
    ‖-Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.sin (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^p)‖ ≤
      1/(((k+1:ℕ):ℝ)^p) := by
  let n : ℝ := ((k+1:ℕ):ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
  change |-Real.exp (-n*h)*Real.sin (n*φ)/n^p| ≤ 1/n^p
  rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos (pow_pos hn _)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
  have hs := Real.abs_sin_le_one (n*φ)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.sin (n*φ)))]

/-- Absolute summability through the full closed native side. -/
theorem boundaryDampedSinePowerSeries_summable {p : ℕ} (hp : 2 ≤ p) {h : ℝ}
    (hh : 0 ≤ h) (φ : ℝ) :
    Summable (fun k : ℕ => -Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.sin (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^p)) := by
  have hs : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^p)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  exact hs.of_norm_bounded (boundaryDampedSinePowerSeries_mode_bound p hh φ)

/-- The entire sine companion family is jointly continuous up to the edge. -/
theorem boundaryDampedSinePowerSeries_continuousOn_closed {p : ℕ} (hp : 2 ≤ p) :
    ContinuousOn (fun q : ℝ × ℝ => boundaryDampedSinePowerSeries p q.1 q.2) {q | 0 ≤ q.1} := by
  have hs : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^p)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  unfold boundaryDampedSinePowerSeries
  refine continuousOn_tsum (u := fun k : ℕ => 1/(((k+1:ℕ):ℝ)^p)) ?_ hs ?_
  · intro k
    have hc : Continuous (fun q : ℝ × ℝ => -Real.exp (-(((k+1:ℕ):ℝ))*q.1) *
      Real.sin (((k+1:ℕ):ℝ)*q.2) / (((k+1:ℕ):ℝ)^p)) := by fun_prop
    exact hc.continuousOn
  · intro k q hq
    exact boundaryDampedSinePowerSeries_mode_bound p hq q.2 k

/-- Uniform frequency majorant for each cosine mode. -/
theorem boundaryDampedCosinePowerSeries_mode_bound (p : ℕ) {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) (k : ℕ) :
    ‖Real.exp (-(((k+1:ℕ):ℝ))*h)*Real.cos (((k+1:ℕ):ℝ)*φ)/(((k+1:ℕ):ℝ)^p)‖ ≤
      1/(((k+1:ℕ):ℝ)^p) := by
  let n : ℝ := ((k+1:ℕ):ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
  change |Real.exp (-n*h)*Real.cos (n*φ)/n^p| ≤ 1/n^p
  rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (pow_pos hn _)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
  have hs := Real.abs_cos_le_one (n*φ)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos (n*φ)))]

/-- Exact joint derivative recurrence for every higher cosine power mode. -/
theorem boundaryDampedCosinePowerSeries_joint_hasFDerivAt {p : ℕ} (hp : 2 ≤ p) {q : ℝ × ℝ} (hq : 0 < q.1) :
    HasFDerivAt (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (p+1) x.1 x.2)
      (-boundaryDampedCosinePowerSeries p q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        boundaryDampedSinePowerSeries p q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ × ℝ → ℝ := fun k x => Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)^(p+1)
  let R : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)^p
  let A : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.sin ((n k)*x.2)/(n k)^p
  let G : ℕ → ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun k x =>
    R k x • ContinuousLinearMap.fst ℝ ℝ ℝ + A k x • ContinuousLinearMap.snd ℝ ℝ ℝ
  let u : ℕ → ℝ := fun k => 2/(n k)^p
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^p) := Real.summable_one_div_nat_pow.mpr (by omega)
    simpa only [u,n,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 2
  have hd (k : ℕ) (x : ℝ × ℝ) : HasFDerivAt (f k) (G k x) x := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have he := ((hasDerivAt_id x.1).const_mul (-(n k))).exp
    have ha := ((hasDerivAt_id x.2).const_mul (n k)).cos
    have hh := ((he.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).mul
      (ha.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))).mul
        (hasFDerivAt_const ((n k)^(p+1))⁻¹ x)
    convert hh using 1
    · funext z
      simp only [f,Function.comp_apply,Pi.mul_apply,div_eq_mul_inv,id_eq]
    · apply ContinuousLinearMap.ext
      intro v
      simp only [G,R,A,Function.comp_apply,Pi.mul_apply,id_eq,add_apply,smul_apply,one_mul,zero_apply,add_zero]
      have hcancel : n k * (n k)⁻¹ ^ (p+1) = (n k)⁻¹ ^ p := by
        calc
          _ = (n k * (n k)⁻¹) * (n k)⁻¹ ^ p := by rw [pow_succ]; ring
          _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]
      simp only [div_eq_mul_inv, ← inv_pow, smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [← hcancel]
      ring
  have hb (k : ℕ) (x : ℝ × ℝ) (hx : x ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) : ‖G k x‖ ≤ u k := by
    have hr : ‖R k x‖ ≤ 1/(n k)^p := by
      have hh := boundaryDampedCosinePowerSeries_summable (p := p) hp hx.1.le x.2
      have ht : ‖Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)^p‖ ≤ 1/(n k)^p := by
        have hn : 0 < n k := by dsimp [n]; positivity
        have he : Real.exp (-(n k)*x.1) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hx.1.le)
        rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (pow_pos hn _)]
        apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
        have hc := Real.abs_cos_le_one ((n k)*x.2)
        nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos ((n k)*x.2)))]
      simpa only [R,neg_mul,neg_div,norm_neg] using ht
    have ha : ‖A k x‖ ≤ 1/(n k)^p := boundaryDampedSinePowerSeries_mode_bound p hx.1.le x.2 k
    calc
      _ ≤ ‖R k x • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
          ‖A k x • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ ‖R k x‖ + ‖A k x‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ _ := by
        dsimp [u]
        simpa only [Real.norm_eq_abs, ← add_div, one_add_one_eq_two] using add_le_add hr ha
  have hmem : q ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := ⟨hq,mem_univ _⟩
  have hsum : Summable (fun k => f k q) :=
    boundaryDampedCosinePowerSeries_summable (p := p+1) (by omega) hq.le q.2
  have hs := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioi.prod isOpen_univ)
    ((convex_Ioi (0:ℝ)).isPreconnected.prod isPreconnected_univ)
    (fun k x _ => hd k x) hb hmem hsum hmem
  have hr : Summable (fun k => R k q) := by
    have hh := (boundaryDampedCosinePowerSeries_summable (p := p) hp hq.le q.2).neg
    simpa only [R,n,neg_div,neg_mul] using hh
  have ha : Summable (fun k => A k q) := boundaryDampedSinePowerSeries_summable hp hq.le q.2
  dsimp only [G] at hs
  rw [(hr.smul_const _).tsum_add (ha.smul_const _),hr.tsum_smul_const,ha.tsum_smul_const] at hs
  have hR : (∑' k, R k q) = -boundaryDampedCosinePowerSeries p q.1 q.2 := by
    have he : (fun k => R k q) = (fun k => -(Real.exp (-(n k)*q.1)*Real.cos ((n k)*q.2)/(n k)^p)) := by
      funext k
      dsimp [R]
      ring
    rw [he,tsum_neg]
    rfl
  rw [hR] at hs
  exact hs


/-- Exact joint derivative recurrence for every higher signed sine mode. -/
theorem boundaryDampedSinePowerSeries_joint_hasFDerivAt {p : ℕ} (hp : 2 ≤ p)
    {q : ℝ × ℝ} (hq : 0 < q.1) :
    HasFDerivAt (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (p+1) x.1 x.2)
      (-boundaryDampedSinePowerSeries p q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        boundaryDampedCosinePowerSeries p q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.sin ((n k)*x.2)/(n k)^(p+1)
  let R : ℕ → ℝ × ℝ → ℝ := fun k x => Real.exp (-(n k)*x.1)*Real.sin ((n k)*x.2)/(n k)^p
  let A : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)^p
  let G : ℕ → ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun k x =>
    R k x • ContinuousLinearMap.fst ℝ ℝ ℝ + A k x • ContinuousLinearMap.snd ℝ ℝ ℝ
  let u : ℕ → ℝ := fun k => 2/(n k)^p
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^p) := Real.summable_one_div_nat_pow.mpr (by omega)
    simpa only [u,n,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 2
  have hd (k : ℕ) (x : ℝ × ℝ) : HasFDerivAt (f k) (G k x) x := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have he := ((hasDerivAt_id x.1).const_mul (-(n k))).exp
    have ha := ((hasDerivAt_id x.2).const_mul (n k)).sin
    have hh := (((he.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).neg).mul
      (ha.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))).mul
        (hasFDerivAt_const ((n k)^(p+1))⁻¹ x)
    convert hh using 1
    · funext z
      simp only [f,Function.comp_apply,Pi.mul_apply,Pi.neg_apply,div_eq_mul_inv,id_eq]
    · apply ContinuousLinearMap.ext
      intro v
      simp only [G,R,A,Function.comp_apply,Pi.mul_apply,Pi.neg_apply,id_eq,add_apply,smul_apply]
      simp only [div_eq_mul_inv,smul_eq_mul,mul_one,mul_zero,add_zero,neg_apply,zero_apply,neg_mul]
      rw [pow_succ]
      field_simp [hn]
      simp only [smul_apply,smul_eq_mul,zero_apply]
      ring
  have hb (k : ℕ) (x : ℝ × ℝ) (hx : x ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) : ‖G k x‖ ≤ u k := by
    have hr : ‖R k x‖ ≤ 1/(n k)^p := by
      have hh := boundaryDampedSinePowerSeries_mode_bound p hx.1.le x.2 k
      simpa only [R,n,neg_mul,neg_div,norm_neg] using hh
    have ha : ‖A k x‖ ≤ 1/(n k)^p := by
      have hh := boundaryDampedCosinePowerSeries_mode_bound p hx.1.le x.2 k
      simpa only [A,n,neg_mul,neg_div,norm_neg] using hh
    calc
      _ ≤ ‖R k x • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
          ‖A k x • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ ‖R k x‖ + ‖A k x‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ _ := by dsimp [u]; simpa only [Real.norm_eq_abs, ← add_div, one_add_one_eq_two] using add_le_add hr ha
  have hmem : q ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := ⟨hq,mem_univ _⟩
  have hsum : Summable (fun k => f k q) :=
    boundaryDampedSinePowerSeries_summable (p := p+1) (by omega) hq.le q.2
  have hs := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioi.prod isOpen_univ)
    ((convex_Ioi (0:ℝ)).isPreconnected.prod isPreconnected_univ)
    (fun k x _ => hd k x) hb hmem hsum hmem
  have hr : Summable (fun k => R k q) := by
    have hh := (boundaryDampedSinePowerSeries_summable hp hq.le q.2).neg
    simpa only [R,n,neg_div,neg_mul,neg_neg] using hh
  have ha : Summable (fun k => A k q) := by
    have hh := (boundaryDampedCosinePowerSeries_summable hp hq.le q.2).neg
    simpa only [A,n,neg_div,neg_mul] using hh
  dsimp only [G] at hs
  rw [(hr.smul_const _).tsum_add (ha.smul_const _),hr.tsum_smul_const,ha.tsum_smul_const] at hs
  have hR : (∑' k, R k q) = -boundaryDampedSinePowerSeries p q.1 q.2 := by
    have he : (fun k => R k q) = (fun k => -(-Real.exp (-(n k)*q.1)*Real.sin ((n k)*q.2)/(n k)^p)) := by
      funext k
      dsimp [R]
      ring
    rw [he,tsum_neg]
    rfl
  have hA : (∑' k, A k q) = -boundaryDampedCosinePowerSeries p q.1 q.2 := by
    have he : (fun k => A k q) = (fun k => -(Real.exp (-(n k)*q.1)*Real.cos ((n k)*q.2)/(n k)^p)) := by
      funext k
      dsimp [A]
      ring
    rw [he,tsum_neg]
    rfl
  rw [hR,hA] at hs
  have he : (fun y => ∑' k, f k y) = fun y => boundaryDampedSinePowerSeries (p+1) y.1 y.2 := by
    funext y
    rfl
  rw [he] at hs
  have hmap : -boundaryDampedSinePowerSeries p q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
      boundaryDampedCosinePowerSeries p q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ =
      -boundaryDampedSinePowerSeries p q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-boundaryDampedCosinePowerSeries p q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by module
  rw [hmap]
  exact hs

/-- Every higher cosine mode and its sine companion are genuinely smooth
 within the closed side wherever the complex logarithmic phase is regular. -/
theorem boundaryDampedPowerSeries_closed_contDiffOn {p : ℕ} (hp : 2 ≤ p) :
    let S : Set (ℝ × ℝ) := {q | 0 ≤ q.1} ∩ dampedComplexPhase ⁻¹' Complex.slitPlane
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries p q.1 q.2) S ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedSinePowerSeries p q.1 q.2) S := by
  dsimp only
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let S := H ∩ V
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hall (m : ℕ) :
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) q.1 q.2) S ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) q.1 q.2) S := by
    induction m with
    | zero =>
      constructor
      · simpa only [zero_add,boundaryDampedCosinePowerSeries_two] using boundaryDampedCubic_principal_closed_contDiffOn.1
      · simpa only [zero_add,boundaryDampedSinePowerSeries,boundaryDampedCubicAngular] using
          boundaryDampedCubic_principal_closed_contDiffOn.2.1
    | succ m ih =>
      let pc := m+2
      have hpc : 2 ≤ pc := by dsimp [pc]; omega
      let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries pc q.1 q.2
      let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries pc q.1 q.2
      let GC : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
        -C q • ContinuousLinearMap.fst ℝ ℝ ℝ + A q • ContinuousLinearMap.snd ℝ ℝ ℝ
      let GA : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
        -A q • ContinuousLinearMap.fst ℝ ℝ ℝ - C q • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hc : ContDiffOn ℝ ∞ C S := ih.1
      have ha : ContDiffOn ℝ ∞ A S := ih.2
      have hGC : ContDiffOn ℝ ∞ GC S := (hc.neg.smul contDiffOn_const).add (ha.smul contDiffOn_const)
      have hGA : ContDiffOn ℝ ∞ GA S := (ha.neg.smul contDiffOn_const).sub (hc.smul contDiffOn_const)
      have hcos : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (pc+1) q.1 q.2) S := by
        have hcont : ContinuousOn (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (pc+1) q.1 q.2) H := by
          intro q hq
          exact boundaryDampedCosinePowerSeries_continuousWithinAt (by omega) hq
        apply nativeHalfPlane_contDiffOn_of_open_gradient hV hcont hGC
        intro q hq
        exact boundaryDampedCosinePowerSeries_joint_hasFDerivAt hpc hq
      have hsin : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedSinePowerSeries (pc+1) q.1 q.2) S := by
        apply nativeHalfPlane_contDiffOn_of_open_gradient hV (boundaryDampedSinePowerSeries_continuousOn_closed (p := pc+1) (by omega)) hGA
        intro q hq
        exact boundaryDampedSinePowerSeries_joint_hasFDerivAt hpc hq
      simpa only [pc,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using And.intro hcos hsin
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hp
  subst p
  simpa only [Nat.add_comm] using hall m


/-- A continuous closed-side function gains one within derivative from
 its true open gradient whenever that gradient has n closed-side derivatives. -/
theorem nativeHalfPlane_contDiffOn_succ_of_open_gradient (n : ℕ)
    {F : ℝ × ℝ → ℝ} {G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)}
    (hF : ContinuousOn F {q | 0 ≤ q.1}) (hG : ContDiffOn ℝ n G {q | 0 ≤ q.1})
    (hder : ∀ q : ℝ × ℝ, 0 < q.1 → HasFDerivAt F (G q) q) :
    ContDiffOn ℝ (n+1) F {q | 0 ≤ q.1} := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hUH : U ⊆ H := fun q h => (show 0 < q.1 from h).le
  have hcl : closure U = H := nativeOpenHalfPlane_closure
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hUconv : Convex ℝ U := by
    have he : U = (Ioi (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 < q.1) ↔ (0 < q.1 ∧ True)
      simp
    rw [he]
    exact (convex_Ioi _).prod convex_univ
  have huniq : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hwithin (p : ℝ × ℝ) (hp : p ∈ H) : HasFDerivWithinAt F (G p) H p := by
    have hdiff : DifferentiableOn ℝ F U := by
      intro q hq
      exact (hder q hq).differentiableAt.differentiableWithinAt
    have he : fderiv ℝ F =ᶠ[𝓝[U] p] G := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hder q hq).fderiv
    have hlim : Tendsto (fun q => fderiv ℝ F q) (𝓝[U] p) (𝓝 (G p)) :=
      ((hG.continuousOn p hp).tendsto.mono_left (nhdsWithin_mono p hUH)).congr' he.symm
    have hfcont : ∀ q ∈ closure U, ContinuousWithinAt F U q := by
      intro q hq
      rw [hcl] at hq
      exact (hF q hq).mono hUH
    have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hUconv hUopen hfcont hlim
    simpa [hcl] using hh
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huniq]
  exact ⟨by simp,G,hG,hwithin⟩

/-- The inverse-power family has its natural finite regularity even at
 the pole: the (m+2)-power cosine and sine sums are both C^m within the
 whole closed native half-plane. -/
theorem boundaryDampedPowerSeries_closed_finite_regularity (m : ℕ) :
    let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
    ContDiffOn ℝ m (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) q.1 q.2) H ∧
    ContDiffOn ℝ m (fun q : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) q.1 q.2) H := by
  dsimp only
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  induction m with
  | zero =>
    constructor
    · apply contDiffOn_zero.mpr
      intro q hq
      exact boundaryDampedCosinePowerSeries_continuousWithinAt (by norm_num) hq
    · exact contDiffOn_zero.mpr (boundaryDampedSinePowerSeries_continuousOn_closed (by norm_num))
  | succ m ih =>
    let p := m+2
    have hp : 2 ≤ p := by dsimp [p]; omega
    let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries p q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries p q.1 q.2
    let GC : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
      -C q • ContinuousLinearMap.fst ℝ ℝ ℝ + A q • ContinuousLinearMap.snd ℝ ℝ ℝ
    let GA : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
      -A q • ContinuousLinearMap.fst ℝ ℝ ℝ - C q • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hc : ContDiffOn ℝ m C H := ih.1
    have ha : ContDiffOn ℝ m A H := ih.2
    have hGC : ContDiffOn ℝ m GC H := (hc.neg.smul contDiffOn_const).add (ha.smul contDiffOn_const)
    have hGA : ContDiffOn ℝ m GA H := (ha.neg.smul contDiffOn_const).sub (hc.smul contDiffOn_const)
    have hcos : ContDiffOn ℝ (m+1) (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (p+1) q.1 q.2) H := by
      have hcont : ContinuousOn (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries (p+1) q.1 q.2) H := by
        intro q hq
        exact boundaryDampedCosinePowerSeries_continuousWithinAt (by omega) hq
      apply nativeHalfPlane_contDiffOn_succ_of_open_gradient m hcont hGC
      intro q hq
      exact boundaryDampedCosinePowerSeries_joint_hasFDerivAt hp hq
    have hsin : ContDiffOn ℝ (m+1) (fun q : ℝ × ℝ => boundaryDampedSinePowerSeries (p+1) q.1 q.2) H := by
      apply nativeHalfPlane_contDiffOn_succ_of_open_gradient m (boundaryDampedSinePowerSeries_continuousOn_closed (p := p+1) (by omega)) hGA
      intro q hq
      exact boundaryDampedSinePowerSeries_joint_hasFDerivAt hp hq
    simpa only [p,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using And.intro hcos hsin


end SteklovLean.Realization.Finite
