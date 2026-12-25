module

public import SteklovLean.Realization.Finite.BoundaryCosineCubicHarmonic
public import SteklovLean.Realization.Finite.BoundaryCubicJointHessian

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The literal angular derivative of the universal cubic principal mode. -/
def boundaryDampedCubicAngular (h φ : ℝ) : ℝ :=
  ∑' k : ℕ, -Real.exp (-(((k+1:ℕ):ℝ))*h) *
    Real.sin (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)

/-- The angular modes have a uniform, summable inverse-square bound,
 including the edge and all angles. -/
theorem boundaryDampedCubicAngular_mode_bound {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) (k : ℕ) :
    ‖-Real.exp (-(((k+1:ℕ):ℝ))*h) * Real.sin (((k+1:ℕ):ℝ)*φ) /
      (((k+1:ℕ):ℝ)^2)‖ ≤ 1/(((k+1:ℕ):ℝ)^2) := by
  let n : ℝ := ((k+1:ℕ):ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have he : Real.exp (-n*h) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hh)
  change |-Real.exp (-n*h)*Real.sin (n*φ)/n^2| ≤ 1/n^2
  rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos (sq_pos_of_pos hn)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hs := Real.abs_sin_le_one (n*φ)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.sin (n*φ)))]

theorem boundaryDampedCubicAngular_summable {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) :
    Summable (fun k : ℕ => -Real.exp (-(((k+1:ℕ):ℝ))*h) *
      Real.sin (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)) := by
  have hs : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  exact hs.of_norm_bounded (boundaryDampedCubicAngular_mode_bound hh φ)

/-- The universal inverse-cubic series has its genuine joint gradient on
 the open half-plane, with the exact square and sine mode sums. -/
theorem boundaryDampedCosinePowerSeries_three_joint_hasFDerivAt {q : ℝ × ℝ} (hq : 0 < q.1) :
    HasFDerivAt (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 x.1 x.2)
      (-boundaryDampedSquareSeries q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        boundaryDampedCubicAngular q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ × ℝ → ℝ := fun k x => Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)^3
  let R : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)^2
  let A : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.sin ((n k)*x.2)/(n k)^2
  let G : ℕ → ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun k x =>
    R k x • ContinuousLinearMap.fst ℝ ℝ ℝ + A k x • ContinuousLinearMap.snd ℝ ℝ ℝ
  let u : ℕ → ℝ := fun k => 2/(n k)^2
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,n,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 2
  have hd (k : ℕ) (x : ℝ × ℝ) : HasFDerivAt (f k) (G k x) x := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have he := ((hasDerivAt_id x.1).const_mul (-(n k))).exp
    have ha := ((hasDerivAt_id x.2).const_mul (n k)).cos
    have hh := ((he.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).mul
      (ha.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))).mul
        (hasFDerivAt_const ((n k)^3)⁻¹ x)
    convert hh using 1
    · funext z
      simp only [f,Function.comp_apply,Pi.mul_apply,div_eq_mul_inv,id_eq]
    · apply ContinuousLinearMap.ext
      intro v
      simp only [G,R,A,Function.comp_apply,Pi.mul_apply,id_eq,add_apply,smul_apply,one_mul,zero_apply,add_zero]
      have hcancel : n k * (n k)⁻¹ ^ 3 = (n k)⁻¹ ^ 2 := by
        calc
          _ = (n k * (n k)⁻¹) * (n k)⁻¹ ^ 2 := by ring
          _ = _ := by rw [mul_inv_cancel₀ hn,one_mul]
      simp only [div_eq_mul_inv, ← inv_pow, smul_eq_mul, mul_one, mul_zero, add_zero]
      rw [← hcancel]
      ring
  have hb (k : ℕ) (x : ℝ × ℝ) (hx : x ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) : ‖G k x‖ ≤ u k := by
    have hr : ‖R k x‖ ≤ 1/(n k)^2 := by
      have hh := boundaryDampedCosinePowerSeries_summable (p := 2) (by norm_num) hx.1.le x.2
      have ht : ‖Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)^2‖ ≤ 1/(n k)^2 := by
        have hn : 0 < n k := by dsimp [n]; positivity
        have he : Real.exp (-(n k)*x.1) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hx.1.le)
        rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (sq_pos_of_pos hn)]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have hc := Real.abs_cos_le_one ((n k)*x.2)
        nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos ((n k)*x.2)))]
      simpa only [R,neg_mul,neg_div,norm_neg] using ht
    have ha : ‖A k x‖ ≤ 1/(n k)^2 := boundaryDampedCubicAngular_mode_bound hx.1.le x.2 k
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
    boundaryDampedCosinePowerSeries_summable (p := 3) (by norm_num) hq.le q.2
  have hs := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioi.prod isOpen_univ)
    ((convex_Ioi (0:ℝ)).isPreconnected.prod isPreconnected_univ)
    (fun k x _ => hd k x) hb hmem hsum hmem
  have hr : Summable (fun k => R k q) := by
    have hh := (boundaryDampedCosinePowerSeries_summable (p := 2) (by norm_num) hq.le q.2).neg
    simpa only [R,n,neg_div,neg_mul] using hh
  have ha : Summable (fun k => A k q) := boundaryDampedCubicAngular_summable hq.le q.2
  dsimp only [G] at hs
  rw [(hr.smul_const _).tsum_add (ha.smul_const _),hr.tsum_smul_const,ha.tsum_smul_const] at hs
  have hR : (∑' k, R k q) = -boundaryDampedSquareSeries q.1 q.2 := by
    have he : (fun k => R k q) = (fun k => -(Real.exp (-(n k)*q.1)*Real.cos ((n k)*q.2)/(n k)^2)) := by
      funext k
      dsimp [R]
      ring
    rw [he,tsum_neg]
    rfl
  rw [hR] at hs
  exact hs

/-- The genuine joint gradient of the sine series is the rotated
 logarithmic gradient on every positive-height point. -/
theorem boundaryDampedCubicAngular_joint_hasFDerivAt {q : ℝ × ℝ} (hq : 0 < q.1) :
    HasFDerivAt (fun x : ℝ × ℝ => boundaryDampedCubicAngular x.1 x.2)
      (-Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        dampedLogKernel q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  let n : ℕ → ℝ := fun k => ((k+1:ℕ):ℝ)
  let f : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.sin ((n k)*x.2)/(n k)^2
  let R : ℕ → ℝ × ℝ → ℝ := fun k x => Real.exp (-(n k)*x.1)*Real.sin ((n k)*x.2)/(n k)
  let A : ℕ → ℝ × ℝ → ℝ := fun k x => -Real.exp (-(n k)*x.1)*Real.cos ((n k)*x.2)/(n k)
  let G : ℕ → ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun k x =>
    R k x • ContinuousLinearMap.fst ℝ ℝ ℝ + A k x • ContinuousLinearMap.snd ℝ ℝ ℝ
  let ε := q.1/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let u : ℕ → ℝ := fun k => 2*Real.exp (-ε*(n k))
  have hu : Summable u := by
    have hs := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hε)).comp_injective Nat.succ_injective
    have he : (fun k : ℕ => Real.exp (((k+1:ℕ):ℝ)*(-ε))) = fun k => Real.exp (-ε*(n k)) := by
      funext k
      dsimp [n]
      congr 1
      ring
    have hs' : Summable (fun k : ℕ => Real.exp (((k+1:ℕ):ℝ)*(-ε))) := by
      simpa only [Function.comp_def] using hs
    rw [he] at hs'
    exact hs'.mul_left 2
  have hd (k : ℕ) (x : ℝ × ℝ) : HasFDerivAt (f k) (G k x) x := by
    have hn : n k ≠ 0 := by dsimp [n]; positivity
    have he := ((hasDerivAt_id x.1).const_mul (-(n k))).exp
    have ha := ((hasDerivAt_id x.2).const_mul (n k)).sin
    have hh := (((he.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).neg).mul
      (ha.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))).mul
        (hasFDerivAt_const ((n k)^2)⁻¹ x)
    convert hh using 1
    · funext z
      simp only [f,Function.comp_apply,Pi.mul_apply,Pi.neg_apply,div_eq_mul_inv,id_eq]
    · apply ContinuousLinearMap.ext
      intro v
      simp only [G,R,A,Function.comp_apply,Pi.mul_apply,Pi.neg_apply,id_eq,add_apply,smul_apply]
      simp only [div_eq_mul_inv, smul_eq_mul, mul_one, mul_zero, add_zero,
        neg_apply, zero_apply, neg_mul]
      field_simp [hn]
      simp only [smul_apply, smul_eq_mul, zero_apply]
      ring
  have hbound (k : ℕ) (x : ℝ × ℝ) (hx : x ∈ Ioi ε ×ˢ (univ : Set ℝ)) : ‖G k x‖ ≤ u k := by
    have hn : 1 ≤ n k := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n k := by linarith
    have he : Real.exp (-(n k)*x.1) ≤ Real.exp (-ε*(n k)) := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hx.1.le)])
    have ht (z : ℝ) (hz : |z| ≤ 1) :
        |Real.exp (-(n k)*x.1)*z/(n k)| ≤ Real.exp (-ε*(n k)) := by
      rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hn0]
      calc
        _ ≤ Real.exp (-(n k)*x.1)/(n k) := div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (Real.exp_pos _).le hz) hn0.le
        _ ≤ Real.exp (-(n k)*x.1) := div_le_self (Real.exp_pos _).le hn
        _ ≤ _ := he
    have hr : ‖R k x‖ ≤ Real.exp (-ε*(n k)) := by
      simpa only [R,Real.norm_eq_abs] using ht (Real.sin ((n k)*x.2)) (Real.abs_sin_le_one _)
    have ha : ‖A k x‖ ≤ Real.exp (-ε*(n k)) := by
      simpa only [A,neg_mul,neg_div,Real.norm_eq_abs,abs_neg] using
        ht (Real.cos ((n k)*x.2)) (Real.abs_cos_le_one _)
    calc
      _ ≤ ‖R k x • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
          ‖A k x • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ ‖R k x‖ + ‖A k x‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ _ := by dsimp [u]; simp only [Real.norm_eq_abs] at hr ha; linarith
  have hmem : q ∈ Ioi ε ×ˢ (univ : Set ℝ) := ⟨by change ε < q.1; dsimp [ε]; linarith,mem_univ _⟩
  have hf : Summable (fun k => f k q) := boundaryDampedCubicAngular_summable hq.le q.2
  have hs := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioi.prod isOpen_univ)
    ((convex_Ioi ε).isPreconnected.prod isPreconnected_univ)
    (fun k x _ => hd k x) hbound hmem hf hmem
  have hr := (hasSum_dampedSine_arg hq q.2).summable
  have ha := (hasSum_dampedCosine_log hq q.2).summable
  change Summable (fun k => R k q) at hr
  change Summable (fun k => A k q) at ha
  dsimp only [G] at hs
  rw [(hr.smul_const _).tsum_add (ha.smul_const _),hr.tsum_smul_const,ha.tsum_smul_const] at hs
  have hR : (∑' k, R k q) = -Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)) :=
    (hasSum_dampedSine_arg hq q.2).tsum_eq
  have hA : (∑' k, A k q) = dampedLogKernel q.1 q.2 := (hasSum_dampedCosine_log hq q.2).tsum_eq
  rw [hR,hA] at hs
  exact hs

/-- The angular derivative is jointly C¹ on the open half-plane. -/
theorem boundaryDampedCubicAngular_joint_contDiffAt_one {q : ℝ × ℝ} (hq : 0 < q.1) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => boundaryDampedCubicAngular x.1 x.2) q := by
  let P : ℝ × ℝ → ℂ := fun x => Complex.log (dampedComplexPhase x)
  let G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
    -(P x).im • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (P x).re • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hp : ContDiffAt ℝ 0 P q := by
    exact ((Complex.contDiffAt_log (dampedComplexPhase_mem_slitPlane hq)).restrict_scalars ℝ).comp q
      (dampedComplexPhase_contDiff.contDiffAt.of_le (by simp))
  have hG : ContDiffAt ℝ 0 G q := by
    have hr := Complex.reCLM.contDiff.contDiffAt.comp q hp
    have hi := Complex.imCLM.contDiff.contDiffAt.comp q hp
    exact (hi.neg.smul contDiffAt_const).add (hr.smul contDiffAt_const)
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).2
  refine ⟨G, ⟨{x : ℝ × ℝ | 0 < x.1},(isOpen_lt continuous_const continuous_fst).mem_nhds hq,?_⟩,hG⟩
  intro x hx
  have hh := boundaryDampedCubicAngular_joint_hasFDerivAt hx
  change HasFDerivAt (fun x : ℝ × ℝ => boundaryDampedCubicAngular x.1 x.2) _ x at hh
  convert hh using 1
  simp [G,P,dampedComplexPhase,dampedLogKernel,Complex.log_re,Complex.log_im]

/-- The universal cubic principal series has a genuine joint C² germ
 at every positive height. -/
theorem boundaryDampedCosinePowerSeries_three_joint_contDiffAt_two {q : ℝ × ℝ} (hq : 0 < q.1) :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 x.1 x.2) q := by
  let G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
    -boundaryDampedSquareSeries x.1 x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      boundaryDampedCubicAngular x.1 x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => boundaryDampedSquareSeries x.1 x.2) q :=
    (boundaryDampedSquareSeries_joint_contDiffAt_two hq).of_le (by norm_num)
  have ha := boundaryDampedCubicAngular_joint_contDiffAt_one hq
  have hG : ContDiffAt ℝ 1 G q := (hs.neg.smul contDiffAt_const).add (ha.smul contDiffAt_const)
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
  refine ⟨G, ⟨{x : ℝ × ℝ | 0 < x.1},(isOpen_lt continuous_const continuous_fst).mem_nhds hq,?_⟩,hG⟩
  intro x hx
  exact boundaryDampedCosinePowerSeries_three_joint_hasFDerivAt hx

/-- All four entries of the true joint Hessian of the inverse-cubic
 principal mode are the real and imaginary parts of the damped logarithm. -/
theorem boundaryDampedCosinePowerSeries_three_hessian_entries {h φ : ℝ} (hh : 0 < h) :
    let F : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries 3 q.1 q.2
    let H := fderiv ℝ (fderiv ℝ F) (h,φ)
    let L := dampedLogKernel h φ
    let A := Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I))
    H (1,0) (1,0) = -L ∧ H (0,1) (0,1) = L ∧
      H (0,1) (1,0) = -A ∧ H (1,0) (0,1) = -A := by
  dsimp only
  have he := joint_secondDerivative_entries (boundaryDampedCosinePowerSeries_three_joint_contDiffAt_two (q := (h,φ)) hh)
  dsimp only at he
  have hr : deriv (fun t => boundaryDampedCosinePowerSeries 3 t φ) =ᶠ[𝓝 h]
      (fun t => -boundaryDampedSquareSeries t φ) := by
    filter_upwards [(isOpen_Ioi.mem_nhds hh)] with t ht
    exact (boundaryDampedCosinePowerSeries_three_radial_second ht φ).1.deriv
  have hrr : deriv (deriv (fun t => boundaryDampedCosinePowerSeries 3 t φ)) h = -dampedLogKernel h φ := by
    rw [hr.deriv_eq]
    exact (boundaryDampedCosinePowerSeries_three_radial_second hh φ).2.deriv
  have haa := (boundaryDampedCosinePowerSeries_three_angular_second hh φ).deriv
  have hm := (boundaryDampedCosinePowerSeries_three_radial_gradient (h := h) (φ := φ) hh).comp_hasDerivAt φ
    ((hasDerivAt_const φ h).prodMk (hasDerivAt_id φ))
  have hmix : deriv (fun y => deriv (fun x => boundaryDampedCosinePowerSeries 3 x y) h) φ =
      -Complex.arg (1-(Real.exp (-h):ℂ)*Complex.exp ((φ:ℂ)*Complex.I)) := by
    simpa [Function.comp_def] using hm.deriv
  exact ⟨he.1.trans hrr,he.2.1.trans haa,he.2.2.1.trans hmix,he.2.2.2.trans (he.2.2.1.trans hmix)⟩


end SteklovLean.Realization.Finite
