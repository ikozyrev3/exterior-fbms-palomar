module

public import SteklovLean.Realization.Finite.BulkInterior

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.EndInterior
set_option backward.isDefEq.respectTransparency false

open BulkInterior

abbrev Data := Params × ℝ × ℝ

def flat (y : Data × (ℝ × ℝ)) : ℝ :=
  y.1.2.2 + y.1.2.1 * (y.2.1 + Real.log ‖1 - ((y.1.1.2.2.1 * Real.exp (-y.2.1) : ℝ) : ℂ) * phase (y.1.1,y.2)‖)

def profile (y : Data × (ℝ × ℝ)) : ℝ :=
  let u := y.1.1.1.1 * Real.exp (-y.2.1)
  let v := y.1.1.1.2
  let w := y.1.2.1
  let r := y.1.1.2.1.1 * Real.exp (-y.2.1)
  let b := y.1.1.2.1.2
  let q := Complex.reCLM (phase (y.1.1,y.2))
  flat y + ((4*u*v*q - 2*(u^2+v^2))*flat y + 2*v^2*w +
    4*v*(u*((u^2+v^2-1)/4 - (y.2.1+b)) - r)*q*w) / ((1+u^2)*(1+v^2))

theorem cast_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
theorem re_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (fun x => Complex.reCLM x) := Complex.reCLM.contDiff
attribute [local fun_prop] cast_smooth re_smooth

theorem smooth {A : ℝ} {p : Data} (hp : p.1 ∈ carrier A) :
    ContDiffAt ℝ ∞ profile (p,0) := by
  have hn : 1 - ((p.1.2.2.1 * Real.exp (-(0 : ℝ)) : ℝ) : ℂ) * phase (p.1,0) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh := congrArg norm he
    have hz := Metric.mem_closedBall.mp hp.2.2.2
    rw [dist_zero_right] at hz
    simp [phase, abs_of_nonneg hp.2.2.1.1] at hh
    have hw := mul_le_mul_of_nonneg_left hz hp.2.2.1.1
    linarith [hp.2.2.1.2, Real.exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num)]
  have hf : ContDiffAt ℝ ∞ flat (p,0) := by
    unfold flat
    refine ContDiffAt.add (by fun_prop) (ContDiffAt.mul (by fun_prop) (ContDiffAt.add (by fun_prop) ?_))
    apply ContDiffAt.log
    · apply ContDiffAt.norm (𝕜 := ℝ)
      · unfold phase
        fun_prop
      · exact hn
    · exact norm_ne_zero_iff.mpr hn
  unfold profile
  dsimp only
  apply ContDiffAt.add hf
  apply ContDiffAt.div
  · unfold phase
    fun_prop
  · fun_prop
  · positivity

def params (c t s φ : ℝ) : Data :=
  (
  ((Real.exp (-t), Real.exp (-s)), (t * Real.exp (-t), c⁻¹ - Real.artanh c),
    Real.exp (s-t), Complex.exp (φ * Complex.I)), (1+t)⁻¹, (t-s)/(1+t))

theorem mem {A c t s : ℝ} (ha : |c⁻¹ - Real.artanh c| ≤ A)
    (ht : 0 ≤ s) (hs : s + 1 ≤ t) (φ : ℝ) : params c t s φ ∈ carrier A ×ˢ Icc 0 1 ×ˢ Icc 0 1 := by
  have ht0 : 0 ≤ t := by linarith
  refine ⟨?_, ⟨by dsimp [params]; positivity, inv_le_one_of_one_le₀ (by linarith)⟩, div_nonneg (by linarith) (by positivity), (div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)⟩
  have hr : t * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp t]
  exact ⟨⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩,
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩⟩,
    ⟨⟨by dsimp [params]; positivity, hr⟩, abs_le.mp ha⟩,
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith)⟩,
    by simp [params, Metric.mem_closedBall, Complex.norm_exp]⟩

theorem weight (t s : ℝ) :
    Real.exp (-t) * Real.exp (-s) * Real.cosh (t-s) =
      (Real.exp (-t)^2 + Real.exp (-s)^2)/2 := by
  rw [Real.cosh_eq, ← mul_div_assoc, mul_add, sq, sq]
  simp only [← Real.exp_add]
  rw [add_comm (Real.exp (-t + -s + (t-s)))]
  congr 3 <;> ring

theorem flat_eq (c t s φ h k : ℝ) (hs : s < t+h) :
    flat (params c t s φ,(h,k)) = (1+t)⁻¹ * interiorFlatLogTarget (t+h) s (φ+k) 0 := by
  have hn : Complex.exp (((t+h : ℝ) : ℂ) + ((φ+k : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp ((s : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    intro he
    have := congrArg norm he
    simp [Complex.norm_exp] at this
    linarith
  rw [interiorFlatLogTarget_eq _ _ _ _ hn, max_eq_left (by linarith),
    abs_of_pos (by linarith : 0 < t+h-s), sub_zero, dampedLogKernel]
  simp only [flat, params, phase, ← Real.exp_add, ← Complex.exp_add, Complex.ofReal_add,
    add_mul, show s-t + -h = -(t+h-s) by ring]
  rw [div_eq_mul_inv]; ring

set_option maxHeartbeats 1200000 in
theorem profile_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (t s φ h k : ℝ) (hs : s < t+h) :
    profile (params c t s φ,(h,k)) = (1+t)⁻¹ * field c s (t+h,φ+k) := by
  have hn : Complex.exp (((t+h : ℝ) : ℂ) + ((φ+k : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp (s : ℂ) := by
    intro he
    have := congrArg norm he
    simp [Complex.norm_exp] at this
    linarith
  have hq : Complex.reCLM (phase ((params c t s φ).1,(h,k))) = Real.cos (φ+k) := by
    change (Complex.exp ((φ : ℂ)*Complex.I) * Complex.exp ((k : ℂ)*Complex.I)).re = _
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have he (x : ℝ) : Real.exp (-2*x) = Real.exp (-x)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [profile, field, hq, flat_eq c t s φ h k hs,
    interiorNonreflectedError_eq_unfolded hc hc1 hd _ _ _ hn,
    radialSech_eq_scaled_exponential, he]
  simp only [params, mul_assoc t, ← Real.exp_add, show -t + -h = -(t+h) by ring]
  rw [mul_add ((1+t)⁻¹)]
  congr 1
  rw [div_mul_div_comm, div_mul_eq_mul_div, ← mul_div_assoc]
  congr 1
  have hv : Real.exp (-(t+h)) * Real.exp (-s) * Real.exp (t+h-s) = Real.exp (-s)^2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination -2 * (1+t)⁻¹ * hv + 4 * (1+t)⁻¹ * interiorFlatLogTarget (t+h) s (φ+k) 0 * weight (t+h) s

/-- Target jets in the entire upper end, uniformly in its length and the phase. -/
theorem bound (A : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℝ}, 0 < c → c < 1 → criticality c ≠ 0 →
      |c⁻¹ - Real.artanh c| ≤ A → ∀ t s φ : ℝ, 0 ≤ s → s+1 ≤ t →
        ‖iteratedFDeriv ℝ n (field c s) (t,φ)‖ ≤ B * (1+t) := by
  let S := (carrier A ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ ({0} : Set (ℝ × ℝ))
  have hS : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod
    (isCompact_closedBall _ _)))).prod (isCompact_Icc.prod isCompact_Icc) |>.prod isCompact_singleton
  have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ n profile y‖) S := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    change z = 0 at hz
    subst z
    exact ((smooth (p := p) hp.1).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hS.bddAbove_image hcont
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro c hc hc1 hd ha t s φ ht hs
  have hp := mem ha ht hs φ
  have hb := (parameterSlice_iteratedFDeriv_norm_le _ _ n (smooth (p := params c t s φ) hp.1)).trans
    (hB (mem_image_of_mem _ (show (params c t s φ,0) ∈ S from ⟨hp,rfl⟩)))
  have he : (fun z => profile (params c t s φ,z)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
      (fun z => (1+t)⁻¹ • field c s ((t,φ)+z)) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (lt_mem_nhds (show s-t < (0 : ℝ × ℝ).1 by simp; linarith))] with z hz
    exact profile_eq hc hc1 hd t s φ z.1 z.2 (by linarith)
  have hg : ContDiffAt ℝ ∞ (fun z => profile (params c t s φ,z)) (0 : ℝ × ℝ) :=
    (smooth (p := params c t s φ) hp.1).comp _ (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (params c t s φ,z)) 0)
  have hpos : 0 < 1+t := by linarith
  have hf : ContDiffAt ℝ ∞ (fun z => field c s ((t,φ)+z)) (0 : ℝ × ℝ) := by
    simpa only [smul_inv_smul₀ hpos.ne'] using (hg.congr_of_eventuallyEq he.symm).const_smul (1+t)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply' (hf.of_le (by simp)), iteratedFDeriv_comp_add_left, add_zero] at hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div] at hb
  exact (div_le_iff₀ hpos).mp (hb.trans (by linarith [le_max_left B 0]))


