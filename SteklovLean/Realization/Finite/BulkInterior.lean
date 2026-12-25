module

public import SteklovLean.Realization.Finite.NonreflectedJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BulkInterior
set_option backward.isDefEq.respectTransparency false

abbrev Params := (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℂ

def carrier (A : ℝ) : Set Params :=
  (Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Icc 0 1 ×ˢ Icc (-A) A) ×ˢ
    Icc 0 (Real.exp (-1)) ×ˢ Metric.closedBall 0 1

def phase (y : Params × (ℝ × ℝ)) : ℂ :=
  y.1.2.2.2 * Complex.exp (y.2.2 * Complex.I)

def flat (y : Params × (ℝ × ℝ)) : ℝ :=
  Real.log ‖1 - ((y.1.2.2.1 * Real.exp y.2.1 : ℝ) : ℂ) * phase y‖

def profile (y : Params × (ℝ × ℝ)) : ℝ :=
  let u := y.1.1.1 * Real.exp (-y.2.1)
  let v := y.1.1.2
  let w := y.1.2.2.1 * Real.exp y.2.1
  let r := y.1.2.1.1 * Real.exp (-y.2.1)
  let b := y.1.2.1.2
  let q := Complex.reCLM (phase y)
  flat y + ((4*u*v*q - 2*(u^2+v^2))*flat y + 2*u*v*w +
    4*v*(u*((u^2+v^2-1)/4 - (y.2.1+b)) - r)*q) / ((1+u^2)*(1+v^2))

theorem cast_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
theorem re_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (fun x => Complex.reCLM x) := Complex.reCLM.contDiff
attribute [local fun_prop] cast_smooth re_smooth

theorem smooth {A : ℝ} {p : Params} (hp : p ∈ carrier A) :
    ContDiffAt ℝ ∞ profile (p,0) := by
  have hn : 1 - ((p.2.2.1 * Real.exp (0 : ℝ) : ℝ) : ℂ) * phase (p,0) ≠ 0 := by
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

def params (c t s φ : ℝ) : Params :=
  ((Real.exp (-t), Real.exp (-s)), (t * Real.exp (-t), c⁻¹ - Real.artanh c),
    Real.exp (t-s), Complex.exp (φ * Complex.I))

theorem mem {A c t s : ℝ} (ha : |c⁻¹ - Real.artanh c| ≤ A)
    (ht : 0 ≤ t) (hs : t + 1 ≤ s) (φ : ℝ) : params c t s φ ∈ carrier A := by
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

def field (c s : ℝ) (z : ℝ × ℝ) : ℝ :=
  interiorFlatLogTarget z.1 s z.2 0 + interiorNonreflectedError c z.1 s z.2

theorem flat_eq (c t s φ h k : ℝ) (hs : t+h < s) :
    flat (params c t s φ,(h,k)) = interiorFlatLogTarget (t+h) s (φ+k) 0 := by
  have hn : Complex.exp (((t+h : ℝ) : ℂ) + ((φ+k : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp ((s : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    intro he
    have := congrArg norm he
    simp [Complex.norm_exp] at this
    linarith
  rw [interiorFlatLogTarget_eq _ _ _ _ hn, max_eq_right (by linarith),
    abs_of_neg (by linarith : t+h-s < 0), zero_add, sub_zero, dampedLogKernel, neg_neg]
  simp only [flat, params, phase, ← Real.exp_add, ← Complex.exp_add, Complex.ofReal_add,
    add_mul, show t-s+h = t+h-s by ring]

set_option maxHeartbeats 1200000 in
theorem profile_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (t s φ h k : ℝ) (hs : t+h < s) :
    profile (params c t s φ,(h,k)) = field c s (t+h,φ+k) := by
  have hn : Complex.exp (((t+h : ℝ) : ℂ) + ((φ+k : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp (s : ℂ) := by
    intro he
    have := congrArg norm he
    simp [Complex.norm_exp] at this
    linarith
  have hq : Complex.reCLM (phase (params c t s φ,(h,k))) = Real.cos (φ+k) := by
    change (Complex.exp ((φ : ℂ)*Complex.I) * Complex.exp ((k : ℂ)*Complex.I)).re = _
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have he (x : ℝ) : Real.exp (-2*x) = Real.exp (-x)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [profile, field, hq, flat_eq c t s φ h k hs,
    interiorNonreflectedError_eq_unfolded hc hc1 hd _ _ _ hn,
    radialSech_eq_scaled_exponential, he]
  simp only [params, mul_assoc t, ← Real.exp_add, show -t + -h = -(t+h) by ring,
    show t-s+h = t+h-s by ring]
  congr 1
  rw [div_mul_div_comm, div_mul_eq_mul_div]
  congr 1
  linear_combination 4 * interiorFlatLogTarget (t+h) s (φ+k) 0 * weight (t+h) s

/-- Target jets in the entire lower strip, uniformly in its length and the phase. -/
theorem bound (A : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℝ}, 0 < c → c < 1 → criticality c ≠ 0 →
      |c⁻¹ - Real.artanh c| ≤ A → ∀ t s φ : ℝ, 0 ≤ t → t+1 ≤ s →
        ‖iteratedFDeriv ℝ n (field c s) (t,φ)‖ ≤ B := by
  let S := carrier A ×ˢ ({0} : Set (ℝ × ℝ))
  have hS : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod
    (isCompact_closedBall _ _)))).prod isCompact_singleton
  have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ n profile y‖) S := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    change z = 0 at hz
    subst z
    exact ((smooth hp).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hS.bddAbove_image hcont
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro c hc hc1 hd ha t s φ ht hs
  have hp := mem ha ht hs φ
  have hb := (parameterSlice_iteratedFDeriv_norm_le _ _ n (smooth hp)).trans
    (hB (mem_image_of_mem _ (show (params c t s φ,0) ∈ S from ⟨hp,rfl⟩)))
  have he : (fun z => profile (params c t s φ,z)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
      (fun z => field c s ((t,φ)+z)) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (gt_mem_nhds (show (0 : ℝ × ℝ).1 < s-t by simp; linarith))] with z hz
    exact profile_eq hc hc1 hd t s φ z.1 z.2 (by linarith)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_comp_add_left, add_zero] at hb
  exact hb.trans (by linarith [le_max_left B 0])


