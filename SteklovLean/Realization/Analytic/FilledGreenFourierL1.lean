module

public import SteklovLean.Realization.Analytic.FilledGreenStripIntegrability

@[expose] public section

/-! Summable L1 bounds for the actual high Green angular integrands on
finite source strips. The measure uses angular length, not probability Haar. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set

theorem norm_filledHigherGreen_angular_source_envelope {k c d a t s Q : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2) (hQ : 0≤Q)
    (ht : a≤t) (hs : a≤s) (m : ℤ) (θ φ : AddCircle (2*Real.pi))
    {v : ℝ} (hv : |v|≤Q) :
    ‖filledHigherGreen k c d a t s*circleCosine (2*Real.pi) m (θ-φ)*v‖≤
      (4*Q/k)*Real.exp (-k*|t-s|) := by
  have h := filledHigherGreen_source_majorant (δ := 0) (q := fun _ => v) hk hc hd
    (by norm_num) hQ ht hs (by simpa using hv)
  simp only [mul_zero,zero_mul,neg_zero,Real.exp_zero,mul_one,sub_zero] at h
  rw [Real.norm_eq_abs,mul_right_comm (filledHigherGreen k c d a t s),abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_circleCosine_le_one _ m (θ-φ)) (abs_nonneg _)).trans
    (by simpa only [mul_one] using h)

theorem filledHigherGreen_strip_integrable_L1_bound {k c d a t b Q : ℝ}
    (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2) (hQ : 0≤Q) (ht : a≤t)
    (m : ℤ) (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ)
    (hq : Measurable q)
    (hbq : ∀ p∈((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q) :
    let S := (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))
    let μ := (volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi)))
    let F := fun p : ℝ×AddCircle (2*Real.pi) =>
      filledHigherGreen k c d a t p.1*circleCosine (2*Real.pi) m (θ-p.2)*q p
    IntegrableOn F S μ ∧ (∫ p in S, ‖F p‖ ∂μ)≤
      (8*Q*(volume : Measure (AddCircle (2*Real.pi))).real univ)/k^2 := by
  dsimp only
  have hk0 : 0<k := by linarith
  have hC : 0≤4*Q/k := by positivity
  have hmajor : Integrable (fun p : ℝ×AddCircle (2*Real.pi) =>
      (4*Q/k)*Real.exp (-k*|t-p.1|)) ((volume : Measure ℝ).prod volume) :=
    ((integrable_laplaceKernel hk0 t).comp_fst (volume : Measure (AddCircle (2*Real.pi)))).const_mul _
  have hm : AEStronglyMeasurable (fun p : ℝ×AddCircle (2*Real.pi) =>
      filledHigherGreen k c d a t p.1*circleCosine (2*Real.pi) m (θ-p.2)*q p)
      (((volume : Measure ℝ).prod volume).restrict ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))) := by
    have hg : Continuous (fun p : ℝ×AddCircle (2*Real.pi) => filledHigherGreen k c d a t p.1) :=
      ((continuous_filledHigherGreen k c d a t).congr (fun s => filledHigherGreen_symm k c d a s t)).comp continuous_fst
    exact ((hg.measurable.mul (((continuous_circleCosine _ _).comp
      (continuous_const.sub continuous_snd)).measurable)).mul hq).aestronglyMeasurable
  have he : ∀ᵐ p ∂(((volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi)))).restrict
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))),
      ‖filledHigherGreen k c d a t p.1*circleCosine (2*Real.pi) m (θ-p.2)*q p‖≤
        (4*Q/k)*Real.exp (-k*|t-p.1|) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    exact norm_filledHigherGreen_angular_source_envelope hk hc hd hQ ht hp.1.1 m θ p.2 (hbq p hp)
  have hi := hmajor.integrableOn.mono' hm he
  refine ⟨hi,?_⟩
  have h1 := integral_mono_ae hi.norm hmajor.integrableOn he
  have h2 := integral_mono_measure (Measure.restrict_le_self (s := (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))))
    (Filter.Eventually.of_forall (fun p : ℝ×AddCircle (2*Real.pi) => mul_nonneg hC (Real.exp_pos _).le)) hmajor
  have h := h1.trans h2
  rw [integral_const_mul,
    integral_fun_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure (AddCircle (2*Real.pi))))
      (fun s : ℝ => Real.exp (-k*|t-s|)),integral_laplaceKernel hk0 t] at h
  simp only [smul_eq_mul] at h
  exact h.trans_eq (by field_simp; ring)

theorem summable_filledHigherGreen_strip_integral_norm {c d a t b Q : ℝ}
    (hc : 1/2≤c) (hd : d≤1/2) (hQ : 0≤Q) (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ) (hq : Measurable q)
    (hbq : ∀ p∈((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q) :
    Summable (fun n : ℕ => ∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      ‖filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
        circleCosine (2*Real.pi) (n+2) (θ-p.2)*q p‖ ∂(volume : Measure ℝ).prod volume) := by
  have hs : Summable (fun n : ℕ => 1/((n+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
    (hs.mul_left (8*Q*(volume : Measure (AddCircle (2*Real.pi))).real univ))
  intro n
  have hb := (filledHigherGreen_strip_integrable_L1_bound (k := ((n+2 : ℕ) : ℝ))
    (by exact_mod_cast (show 2≤n+2 by omega)) hc hd hQ ht (n+2) θ q hq hbq).2
  simpa only [mul_one_div] using hb

theorem integral_filledHigherGreen_tsum_mul_source {c d a t b Q : ℝ}
    (hc : 1/2≤c) (hd : d≤1/2) (hQ : 0≤Q) (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ) (hq : Measurable q)
    (hbq : ∀ p∈((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      (∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
        circleCosine (2*Real.pi) (n+2) (θ-p.2))*q p ∂(volume : Measure ℝ).prod volume)=
      ∑' n : ℕ, ∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
        filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
          circleCosine (2*Real.pi) (n+2) (θ-p.2)*q p ∂(volume : Measure ℝ).prod volume := by
  have hi (n : ℕ) := (filledHigherGreen_strip_integrable_L1_bound (k := ((n+2 : ℕ) : ℝ))
    (by exact_mod_cast (show 2≤n+2 by omega)) hc hd hQ ht (n+2) θ q hq hbq).1
  have he := integral_tsum_of_summable_integral_norm hi
    (summable_filledHigherGreen_strip_integral_norm hc hd hQ ht θ q hq hbq)
  simpa only [tsum_mul_right] using he.symm

theorem filledDoublingGreen_convolution_fourier_expansion {d t b Q : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (ht : filledDoublingA d≤t) (hb : filledDoublingA d≤b)
    (hQ : 0≤Q) (θ : AddCircle (2*Real.pi)) (q : ℝ×AddCircle (2*Real.pi) → ℝ) (hq : Measurable q)
    (hbq : ∀ p∈((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))), |q p|≤Q) :
    let a := filledDoublingA d
    let c := filledDoublingC d
    let S := (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))
    let μ := (volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi)))
    (∫ p in S, filledFullGreenKernel c d a t p.1 θ p.2*q p ∂μ)=
      ((∫ p in S, filledZeroGreen c d a t p.1*q p ∂μ)+
        2*(∫ p in S, filledFirstGreen c a t p.1*circleCosine (2*Real.pi) 1 (θ-p.2)*q p ∂μ)+
        2*(∑' n : ℕ, ∫ p in S, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
          circleCosine (2*Real.pi) (n+2) (θ-p.2)*q p ∂μ))/(2*Real.pi) := by
  dsimp only
  let a := filledDoublingA d
  let c := filledDoublingC d
  let S := (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))
  let μ := (volume : Measure ℝ).prod (volume : Measure (AddCircle (2*Real.pi)))
  have hbound : ∀ᵐ p ∂μ.restrict S, ‖q p‖≤Q := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    simpa only [Real.norm_eq_abs] using hbq p hp
  have h0 : IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) => filledZeroGreen c d a t p.1*q p) S μ := by
    have hc0 := (continuous_filledZeroGreen_source c d a t).comp
      (continuous_fst : Continuous (fun p : ℝ×AddCircle (2*Real.pi) => p.1))
    exact (hc0.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mul_bdd
      hq.aestronglyMeasurable hbound
  have h1 : IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) =>
      filledFirstGreen c a t p.1*circleCosine (2*Real.pi) 1 (θ-p.2)*q p) S μ := by
    have hc1 : Continuous (fun p : ℝ×AddCircle (2*Real.pi) =>
        filledFirstGreen c a t p.1*circleCosine (2*Real.pi) 1 (θ-p.2)) :=
      (((continuous_filledFirstGreen c a t).congr (fun s => filledFirstGreen_symm c a s t)).comp
        continuous_fst).mul ((continuous_circleCosine _ _).comp (continuous_const.sub continuous_snd))
    exact (hc1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mul_bdd
      hq.aestronglyMeasurable hbound
  have hK := integrableOn_filledDoublingGreen_mul_bounded_source hd0 hd ht hb θ q hq hbq
  have hH : IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) =>
      (∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
        circleCosine (2*Real.pi) (n+2) (θ-p.2))*q p) S μ := by
    have hh := ((hK.const_mul (2*Real.pi)).sub (h0.add (h1.const_mul 2))).div_const 2
    change Integrable _ (μ.restrict S)
    convert! hh using 1
    funext p
    simp only [Pi.sub_apply,Pi.add_apply]
    unfold filledFullGreenKernel
    dsimp only [a,c]
    field_simp [Real.pi_ne_zero]
    ring
  have he : (fun p : ℝ×AddCircle (2*Real.pi) => filledFullGreenKernel c d a t p.1 θ p.2*q p)=
      fun p => (filledZeroGreen c d a t p.1*q p+
        2*(filledFirstGreen c a t p.1*circleCosine (2*Real.pi) 1 (θ-p.2)*q p)+
        2*((∑' n : ℕ, filledHigherGreen ((n+2 : ℕ) : ℝ) c d a t p.1*
          circleCosine (2*Real.pi) (n+2) (θ-p.2))*q p))/(2*Real.pi) := by
    funext p
    unfold filledFullGreenKernel
    ring
  have h01 : IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) =>
      filledZeroGreen c d a t p.1*q p+
        2*(filledFirstGreen c a t p.1*circleCosine (2*Real.pi) 1 (θ-p.2)*q p)) S μ := h0.add (h1.const_mul 2)
  change (∫ p in S, filledFullGreenKernel c d a t p.1 θ p.2*q p ∂μ)=_
  rw [he,integral_div,integral_add h01 (hH.const_mul 2),
    integral_add h0 (h1.const_mul 2),integral_const_mul,integral_const_mul]
  rw [integral_filledHigherGreen_tsum_mul_source (filledDoublingC_lower hd) hd hQ ht θ q hq hbq]

end Steklov.Realization.Analytic
