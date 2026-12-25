module

public import SteklovLean.Realization.Analytic.FilledPhysicalCutConormal

@[expose] public section

/-! Support separation uses the genuine quotient-cylinder metric, not
only a particular real angular representative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem circle_coe_dist_le_abs (a b : ℝ) :
    dist (a : AddCircle (2*Real.pi)) (b : AddCircle (2*Real.pi))≤|a-b| := by
  rw [dist_eq_norm,← AddCircle.coe_sub]
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (m := a-b) (S := AddSubgroup.zmultiples (2*Real.pi)))

theorem physicalCentre_quotient_dist_le_norm {k : ℝ} (hk : 0≤k) (base p : ℝ×ℝ) :
    k*dist (p.1,(p.2 : AddCircle (2*Real.pi))) (base.1,(base.2 : AddCircle (2*Real.pi)))≤
      ‖(⟨k*(p.1-base.1),k*(p.2-base.2)⟩ : ℂ)‖ := by
  rw [Prod.dist_eq,Real.dist_eq,mul_max_of_nonneg _ _ hk]
  apply max_le
  · have h := Complex.abs_re_le_norm (⟨k*(p.1-base.1),k*(p.2-base.2)⟩ : ℂ)
    simpa only [abs_mul,abs_of_nonneg hk] using h
  · have hd := mul_le_mul_of_nonneg_left (circle_coe_dist_le_abs p.2 base.2) hk
    have h := Complex.abs_im_le_norm (⟨k*(p.1-base.1),k*(p.2-base.2)⟩ : ℂ)
    exact hd.trans (by simpa only [abs_mul,abs_of_nonneg hk] using h)

theorem physicalCentreQuotientPeriodization_zero_of_dist {k B : ℝ} (hk : 0≤k)
    (base : ℝ×ℝ) (f : ℂ→ℝ) (hf : ∀ z, B≤‖z‖ → f z=0)
    (p : ℝ×AddCircle (2*Real.pi))
    (hp : B≤k*dist p (base.1,(base.2 : AddCircle (2*Real.pi)))) :
    physicalCentreQuotientPeriodization k base f p=0 := by
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective p.2
  have hpEq : p=(p.1,(θ : AddCircle (2*Real.pi))) := Prod.ext rfl hθ.symm
  rw [hpEq]
  change verticalPeriodization (2*Real.pi*k) f (⟨k*(p.1-base.1),k*(θ-base.2)⟩ : ℂ)=0
  have hzero : ∀ n : ℤ, f ((⟨k*(p.1-base.1),k*(θ-base.2)⟩ : ℂ)+
      (((n : ℝ)*(2*Real.pi*k : ℝ) : ℝ) : ℂ)*Complex.I)=0 := by
    intro n
    let c := (n : ℝ)*(2*Real.pi)
    have hn : (c : AddCircle (2*Real.pi))=0 := by
      change (((n : ℝ)*(2*Real.pi) : ℝ) : AddCircle (2*Real.pi))=0
      rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
    have hc : ((θ+c : ℝ) : AddCircle (2*Real.pi))=p.2 := by
      rw [AddCircle.coe_add,hn,add_zero,hθ]
    have he : (⟨k*(p.1-base.1),k*(θ-base.2)⟩ : ℂ)+
        (((n : ℝ)*(2*Real.pi*k : ℝ) : ℝ) : ℂ)*Complex.I=
        (⟨k*(p.1-base.1),k*(θ+c-base.2)⟩ : ℂ) := by
      apply Complex.ext <;> simp [c] <;> ring
    rw [he]
    apply hf
    have hd := physicalCentre_quotient_dist_le_norm hk base (p.1,θ+c)
    rw [hc] at hd
    exact hp.trans hd
  unfold verticalPeriodization
  simp_rw [hzero]
  exact tsum_zero

theorem filledPhysicalQuotientSeed_zero_of_separation {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (f : CircleC2Jet α) (p : FilledCylinder (filledDoublingA d))
    (hp : 2≤filledDoublingScale d t0.val*
      dist (p.1.val,p.2) (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    filledPhysicalQuotientSeed t0 θ0 R f p=0 :=
  physicalCentreQuotientPeriodization_zero_of_dist (filledDoublingScale_pos hd0 hd t0.property).le
    (t0.val,θ0) (holeCartesianFixedCutoffComplexValue R f)
    (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero_closed f z hz) (p.1.val,p.2) hp

theorem filledHomogeneousQuotient_value_of_separation {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (p : FilledCylinder (filledDoublingA d))
    (hp : 2≤filledDoublingScale d t0.val*
      dist (p.1.val,p.2) (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    filledHomogeneousQuotient hd hα1 hδ hδ1 t0 θ0 R f C U p=
      -filledNativeQuotientCorrection hd hα1 hδ hδ1 C U p := by
  unfold filledHomogeneousQuotient
  rw [filledPhysicalQuotientSeed_zero_of_separation hd0 hd t0 θ0 f p hp,zero_sub]

theorem physicalCentreQuotientPeriodization_eventually_zero {k B : ℝ} (hk : 0≤k)
    (base : ℝ×ℝ) (f : ℂ→ℝ) (hf : ∀ z, B≤‖z‖ → f z=0)
    (p : ℝ×AddCircle (2*Real.pi))
    (hp : B<k*dist p (base.1,(base.2 : AddCircle (2*Real.pi)))) :
    physicalCentreQuotientPeriodization k base f =ᶠ[nhds p] (fun _ ↦ 0) := by
  have hc : Continuous (fun q : ℝ×AddCircle (2*Real.pi) ↦
      k*dist q (base.1,(base.2 : AddCircle (2*Real.pi)))) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have ho : {q : ℝ×AddCircle (2*Real.pi) | B<k*dist q (base.1,(base.2 : AddCircle (2*Real.pi)))}∈nhds p :=
    (isOpen_lt continuous_const hc).mem_nhds hp
  filter_upwards [ho] with q hq
  exact physicalCentreQuotientPeriodization_zero_of_dist hk base f hf q hq.le

theorem filledPhysicalPeriodizedSeed_eventually_zero_of_separation {d R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (f : CircleC2Jet α) (p : ℝ×ℝ)
    (hp : 2<filledDoublingScale d t0.val*
      dist (p.1,(p.2 : AddCircle (2*Real.pi))) (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    filledPhysicalPeriodizedSeed t0 θ0 R f =ᶠ[nhds p] (fun _ ↦ 0) := by
  have h := physicalCentreQuotientPeriodization_eventually_zero
    (filledDoublingScale_pos hd0 hd t0.property).le (t0.val,θ0)
    (holeCartesianFixedCutoffComplexValue R f)
    (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero_closed f z hz)
    (p.1,(p.2 : AddCircle (2*Real.pi))) hp
  have hc : Continuous (fun q : ℝ×ℝ ↦ (q.1,(q.2 : AddCircle (2*Real.pi)))) :=
    continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd)
  exact h.comp_tendsto (hc.tendsto p)


theorem filledPeriodizedHomogeneousSeed_conormal_of_separation {d δ R S k : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (base : ℝ×ℝ) (θ : AddCircle (2*Real.pi))
    (hsep : 2<filledDoublingScale d t0.val*
      dist ((filledPhysicalRadialCurve k base θ S).1,
        ((filledPhysicalRadialCurve k base θ S).2 : AddCircle (2*Real.pi)))
        (t0.val,(θ0 : AddCircle (2*Real.pi)))) :
    filledPhysicalCutScaledConormalTrace d k base θ S
      (filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U)=
      -filledPhysicalCutScaledConormalTrace d k base θ S
        (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) := by
  have hz := (filledPhysicalPeriodizedSeed_eventually_zero_of_separation (R := R) hd0 hd t0 θ0 f _ hsep).comp_tendsto
    ((contDiff_filledPhysicalRadialCurve k base θ).continuous.tendsto S)
  have he : (fun r ↦ filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U
      (filledPhysicalRadialCurve k base θ r)) =ᶠ[nhds S]
      (fun r ↦ -filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (filledPhysicalRadialCurve k base θ r)) := by
    filter_upwards [hz] with r hr
    change filledPhysicalPeriodizedSeed t0 θ0 R f (filledPhysicalRadialCurve k base θ r)=0 at hr
    change filledPhysicalPeriodizedSeed t0 θ0 R f (filledPhysicalRadialCurve k base θ r)-
      filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (filledPhysicalRadialCurve k base θ r)=_
    rw [hr,zero_sub]
  unfold filledPhysicalCutScaledConormalTrace
  rw [he.derivWithin_eq_of_nhds,derivWithin.fun_neg]
  ring

end Steklov.Realization.Analytic
