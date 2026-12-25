module

public import SteklovLean.Realization.Finite.CylinderJacobiTests

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StripJacobi

abbrev Plane := ℝ × ℝ

theorem compactTest_mul_integrable {a ψ : Plane → ℝ} {s : Set Plane}
    (ha : ContinuousOn a s) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ s) : Integrable (fun z ↦ a z * ψ z) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (show Function.support (fun z ↦ a z * ψ z) ⊆ tsupport ψ from
      fun z hz ↦ subset_tsupport ψ (by
        intro he
        exact hz (by simp [he])))).mp
  exact (ha.mono hsupp |>.mul hψ.continuousOn).integrableOn_compact hc

/-- Local smoothness of the coefficient suffices: no extension of the
coefficient across the excluded disk is differentiated. -/
theorem compactTest_integrationByParts {a ψ : Plane → ℝ} {s : Set Plane}
    (hs : IsOpen s) (ha : ContDiffOn ℝ ∞ a s) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ s) (v : Plane) :
    (∫ z, a z * fderiv ℝ ψ z v) = -(∫ z, fderiv ℝ a z v * ψ z) := by
  have hda : ContinuousOn (fun z ↦ fderiv ℝ a z v) s :=
    ((ha.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hdψ : Continuous (fun z ↦ fderiv ℝ ψ z v) :=
    ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hdc : HasCompactSupport (fun z ↦ fderiv ℝ ψ z v) := hc.fderiv_apply ℝ v
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (compactTest_mul_integrable hda hψ.continuous hc hsupp)
    (compactTest_mul_integrable ha.continuousOn hdψ hdc
      ((tsupport_fderiv_apply_subset ℝ v).trans hsupp))
    (compactTest_mul_integrable ha.continuousOn hψ.continuous hc hsupp)
  · intro z hz
    exact (ha.contDiffAt (hs.mem_nhds (hsupp hz))).differentiableAt (by simp)
  · intro z _
    exact hψ.differentiable (by simp) z

variable {s : Set Plane} {u ψ : Plane → ℝ}

def second (v : Plane) (u : Plane → ℝ) (x : Plane) :=
  fderiv ℝ (fun y => fderiv ℝ u y v) x v

def op (u : Plane → ℝ) (x : Plane) :=
  second (1,0) u x + second (0,1) u x + (2 / Real.cosh x.1 ^ 2)*u x

theorem second_smooth (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (v : Plane) :
    ContDiffOn ℝ ∞ (second v u) s := by
  have h := (hu.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))
  exact (h.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem second_pair (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ s) (v : Plane) :
    (∫ x, u x * second v ψ x) = ∫ x, second v u x * ψ x := by
  have h := compactTest_integrationByParts hs hu
    ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v)))
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans ht) v
  have h' := compactTest_integrationByParts hs
    ((hu.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v)))
    hψ hc ht v
  rw [h',neg_neg] at h
  exact h

theorem second_support (v : Plane) (ψ : Plane → ℝ) :
    tsupport (second v ψ) ⊆ tsupport ψ :=
  (tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v)

theorem op_pair (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ s) :
    (∫ x, u x * op ψ x) = ∫ x, ψ x • op u x := by
  have h1 (v : Plane) : Integrable (fun x => u x * second v ψ x) :=
    compactTest_mul_integrable hu.continuousOn
      (continuousOn_univ.mp (second_smooth isOpen_univ hψ.contDiffOn v).continuousOn)
      ((hc.fderiv_apply ℝ v).fderiv_apply ℝ v) ((second_support v ψ).trans ht)
  have h2 (v : Plane) : Integrable (fun x => second v u x * ψ x) :=
    compactTest_mul_integrable (second_smooth hs hu v).continuousOn hψ.continuous hc ht
  have hp : Continuous (fun x : Plane => 2 / Real.cosh x.1 ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero _ (Real.cosh_pos _).ne')
  have h3 := compactTest_mul_integrable (hp.continuousOn.mul hu.continuousOn) hψ.continuous hc ht
  have h4 : (fun x => u x * op ψ x) = fun x =>
      (u x * second (1,0) ψ x + u x * second (0,1) ψ x) +
      (2/Real.cosh x.1^2*u x)*ψ x := by funext x; unfold op; ring
  have h5 : (fun x => ψ x • op u x) = fun x =>
      (second (1,0) u x * ψ x + second (0,1) u x * ψ x) +
      (2/Real.cosh x.1^2*u x)*ψ x := by funext x; unfold op; rw [smul_eq_mul]; ring
  have i1 : Integrable (fun x => u x * second (1,0) ψ x + u x * second (0,1) ψ x) := (h1 (1,0)).add (h1 (0,1))
  have i2 : Integrable (fun x => second (1,0) u x * ψ x + second (0,1) u x * ψ x) := (h2 (1,0)).add (h2 (0,1))
  simp only [Pi.mul_apply] at h3
  rw [h4,h5,integral_add i1 h3,integral_add i2 h3,
    integral_add (h1 _) (h1 _),integral_add (h2 _) (h2 _),
    second_pair hs hu hψ hc ht,second_pair hs hu hψ hc ht]

theorem strong (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    (hw : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s →
      (∫ x, u x * op ψ x) = 0) : EqOn (op u) (fun _ => 0) s := by
  have hp : Continuous (fun x : Plane => 2 / Real.cosh x.1 ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero _ (Real.cosh_pos _).ne')
  have hc : ContinuousOn (op u) s :=
    ((second_smooth hs hu _).continuousOn.add (second_smooth hs hu _).continuousOn).add
      (hp.continuousOn.mul hu.continuousOn)
  have he : ∀ᵐ x ∂volume, x ∈ s → op u x = 0 := by
    apply hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn hs.measurableSet)
    intro ψ hψ hK ht
    rw [← op_pair hs hu hψ hK ht,hw ψ hψ hK ht]
  apply Measure.eqOn_of_ae_eq ((ae_restrict_iff' hs.measurableSet).mpr he) hc continuousOn_const
  rw [hs.interior_eq]
  exact subset_closure

theorem op_eq (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) {t θ : ℝ} (hx : (t,θ) ∈ s) :
    op u (t,θ) = cylinderJacobi (fun x y => u (x,y)) t θ := by
  have hd (x : Plane) (h : x ∈ s) :=
    (hu.contDiffAt (hs.mem_nhds h)).differentiableAt (by simp)
  have hD (v : Plane) := (((hu.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := v))).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have ht (x : ℝ) := (hasDerivAt_id' x).prodMk (hasDerivAt_const x θ)
  have ha (y : ℝ) := (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  have h1 : deriv (fun x => u (x,θ)) =ᶠ[𝓝 t] fun x => fderiv ℝ u (x,θ) (1,0) := by
    filter_upwards [(ht t).continuousAt (hs.mem_nhds hx)] with x h
    exact ((hd _ h).hasFDerivAt.comp_hasDerivAt x (ht x)).deriv
  have h2 : deriv (fun y => u (t,y)) =ᶠ[𝓝 θ] fun y => fderiv ℝ u (t,y) (0,1) := by
    filter_upwards [(ha θ).continuousAt (hs.mem_nhds hx)] with y h
    exact ((hd _ h).hasFDerivAt.comp_hasDerivAt y (ha y)).deriv
  unfold cylinderJacobi op
  rw [h1.deriv_eq,h2.deriv_eq]
  exact congrArg (fun a => a + (2 / Real.cosh t ^ 2)*u (t,θ))
    (congrArg₂ (· + ·) ((hD (1,0)).hasFDerivAt.comp_hasDerivAt t (ht t)).deriv.symm
      ((hD (0,1)).hasFDerivAt.comp_hasDerivAt θ (ha θ)).deriv.symm)

theorem cylinder_strong (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s)
    (hw : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s →
      (∫ x : Plane, u x * cylinderJacobi (fun t θ => ψ (t,θ)) x.1 x.2) = 0)
    {t θ : ℝ} (hx : (t,θ) ∈ s) :
    cylinderJacobi (fun x y => u (x,y)) t θ = 0 := by
  rw [← op_eq hs hu hx]
  refine strong hs hu ?_ hx
  intro ψ hψ hK ht
  have he (x : Plane) : op ψ x = cylinderJacobi (fun t θ => ψ (t,θ)) x.1 x.2 :=
    op_eq isOpen_univ hψ.contDiffOn (mem_univ _)
  simp_rw [he]
  exact hw ψ hψ hK ht


