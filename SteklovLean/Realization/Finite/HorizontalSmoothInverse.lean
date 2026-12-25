module

public import SteklovLean.Realization.Finite.UniformHorizontalImages

@[expose] public section

/-! Smooth parameter-dependent inverse for the actual horizontal chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The implicit equation keeps both the marked parameter and the target
coordinate as independent parameters. -/
def horizontalInverseEquation {P E : Type*} [Sub E] (H : P × E → E)
    (z : (P × E) × E) : E := H (z.1.1,z.2) - z.1.2

theorem horizontalInverseEquation_contDiffAt
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : P × E → E} {p : P} {w q : E}
    (h : ContDiffAt ℝ ∞ H (p,q)) :
    ContDiffAt ℝ ∞ (horizontalInverseEquation H) ((p,w),q) := by
  unfold horizontalInverseEquation
  have hh : ContDiffAt ℝ ∞ (fun z : (P × E) × E => H (z.1.1,z.2)) ((p,w),q) :=
    h.comp ((p,w),q) (show ContDiffAt ℝ ∞
      (fun z : (P × E) × E => (z.1.1,z.2)) ((p,w),q) by fun_prop)
  exact hh.sub (show ContDiffAt ℝ ∞ (fun z : (P × E) × E => z.1.2) ((p,w),q) by fun_prop)

/-- The implicit equation's partial derivative in the unknown is exactly
the horizontal derivative of the original chart. -/
theorem horizontalInverseEquation_partial
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : P × E → E} {p : P} {w q : E}
    (h : ContDiffAt ℝ ∞ H (p,q)) :
    (fderiv ℝ (horizontalInverseEquation H) ((p,w),q)).comp
      (ContinuousLinearMap.inr ℝ (P × E) E) = horizontalPartialDerivative H (p,q) := by
  let f := horizontalInverseEquation H
  let g := fun x : E => ((p,w),x)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ (P × E) E) q := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) (x := q) (c := (p,w))).prodMk (hasFDerivAt_id q)
    have he : (ContinuousLinearMap.prod (0 : E →L[ℝ] (P × E))
        (ContinuousLinearMap.id ℝ E)) = ContinuousLinearMap.inr ℝ (P × E) E := by
      ext x <;> rfl
    simpa only [g, id_eq, he] using hh
  have hf : DifferentiableAt ℝ f ((p,w),q) :=
    (horizontalInverseEquation_contDiffAt (w := w) h).differentiableAt (by simp)
  have hc := (hf.hasFDerivAt.comp q hg).fderiv
  have he : f ∘ g = (fun x => H (p,x) - w) := rfl
  rw [he] at hc
  have hd : DifferentiableAt ℝ (fun x => H (p,x)) q :=
    (h.differentiableAt (by simp)).comp q
      ((differentiableAt_const p).prodMk differentiableAt_id)
  have hsub : fderiv ℝ (fun x => H (p,x) - w) q = horizontalPartialDerivative H (p,q) := by
    change fderiv ℝ ((fun x => H (p,x)) - (fun _ => w)) q = _
    rw [fderiv_sub hd (differentiableAt_const w)]
    simp only [fderiv_const_apply, sub_zero]
    rfl
  rw [hsub] at hc
  exact hc.symm

/-- Local smooth inverse with variable marked parameters and targets. -/
theorem horizontal_exists_smooth_inverse
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {H : P × E → E} {p : P} {q : E} {c : ℝ} (hc : 0 < c)
    (h : ContDiffAt ℝ ∞ H (p,q))
    (hd : horizontalPartialDerivative H (p,q) = c • ContinuousLinearMap.id ℝ E) :
    ∃ g : P × E → E,
      ContDiffAt ℝ ∞ g (p,H (p,q)) ∧ g (p,H (p,q)) = q ∧
      (∀ᶠ z in 𝓝 (p,H (p,q)), H (z.1,g z) = z.2) ∧
      (∀ᶠ v in 𝓝 ((p,H (p,q)),q), H (v.1.1,v.2) = v.1.2 ↔ g v.1 = v.2) := by
  let w := H (p,q)
  let f := horizontalInverseEquation H
  have hf : ContDiffAt ℝ ∞ f ((p,w),q) := horizontalInverseEquation_contDiffAt h
  let L := (LinearEquiv.smulOfNeZero ℝ E c hc.ne').toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] E) = c • ContinuousLinearMap.id ℝ E := by
    ext x
    simp [L, LinearEquiv.smulOfNeZero_apply]
  have hi : ((fderiv ℝ f ((p,w),q)).comp
      (ContinuousLinearMap.inr ℝ (P × E) E)).IsInvertible := by
    rw [horizontalInverseEquation_partial h, hd, ← hL]
    exact ⟨L, rfl⟩
  let g := hf.implicitFunction (by simp) hi
  have h0 : f ((p,w),q) = 0 := sub_self _
  refine ⟨g, hf.contDiffAt_implicitFunction (by simp) hi, ?_, ?_, ?_⟩
  · exact hf.implicitFunction_apply_self (by simp) hi
  · have he := hf.eventually_apply_implicitFunction (by simp) hi
    filter_upwards [he] with z hz
    change H (z.1,g z) - z.2 = f ((p,w),q) at hz
    rw [h0] at hz
    exact sub_eq_zero.mp hz
  · have he := hf.eventually_apply_eq_iff_implicitFunction (by simp) hi
    filter_upwards [he] with v hv
    change (H (v.1.1,v.2) - v.1.2 = f ((p,H (p,q)),q)) ↔ _ at hv
    rw [h0, sub_eq_zero] at hv
    exact hv

/-- The inverse of the literal marked annulus projection is jointly smooth
in the marked angle, annulus parameter and physical horizontal target. -/
theorem articleHorizontalProjection_exists_joint_smooth_inverse
    {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ,
      ContDiffAt ℝ ∞ g ((c,θ),0) ∧ g ((c,θ),0) = (Real.artanh c,θ) ∧
      ∀ᶠ z in 𝓝 ((c,θ),(0 : ℝ × ℝ)),
        articleJointHorizontalProjection (z.1,g z) = z.2 := by
  obtain ⟨g,hg,hg0,he,_⟩ := horizontal_exists_smooth_inverse
    (H := articleJointHorizontalProjection) (p := (c,θ)) (q := (Real.artanh c,θ))
    hc (articleJointHorizontalProjection_contDiffAt hc hc1)
    (articleJointHorizontalProjection_partial hc hc1)
  rw [articleJointHorizontalProjection_center hc hc1] at hg hg0 he
  exact ⟨g,hg,hg0,he⟩


end SteklovLean.Realization.Finite


