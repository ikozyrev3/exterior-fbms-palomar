module

public import SteklovLean.Realization.Finite.StackingHeightBlock

@[expose] public section

noncomputable section
open scoped ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual removable exponential divided difference, not a prescribed
Taylor model or an assumed smooth extension. -/
def stackingExpSlope (z : ℝ) : ℝ := dslope Real.exp 0 z

theorem stackingExpSlope_zero : stackingExpSlope 0=1 := by
  simp [stackingExpSlope,dslope_same,Real.deriv_exp]

theorem stackingExpSlope_mul (z : ℝ) : z*stackingExpSlope z=Real.exp z-1 := by
  simpa only [stackingExpSlope,sub_zero,Real.exp_zero,smul_eq_mul] using sub_smul_dslope Real.exp 0 z

theorem stackingExpSlope_analyticAt_zero : AnalyticAt ℝ stackingExpSlope 0 := by
  obtain ⟨p,hp⟩ := (analyticAt_rexp : AnalyticAt ℝ Real.exp 0)
  exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩

@[fun_prop] theorem stackingExpSlope_contDiff : ContDiff ℝ ∞ stackingExpSlope := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    exact stackingExpSlope_analyticAt_zero.contDiffAt
  · have hh : stackingExpSlope =ᶠ[nhds z] (fun x : ℝ => (Real.exp x-1)/x) := by
      filter_upwards [eventually_ne_nhds hz] with x hx
      simp only [stackingExpSlope,dslope_of_ne Real.exp hx,slope_def_field,Real.exp_zero,sub_zero]
    have hf : ContDiffAt ℝ ∞ (fun x : ℝ => (Real.exp x-1)/x) z :=
      (Real.contDiff_exp.contDiffAt.sub contDiffAt_const).div contDiffAt_id hz
    exact hf.congr_of_eventuallyEq hh

/-- Smooth original s(exp(xi/s)-1) written in d=1/s coordinates. -/
def stackingExpIncrement (p : ℝ × ℝ) : ℝ := p.2*stackingExpSlope (p.1*p.2)

theorem stackingExpIncrement_zero (xi : ℝ) : stackingExpIncrement (0,xi)=xi := by
  simp [stackingExpIncrement,stackingExpSlope_zero]

@[fun_prop] theorem stackingExpIncrement_contDiff : ContDiff ℝ ∞ stackingExpIncrement := by
  unfold stackingExpIncrement
  exact contDiff_snd.mul (stackingExpSlope_contDiff.comp (contDiff_fst.mul contDiff_snd))

theorem stackingExpIncrement_mul (d xi : ℝ) :
    d*stackingExpIncrement (d,xi)=Real.exp (d*xi)-1 := by
  dsimp only [stackingExpIncrement]
  rw [← mul_assoc,stackingExpSlope_mul]

theorem stackingExpIncrement_eq_div {d : ℝ} (hd : d ≠ 0) (xi : ℝ) :
    stackingExpIncrement (d,xi)=(Real.exp (d*xi)-1)/d := by
  apply (eq_div_iff hd).mpr
  rw [mul_comm,stackingExpIncrement_mul]

/-- EXACT equality with the original finite-s expression, for every
nonzero s and every xi, including xi=0. -/
theorem stackingExpIncrement_eq_original {s : ℝ} (hs : s ≠ 0) (xi : ℝ) :
    stackingExpIncrement (1/s,xi)=s*(Real.exp (xi/s)-1) := by
  rw [stackingExpIncrement_eq_div (one_div_ne_zero hs)]
  simp only [div_eq_mul_inv,one_mul,inv_inv]
  ring_nf

/-- Exact ORIGINAL physical logarithmic term at c=4/5, tau=exp(-s),
with a=tau*rho*exp(xi/s). No logarithmic asymptotic is assumed. -/
theorem stackingWaistLog_eq (s rho xi : ℝ) (hrho : rho ≠ 0) :
    Real.log (2*(4/5:ℝ)/(Real.exp (-s)*rho*Real.exp (xi/s))) =
      s+Real.log (2*(4/5:ℝ)/rho)-xi/s := by
  have hc : 2*(4/5:ℝ) ≠ 0 := by norm_num
  rw [Real.log_div hc (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hrho) (Real.exp_ne_zero _)),
    Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) hrho) (Real.exp_ne_zero _),
    Real.log_mul (Real.exp_ne_zero _) hrho,Real.log_exp,Real.log_exp,
    Real.log_div hc hrho]
  ring

/-- Smooth scalar form of the actual normalized height row. The R input
will be the ACTUAL normalized regular kernel value, not an assumed limit. -/
def stackingHeightScalarExtension (d h xi R L : ℝ) : ℝ :=
  h-stackingExpIncrement (d,xi)+R-Real.exp (d*xi)*(L-d*xi)

theorem stackingHeightScalarExtension_zero (h xi R L : ℝ) :
    stackingHeightScalarExtension 0 h xi R L=h-xi+R-L := by
  simp [stackingHeightScalarExtension,stackingExpIncrement_zero]

@[fun_prop] theorem stackingHeightScalarExtension_contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      stackingHeightScalarExtension p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold stackingHeightScalarExtension
  fun_prop

/-- Exact normalization of the ORIGINAL finite-s geometric height
residual into the smooth scalar extension. The regular-kernel input is
its actual field value with the original exponential waists. No singular
limit or radial-height coordinate assumption is hidden in this identity. -/
theorem stackingHeightResidual_eq_scalarExtension (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (rho : ℕ → ℝ)
    (xi : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (s : ℝ) (hs : s ≠ 0) (i : ℕ) (j : Fin (n i))
    (hi : 0 < i ∧ i < ell) (hrho : rho i ≠ 0) :
    stackingHeightResidual ell n angle
        (fun r k => Real.exp (-s)*(rho r*Real.exp (xi r k/s))) alpha i j /
        (Real.exp (-s)*rho i) =
      stackingHeightScalarExtension (1/s)
        (stackingHalfGapHeight alpha i/(Real.exp (-s)*rho i)-s) (xi i j)
        (stackingHeightKernelValue ell n angle (fun r k => rho r*Real.exp (xi r k/s)) i j/rho i)
        (Real.log (2*(4/5:ℝ)/rho i)) := by
  rw [stackingHeightResidual_eq_scaled_kernelValue ell n angle
    (fun r k => rho r*Real.exp (xi r k/s)) alpha (Real.exp (-s)) i j hi]
  have hlog : Real.log (2*(4/5:ℝ)/(Real.exp (-s)*(rho i*Real.exp (xi i j/s)))) =
      s+Real.log (2*(4/5:ℝ)/rho i)-xi i j/s := by
    simpa only [mul_assoc] using stackingWaistLog_eq s (rho i) (xi i j) hrho
  rw [hlog]
  unfold stackingHeightScalarExtension
  rw [stackingExpIncrement_eq_original hs]
  have hex : (1/s)*(xi i j)=xi i j/s := by ring
  rw [hex]
  field_simp [Real.exp_ne_zero (-s),hrho] <;> ring


/-- Actual geometric height continuation in d=1/s: R is computed from the
original native regular fields with their original exponential waists. -/
def stackingHeightExtension (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (rho : ℕ → ℝ)
    (xi : (i : ℕ) → Fin (n i) → ℝ) (i : ℕ) (j : Fin (n i)) (d h : ℝ) : ℝ :=
  stackingHeightScalarExtension d h (xi i j)
    (stackingHeightKernelValue ell n angle (fun r k => rho r*Real.exp (d*xi r k)) i j/rho i)
    (Real.log (2*(4/5:ℝ)/rho i))

/-- EXACT original article limiting affine height row at d=0, with its
geometric C still the actual native regular-kernel combination. -/
theorem stackingHeightExtension_zero (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (rho : ℕ → ℝ)
    (xi : (i : ℕ) → Fin (n i) → ℝ) (i : ℕ) (j : Fin (n i)) (h : ℝ) :
    stackingHeightExtension ell n angle rho xi i j 0 h =
      h-xi i j+stackingHeightKernelValue ell n angle (fun r _ => rho r) i j/rho i-
        Real.log (2*(4/5:ℝ)/rho i) := by
  simp [stackingHeightExtension,stackingHeightScalarExtension_zero]


/-- Exact identity with the ORIGINAL geometric residual for every nonzero
finite s. Thus the continuation agrees with the actual unscaled fields,
not just a limiting formula chosen to have the desired derivative. -/
theorem stackingHeightResidual_eq_heightExtension (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle) (rho : ℕ → ℝ)
    (xi : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (s : ℝ) (hs : s ≠ 0) (i : ℕ) (j : Fin (n i))
    (hi : 0 < i ∧ i < ell) (hrho : rho i ≠ 0) :
    stackingHeightResidual ell n angle
        (fun r k => Real.exp (-s)*(rho r*Real.exp (xi r k/s))) alpha i j /
        (Real.exp (-s)*rho i) =
      stackingHeightExtension ell n angle rho xi i j (1/s)
        (stackingHalfGapHeight alpha i/(Real.exp (-s)*rho i)-s) := by
  rw [stackingHeightResidual_eq_scalarExtension ell n angle rho xi alpha s hs i j hi hrho]
  have he : (fun r k => rho r*Real.exp (xi r k/s)) =
      (fun r k => rho r*Real.exp ((1/s)*xi r k)) := by
    funext r k
    congr 2
    ring
  unfold stackingHeightExtension
  rw [he]

end SteklovLean.Realization.Finite


