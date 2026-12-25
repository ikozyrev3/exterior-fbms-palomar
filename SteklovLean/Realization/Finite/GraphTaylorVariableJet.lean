module

public import SteklovLean.Realization.Finite.GraphTaylorShift
public import SteklovLean.Realization.Finite.VariableShiftBounds

@[expose] public section

/-! Derivatives of the base Taylor remainder under the true graph shift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate the actual variable-shift Taylor remainder. -/
theorem graphTaylorRemainder_variable_hasFDerivAt
    (f : E → F) (d : E → E) (x : E)
    (hf : ContDiffAt ℝ 2 f x) (hfd : DifferentiableAt ℝ f (x+d x))
    (hd : DifferentiableAt ℝ d x) :
    HasFDerivAt (fun z => graphTaylorRemainder f z (d z))
      ((fderiv ℝ f (x+d x) - fderiv ℝ f x -
          (fderiv ℝ (fderiv ℝ f) x).flip (d x)) +
        (fderiv ℝ f (x+d x)-fderiv ℝ f x).comp (fderiv ℝ d x)) x := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) x).add hd.hasFDerivAt
  have h1 : HasFDerivAt (fun z => f (z+d z))
      ((fderiv ℝ f (x+d x)).comp (ContinuousLinearMap.id ℝ E + fderiv ℝ d x)) x :=
    hfd.hasFDerivAt.comp x hp
  have h2 := ((hf.fderiv_right (show (1 : WithTop ℕ∞)+1 ≤ 2 by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply hd.hasFDerivAt
  have h := (h1.sub (hf.differentiableAt (by norm_num)).hasFDerivAt).sub h2
  have he : (fun z => graphTaylorRemainder f z (d z)) =
      (((fun z => f (z+d z)) - f) - fun z => (fderiv ℝ f z) (d z)) := rfl
  rw [he]
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    map_add]
  have hs := (hf.isSymmSndFDerivAt (by simp)).eq v (d x)
  rw [hs]
  abel

/-- The derivative of the variable Taylor remainder separates into the
fixed-shift quadratic remainder and a product involving the shift derivative. -/
theorem graphTaylorRemainder_variable_fderiv_bound
    {T : Set E} (hT : Convex ℝ T) (ho : IsOpen T)
    (f : E → F) (d : E → E) (hf : ContDiffOn ℝ 2 f T)
    {K H : ℝ} (_hK : 0 ≤ K) (hH : 0 ≤ H)
    (hk : ∀ x ∈ T, ∀ y ∈ T, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ K*‖x-y‖)
    (hh : ∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤ H*‖x-y‖)
    (x : E) (hx : x ∈ T) (hxd : x+d x ∈ T) (hd : DifferentiableAt ℝ d x) :
    ‖fderiv ℝ (fun z => graphTaylorRemainder f z (d z)) x‖ ≤
      H*‖d x‖^2 + K*‖d x‖*‖fderiv ℝ d x‖ := by
  have hf' := hf.contDiffAt (ho.mem_nhds hx)
  have hfxd := (hf.contDiffAt (ho.mem_nhds hxd)).differentiableAt (by norm_num)
  have he := (graphTaylorRemainder_variable_hasFDerivAt f d x hf' hfxd hd).fderiv
  rw [he]
  have hs : (fderiv ℝ (fderiv ℝ f) x).flip (d x) =
      (fderiv ℝ (fderiv ℝ f) x) (d x) := by
    ext v
    exact (hf'.isSymmSndFDerivAt (by simp)).eq v (d x)
  rw [hs]
  have hD (z) (hz : z ∈ T) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen ho (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).contDiffAt
      (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hrem := convex_taylor_remainder_bound hT (fderiv ℝ f) hD hH hh hx hxd
  have hrem' : ‖fderiv ℝ f (x+d x) - fderiv ℝ f x -
      (fderiv ℝ (fderiv ℝ f) x) (d x)‖ ≤ H*‖d x‖^2 := by
    simpa only [add_sub_cancel_left] using hrem
  have hdiff := hk (x+d x) hxd x hx
  rw [add_sub_cancel_left] at hdiff
  exact (norm_add_le _ _).trans (add_le_add hrem'
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))))


section
variable (E F)
local instance localInstance_d638b9ac_1 : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance localInstance_d638b9ac_2 : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance localInstance_d638b9ac_3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance localInstance_d638b9ac_4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
variable {E F}


end

end SteklovLean.Realization.Finite


