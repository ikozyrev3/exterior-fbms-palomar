module

public import SteklovLean.MazetMendesSecondDerivatives

@[expose] public section

noncomputable section
open scoped ContDiff
namespace SteklovLean.MazetMendesDifferential
open MazetMendesProfiles MazetMendesParametrization MazetMendesSecondDerivatives

theorem fderiv_position_apply (α : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ position α q.1 q.2) p v =
      v.1 • timeVector α p.1 p.2 + v.2 • angleVector α p.1 p.2 := by
  let f := fun q : ℝ × ℝ ↦ position α q.1 q.2
  have hf : DifferentiableAt ℝ f p := (smooth_position α).contDiffAt.differentiableAt (by simp)
  have htime : fderiv ℝ f p (1,0) = timeVector α p.1 p.2 := by
    have hslice : HasDerivAt (fun t : ℝ ↦ (t,p.2)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h := hf.hasFDerivAt.comp_hasDerivAt p.1 hslice
    exact h.deriv.symm.trans (time_derivative α p.1 p.2).deriv
  have hangle : fderiv ℝ f p (0,1) = angleVector α p.1 p.2 := by
    have hslice : HasDerivAt (fun θ : ℝ ↦ (p.1,θ)) (0,1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := hf.hasFDerivAt.comp_hasDerivAt p.2 hslice
    exact h.deriv.symm.trans (angle_derivative α p.1 p.2).deriv
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  change fderiv ℝ f p v = _
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, htime, hangle]


theorem inner_fderiv (α : ℝ) (p v w : ℝ × ℝ) :
    inner ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ position α q.1 q.2) p v)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ position α q.1 q.2) p w) =
      radius α p.1 ^ 2 * (v.1*w.1 + v.2*w.2) := by
  rw [fderiv_position_apply,fderiv_position_apply]
  have hc : inner ℝ (angleVector α p.1 p.2) (timeVector α p.1 p.2) = 0 := by
    rw [real_inner_comm,orthogonal]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    time_metric,angle_metric,orthogonal,hc]
  ring

theorem differential_injective {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi/2)
    (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ ↦ position α q.1 q.2) p) := by
  intro x y hxy
  let v := x-y
  have hv : fderiv ℝ (fun q : ℝ × ℝ ↦ position α q.1 q.2) p v = 0 := by
    simp only [v,map_sub,hxy,sub_self]
  apply sub_eq_zero.mp
  have he := inner_fderiv α p v v
  rw [hv,inner_zero_left] at he
  have hr : radius α p.1 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (radius_pos hα hα1 hp))
  have hz : v.1*v.1 + v.2*v.2 = 0 := (mul_eq_zero.mp he.symm).resolve_left hr
  have h0 : v.1 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have h1 : v.2 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  exact Prod.ext h0 h1

end SteklovLean.MazetMendesDifferential


