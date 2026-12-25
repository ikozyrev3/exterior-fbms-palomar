module

public import SteklovLean.Realization.Finite.BoundarySquareAngularDerivative
public import SteklovLean.Realization.Finite.BoundarySquareHessian
public import SteklovLean.Realization.Finite.SourceGraphInteriorGeometry

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The actual damped square series has a joint C² germ at every positive
height, including all real angles. -/
theorem boundaryDampedSquareSeries_joint_contDiffAt_two {q : ℝ × ℝ} (hq : 0 < q.1) :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ => boundaryDampedSquareSeries x.1 x.2) q := by
  let P : ℝ × ℝ → ℂ := fun x => Complex.log (dampedComplexPhase x)
  let G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
    (P x).re • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (P x).im • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hp : ContDiffAt ℝ 1 P q := by
    exact ((Complex.contDiffAt_log (dampedComplexPhase_mem_slitPlane hq)).restrict_scalars ℝ).comp q
      (dampedComplexPhase_contDiff.contDiffAt.of_le (by simp))
  have hG : ContDiffAt ℝ 1 G q := by
    have hr := Complex.reCLM.contDiff.contDiffAt.comp q hp
    have hi := Complex.imCLM.contDiff.contDiffAt.comp q hp
    exact (hr.smul contDiffAt_const).add (hi.smul contDiffAt_const)
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
  refine ⟨G, ⟨{x : ℝ × ℝ | 0 < x.1},(isOpen_lt continuous_const continuous_fst).mem_nhds hq,?_⟩,hG⟩
  intro x hx
  have hh := boundaryDampedSquareSeries_joint_hasFDerivAt hx (φ := x.2)
  change HasFDerivAt (fun x : ℝ × ℝ => boundaryDampedSquareSeries x.1 x.2) _ x at hh
  convert hh using 1
  simp [G,P,dampedComplexPhase,dampedLogKernel,Complex.log_re,Complex.log_im]


/-- Matrix entries of the genuine second Fréchet derivative agree with the
ordinary radial, angular and mixed partial derivatives. -/
theorem joint_secondDerivative_entries {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F q) :
    let H := fderiv ℝ (fderiv ℝ F) q
    H (1,0) (1,0) = deriv (deriv (fun x => F (x,q.2))) q.1 ∧
    H (0,1) (0,1) = deriv (deriv (fun y => F (q.1,y))) q.2 ∧
    H (0,1) (1,0) = deriv (fun y => deriv (fun x => F (x,y)) q.1) q.2 ∧
    H (1,0) (0,1) = H (0,1) (1,0) := by
  dsimp only
  let R : ℝ × ℝ → ℝ := fun x => fderiv ℝ F x (1,0)
  let A : ℝ × ℝ → ℝ := fun x => fderiv ℝ F x (0,1)
  have hR : DifferentiableAt ℝ R q := by
    exact (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hA : DifferentiableAt ℝ A q := by
    exact (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hfirstR (x : ℝ × ℝ) (hx : DifferentiableAt ℝ F x) :
      deriv (fun s => F (s,x.2)) x.1 = R x := by
    have hh := hx.hasFDerivAt.comp_hasDerivAt x.1
      ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
    simpa only [Function.comp_def, id_eq, R, A] using hh.deriv
  have hfirstA (x : ℝ × ℝ) (hx : DifferentiableAt ℝ F x) :
      deriv (fun s => F (x.1,s)) x.2 = A x := by
    have hh := hx.hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
    simpa only [Function.comp_def, id_eq, R, A] using hh.deriv
  have hnear : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ F x := by
    filter_upwards [hF.eventually (by norm_num)] with x hx
    exact hx.differentiableAt (by norm_num)
  have hrr : deriv (deriv (fun x => F (x,q.2))) q.1 =
      fderiv ℝ R q (1,0) := by
    have he : deriv (fun x => F (x,q.2)) =ᶠ[𝓝 q.1] fun x => R (x,q.2) := by
      have hn := (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hnear
      filter_upwards [hn] with x hx
      exact hfirstR (x,q.2) hx
    rw [he.deriv_eq]
    have hh := hR.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    simpa only [Function.comp_def, id_eq, R, A] using hh.deriv
  have haa : deriv (deriv (fun y => F (q.1,y))) q.2 =
      fderiv ℝ A q (0,1) := by
    have he : deriv (fun y => F (q.1,y)) =ᶠ[𝓝 q.2] fun y => A (q.1,y) := by
      have hn := (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hnear
      filter_upwards [hn] with y hy
      exact hfirstA (q.1,y) hy
    rw [he.deriv_eq]
    have hh := hA.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    simpa only [Function.comp_def, id_eq, R, A] using hh.deriv
  have hra : deriv (fun y => deriv (fun x => F (x,y)) q.1) q.2 =
      fderiv ℝ R q (0,1) := by
    have he : (fun y => deriv (fun x => F (x,y)) q.1) =ᶠ[𝓝 q.2] fun y => R (q.1,y) := by
      have hn := (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hnear
      filter_upwards [hn] with y hy
      exact hfirstR (q.1,y) hy
    rw [he.deriv_eq]
    have hh := hR.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    simpa only [Function.comp_def, id_eq, R, A] using hh.deriv
  have hs := hF.isSymmSndFDerivAt (by norm_num)
  refine ⟨?_,?_,?_,hs (1,0) (0,1)⟩
  · rw [hrr,secondDerivative_slice_eq_at hF]
  · rw [haa,secondDerivative_slice_eq_at hF]
  · rw [hra,secondDerivative_slice_eq_at hF]


local instance localInstance_4b77b163_1 : NormedAddCommGroup ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup


end SteklovLean.Realization.Finite


