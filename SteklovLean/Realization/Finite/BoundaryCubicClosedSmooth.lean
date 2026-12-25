module

public import SteklovLean.Realization.Finite.BoundaryCosineCubicJoint
public import SteklovLean.Realization.Finite.BoundaryCubicFifthJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- A smooth extension of the true open-side gradient promotes a function
 continuous up to the half-plane to genuine within-smoothness on every
 open region on which that extension is smooth. -/
theorem nativeHalfPlane_contDiffOn_of_open_gradient
    {F : ℝ × ℝ → ℝ} {G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hF : ContinuousOn F {q | 0 ≤ q.1})
    (hG : ContDiffOn ℝ ∞ G ({q | 0 ≤ q.1} ∩ V))
    (hder : ∀ q : ℝ × ℝ, 0 < q.1 → HasFDerivAt F (G q) q) :
    ContDiffOn ℝ ∞ F ({q | 0 ≤ q.1} ∩ V) := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let S := H ∩ V
  have hUH : U ⊆ H := fun q h => (show 0 < q.1 from h).le
  have hcl : closure U = H := nativeOpenHalfPlane_closure
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hUconv : Convex ℝ U := by
    have he : U = (Ioi (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 < q.1) ↔ (0 < q.1 ∧ True)
      simp
    rw [he]
    exact (convex_Ioi _).prod convex_univ
  have huniq : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hwithin (p : ℝ × ℝ) (hp : p ∈ S) : HasFDerivWithinAt F (G p) H p := by
    have hdiff : DifferentiableOn ℝ F U := by
      intro q hq
      exact (hder q hq).differentiableAt.differentiableWithinAt
    have he : fderiv ℝ F =ᶠ[𝓝[U] p] G := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hder q hq).fderiv
    have hlim : Tendsto (fun q => fderiv ℝ F q) (𝓝[U] p) (𝓝 (G p)) := by
      have hv : V ∈ 𝓝[U] p := nhdsWithin_le_nhds (hV.mem_nhds hp.2)
      have hfilter : 𝓝[U] p ≤ 𝓝[S] p := nhdsWithin_le_iff.mpr (by
        filter_upwards [self_mem_nhdsWithin, hv] with q hq hqv
        exact ⟨hUH hq,hqv⟩)
      exact ((hG.continuousOn p hp).tendsto.mono_left hfilter).congr' he.symm
    have hfcont : ∀ q ∈ closure U, ContinuousWithinAt F U q := by
      intro q hq
      rw [hcl] at hq
      exact (hF q hq).mono hUH
    have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hUconv hUopen hfcont hlim
    simpa [hcl] using hh
  apply contDiffOn_infty.mpr
  intro n
  cases n with
  | zero => exact contDiffOn_zero.mpr (hF.mono (inter_subset_left))
  | succ n =>
    rw [show ((n+1:ℕ):ℕ∞ω) = (n:ℕ∞ω)+1 by simp,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (huniq.inter hV)]
    refine ⟨by simp, G, ?_, ?_⟩
    · exact hG.of_le (by simp)
    · intro p hp
      exact (hwithin p hp).mono inter_subset_left

/-- The sine series is continuous all the way to the native edge. -/
theorem boundaryDampedCubicAngular_continuousOn_closed :
    ContinuousOn (fun q : ℝ × ℝ => boundaryDampedCubicAngular q.1 q.2) {q | 0 ≤ q.1} := by
  have hu : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  unfold boundaryDampedCubicAngular
  refine continuousOn_tsum (u := fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) ?_ hu ?_
  · intro k
    have hc : Continuous (fun q : ℝ × ℝ => -Real.exp (-(((k+1:ℕ):ℝ))*q.1) *
      Real.sin (((k+1:ℕ):ℝ)*q.2) / (((k+1:ℕ):ℝ)^2)) := by fun_prop
    exact hc.continuousOn
  · intro k q hq
    exact boundaryDampedCubicAngular_mode_bound hq q.2 k

/-- The actual square series, cubic sine derivative, and cubic principal
 series are genuinely smooth within the closed half-plane throughout the
 open preimage of the logarithm slit plane. -/
theorem boundaryDampedCubic_principal_closed_contDiffOn :
    let S : Set (ℝ × ℝ) := {q | 0 ≤ q.1} ∩ dampedComplexPhase ⁻¹' Complex.slitPlane
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2) S ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedCubicAngular q.1 q.2) S ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2) S := by
  dsimp only
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let S := H ∩ V
  let P : ℝ × ℝ → ℂ := fun q => Complex.log (dampedComplexPhase q)
  let SQ : ℝ × ℝ → ℝ := fun q => boundaryDampedSquareSeries q.1 q.2
  let AN : ℝ × ℝ → ℝ := fun q => boundaryDampedCubicAngular q.1 q.2
  let Gs : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
    (P q).re • ContinuousLinearMap.fst ℝ ℝ ℝ + (P q).im • ContinuousLinearMap.snd ℝ ℝ ℝ
  let Ga : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
    -(P q).im • ContinuousLinearMap.fst ℝ ℝ ℝ + (P q).re • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hP : ContDiffOn ℝ ∞ P V := by
    intro q hq
    have hh := ((Complex.contDiffAt_log hq : ContDiffAt ℂ ∞ Complex.log _).restrict_scalars ℝ).comp q
      dampedComplexPhase_contDiff.contDiffAt
    exact hh.contDiffWithinAt
  have hre : ContDiffOn ℝ ∞ (fun q => (P q).re) S := by
    intro q hq
    exact (Complex.reCLM.contDiff.contDiffAt.comp q
      ((hP q hq.2).contDiffAt (hV.mem_nhds hq.2))).contDiffWithinAt
  have him : ContDiffOn ℝ ∞ (fun q => (P q).im) S := by
    intro q hq
    exact (Complex.imCLM.contDiff.contDiffAt.comp q
      ((hP q hq.2).contDiffAt (hV.mem_nhds hq.2))).contDiffWithinAt
  have hGs : ContDiffOn ℝ ∞ Gs S :=
    (hre.smul contDiffOn_const).add (him.smul contDiffOn_const)
  have hGa : ContDiffOn ℝ ∞ Ga S :=
    (him.neg.smul contDiffOn_const).add (hre.smul contDiffOn_const)
  have hs : ContDiffOn ℝ ∞ SQ S := by
    have hcont : ContinuousOn SQ H := by
      intro q hq
      exact boundaryDampedSquareSeries_continuousWithinAt hq
    apply nativeHalfPlane_contDiffOn_of_open_gradient hV hcont hGs
    intro q hq
    have hh := boundaryDampedSquareSeries_joint_hasFDerivAt hq (φ := q.2)
    convert hh using 1
    simp [Gs,P,dampedComplexPhase,dampedLogKernel,Complex.log_re,Complex.log_im]
  have ha : ContDiffOn ℝ ∞ AN S := by
    apply nativeHalfPlane_contDiffOn_of_open_gradient hV boundaryDampedCubicAngular_continuousOn_closed hGa
    intro q hq
    have hh := boundaryDampedCubicAngular_joint_hasFDerivAt hq
    convert hh using 1
    simp [Ga,P,dampedComplexPhase,dampedLogKernel,Complex.log_re,Complex.log_im]
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2) S := by
    let G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
      -SQ q • ContinuousLinearMap.fst ℝ ℝ ℝ + AN q • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hG : ContDiffOn ℝ ∞ G S := (hs.neg.smul contDiffOn_const).add (ha.smul contDiffOn_const)
    have hcont : ContinuousOn (fun q : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 q.1 q.2) H := by
      intro q hq
      exact boundaryDampedCosinePowerSeries_continuousWithinAt (p := 3) (by norm_num) hq
    apply nativeHalfPlane_contDiffOn_of_open_gradient hV hcont hG
    intro q hq
    exact boundaryDampedCosinePowerSeries_three_joint_hasFDerivAt hq
  exact ⟨hs,ha,hc⟩

/-- Near the pole, the actual logarithmic phase stays in the slit plane
 at every nonzero point of the closed native half-plane. -/
theorem dampedComplexPhase_punctured_closed_mem_slitPlane {q : ℝ × ℝ}
    (hqsmall : ‖q‖ ≤ 1/4) (hside : 0 ≤ q.1) (hne : q ≠ 0) :
    dampedComplexPhase q ∈ Complex.slitPlane := by
  let a : ℂ := (Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)
  have ha : ‖a‖ ≤ 1 := by
    dsimp [a]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_ofReal_mul_I,mul_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hside)
  have hreal : 0 ≤ (dampedComplexPhase q).re := by
    change 0 ≤ (1-a).re
    simp only [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm a]
  have hnonzero : dampedComplexPhase q ≠ 0 := by
    intro he
    have hl := dampedPhase_norm_lower hqsmall
    have hp : 0 < ‖q‖ := norm_pos_iff.mpr hne
    change ‖q‖ ≤ 2*‖dampedComplexPhase q‖ at hl
    rw [he,norm_zero,mul_zero] at hl
    linarith
  rw [Complex.mem_slitPlane_iff]
  rcases lt_or_eq_of_le hreal with hp | hz
  · exact Or.inl hp
  · right
    intro hi
    apply hnonzero
    apply Complex.ext
    · simpa using hz.symm
    · simpa using hi

/-- The literal cubic principal series has all genuine within derivatives
 at every nearby nonzero point, including both boundary rays. -/
theorem boundaryDampedCosinePowerSeries_three_punctured_closed_contDiffWithin :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ContDiffWithinAt ℝ ∞ (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 x.1 x.2)
        {x : ℝ × ℝ | 0 ≤ x.1} q := by
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hc := boundaryDampedCubic_principal_closed_contDiffOn.2.2
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1/4)] with q hq hne hside
  have hsmall : ‖q‖ ≤ 1/4 := by
    have hh : ‖q‖ < 1/4 := by simpa [Metric.mem_ball,dist_zero_right] using hq
    exact hh.le
  have hqV : q ∈ V := dampedComplexPhase_punctured_closed_mem_slitPlane hsmall hside hne
  have hh := hc q ⟨hside,hqV⟩
  rwa [contDiffWithinAt_inter (hV.mem_nhds hqV)] at hh


end SteklovLean.Realization.Finite
