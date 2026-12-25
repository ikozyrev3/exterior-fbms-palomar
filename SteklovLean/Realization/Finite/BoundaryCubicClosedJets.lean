module

public import SteklovLean.Realization.Finite.BoundaryCubicClosedSmooth
public import SteklovLean.Realization.Finite.BoundaryCubicScaledHessian

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The actual cubic principal series is jointly smooth on the entire
 open native half-plane. -/
theorem boundaryDampedCosinePowerSeries_three_joint_contDiffAt_allOrders {q : ℝ × ℝ} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 x.1 x.2) q := by
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hsubset : U ⊆ {q | 0 ≤ q.1} ∩ dampedComplexPhase ⁻¹' Complex.slitPlane := by
    intro p hp
    exact ⟨(show 0 < p.1 from hp).le,dampedComplexPhase_mem_slitPlane hp⟩
  exact (boundaryDampedCubic_principal_closed_contDiffOn.2.2.mono hsubset).contDiffAt (hU.mem_nhds hq)

/-- Intrinsic inverse-distance estimates for all true derivatives of the
 cubic principal series of order at least three on the open native side. -/
theorem boundaryDampedCosinePowerSeries_three_native_higher_jets_bound (n : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 1 ≤ B ∧ ∀ q : ℝ × ℝ, 0 < q.1 → ‖q‖ ≤ ε →
      ∀ j : ℕ, 1 ≤ j → j ≤ n →
        ‖q‖^j*‖iteratedFDeriv ℝ (j+2)
          (fun z : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 z.1 z.2) q‖ ≤ B := by
  obtain ⟨ε,B,hε,hB,hbound⟩ := boundaryDampedCosinePowerSeries_three_weighted_higher_jets n
  refine ⟨ε,B,hε,hB,?_⟩
  intro q hq hqε j hj0 hj
  have hqne : q ≠ 0 := by intro he; have hh := congrArg Prod.fst he; simp at hh; linarith
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  let x : ℝ × ℝ := ‖q‖⁻¹ • q
  have hxnorm : ‖x‖ = 1 := by
    simp [x,norm_smul,Real.norm_eq_abs,abs_of_pos hqnorm,hqnorm.ne']
  have hxpos : 0 < x.1 := by
    change 0 < ‖q‖⁻¹*q.1
    positivity
  have hscale : ‖q‖ • x = q := by
    simp [x,smul_smul,hqnorm.ne']
  have hh := hbound ‖q‖ hqnorm hqε x (by rw [hxnorm]; norm_num) (by rw [hxnorm]; norm_num) hxpos j hj0 hj
  rw [hscale] at hh
  exact hh

/-- Uniform inverse-distance estimates pass to the actual closed-side
 within-jets, including points on either boundary ray. -/
theorem boundaryDampedCosinePowerSeries_three_closed_higher_jets_bound (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ∀ j : ℕ, 1 ≤ j → j ≤ n →
        ‖q‖^j*‖iteratedFDerivWithin ℝ (j+2)
          (fun z : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 z.1 z.2)
          {z | 0 ≤ z.1} q‖ ≤ B := by
  obtain ⟨ε,B,hε,hB,hbound⟩ := boundaryDampedCosinePowerSeries_three_native_higher_jets_bound n
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let S := H ∩ V
  let F : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries 3 q.1 q.2
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hS : UniqueDiffOn ℝ S := hH.inter hV
  have hUH : U ⊆ H := fun q h => (show 0 < q.1 from h).le
  have hF : ContDiffOn ℝ ∞ F S := boundaryDampedCubic_principal_closed_contDiffOn.2.2
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) (lt_min hε (by norm_num : (0:ℝ) < 1/4))] with q hq hne hside j hj0 hj
  have hsmall : ‖q‖ < min ε (1/4) := by simpa [Metric.mem_ball,dist_zero_right] using hq
  have hqV : q ∈ V := dampedComplexPhase_punctured_closed_mem_slitPlane
    (le_trans hsmall.le (min_le_right ε (1/4))) hside hne
  have hqS : q ∈ S := ⟨hside,hqV⟩
  have hqcl : q ∈ closure U := by rw [nativeOpenHalfPlane_closure]; exact hside
  have : NeBot (𝓝[U] q) := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have hUS : 𝓝[U] q ≤ 𝓝[S] q := nhdsWithin_le_iff.mpr (by
    have hv : V ∈ 𝓝[U] q := nhdsWithin_le_nhds (hV.mem_nhds hqV)
    filter_upwards [self_mem_nhdsWithin,hv] with p hp hpv
    exact ⟨hUH hp,hpv⟩)
  have hcont : ContinuousWithinAt (fun p => ‖p‖^j*‖iteratedFDerivWithin ℝ (j+2) F S p‖) S q :=
    (continuous_norm.continuousAt.pow j).continuousWithinAt.mul
      ((hF.continuousOn_iteratedFDerivWithin (by simp) hS q hqS).norm)
  have hlim := hcont.tendsto.mono_left hUS
  have hlocal : ∀ᶠ p : ℝ × ℝ in 𝓝[U] q, ‖p‖ < ε ∧ p ∈ V := by
    have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 q, ‖p‖ < ε :=
      continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_of_lt_of_le hsmall (min_le_left ε (1/4))))
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ p in 𝓝[U] q, p ∈ V from nhdsWithin_le_nhds (hV.mem_nhds hqV))] with p hp hpv
    exact ⟨hp,hpv⟩
  have hjet : ‖q‖^j*‖iteratedFDerivWithin ℝ (j+2) F S q‖ ≤ B := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[U] q) hlim tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,hlocal] with p hp hplocal
    have hpS : p ∈ S := ⟨(show 0 < p.1 from hp).le,hplocal.2⟩
    have hFp := boundaryDampedCosinePowerSeries_three_joint_contDiffAt_allOrders hp
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (hFp.of_le (by simp)) hpS]
    exact hbound p hp hplocal.1.le j hj0 hj
  rw [← iteratedFDerivWithin_inter_open hV hqV]
  exact hjet

/-- Intrinsic logarithmic Hessian bound for the actual open-side cubic
 principal series, uniformly in the approach direction. -/
theorem boundaryDampedCosinePowerSeries_three_native_hessian_log_bound :
    ∃ ε B : ℝ, 0 < ε ∧ 1 ≤ B ∧ ∀ q : ℝ × ℝ, 0 < q.1 → ‖q‖ ≤ ε →
      ‖iteratedFDeriv ℝ 2 (fun z : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 z.1 z.2) q‖ ≤
        |Real.log ‖q‖| * ‖cubicLogHessian 1 0‖ + B := by
  obtain ⟨ε,B,hε,hB,hbound⟩ := boundaryDampedCosinePowerSeries_three_scaled_hessian_log_bound
  refine ⟨ε,B,hε,hB,?_⟩
  intro q hq hqε
  have hqne : q ≠ 0 := by intro he; have hh := congrArg Prod.fst he; simp at hh; linarith
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  let x : ℝ × ℝ := ‖q‖⁻¹ • q
  have hxnorm : ‖x‖ = 1 := by simp [x,norm_smul,hqnorm.ne']
  have hxpos : 0 < x.1 := by
    change 0 < ‖q‖⁻¹*q.1
    positivity
  have hscale : ‖q‖ • x = q := by simp [x,smul_smul,hqnorm.ne']
  have hh := hbound ‖q‖ hqnorm hqε x (by rw [hxnorm]; norm_num) (by rw [hxnorm]; norm_num) hxpos
  rw [hscale] at hh
  simpa only [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hh

/-- The sharp logarithmic bound also holds for the actual second
 within-jet at both boundary rays of the native half-plane. -/
theorem boundaryDampedCosinePowerSeries_three_closed_hessian_log_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ‖iteratedFDerivWithin ℝ 2
        (fun z : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 z.1 z.2) {z | 0 ≤ z.1} q‖ ≤
        |Real.log ‖q‖| * ‖cubicLogHessian 1 0‖ + B := by
  obtain ⟨ε,B,hε,hB,hbound⟩ := boundaryDampedCosinePowerSeries_three_native_hessian_log_bound
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let S := H ∩ V
  let F : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries 3 q.1 q.2
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hS : UniqueDiffOn ℝ S := hH.inter hV
  have hUH : U ⊆ H := fun q h => (show 0 < q.1 from h).le
  have hF : ContDiffOn ℝ ∞ F S := boundaryDampedCubic_principal_closed_contDiffOn.2.2
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) (lt_min hε (by norm_num : (0:ℝ) < 1/4))] with q hq hne hside
  have hsmall : ‖q‖ < min ε (1/4) := by simpa [Metric.mem_ball,dist_zero_right] using hq
  have hqV : q ∈ V := dampedComplexPhase_punctured_closed_mem_slitPlane
    (le_trans hsmall.le (min_le_right ε (1/4))) hside hne
  have hqS : q ∈ S := ⟨hside,hqV⟩
  have hqcl : q ∈ closure U := by rw [nativeOpenHalfPlane_closure]; exact hside
  have : NeBot (𝓝[U] q) := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have hUS : 𝓝[U] q ≤ 𝓝[S] q := nhdsWithin_le_iff.mpr (by
    have hv : V ∈ 𝓝[U] q := nhdsWithin_le_nhds (hV.mem_nhds hqV)
    filter_upwards [self_mem_nhdsWithin,hv] with p hp hpv
    exact ⟨hUH hp,hpv⟩)
  have hcont : ContinuousWithinAt (fun p => ‖iteratedFDerivWithin ℝ 2 F S p‖) S q :=
    (hF.continuousOn_iteratedFDerivWithin (by simp) hS q hqS).norm
  have hlim := hcont.tendsto.mono_left hUS
  have hright : ContinuousAt (fun p : ℝ × ℝ => |Real.log ‖p‖| * ‖cubicLogHessian 1 0‖ + B) q :=
    (((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hne)).abs.mul continuousAt_const).add continuousAt_const)
  have hlocal : ∀ᶠ p : ℝ × ℝ in 𝓝[U] q, ‖p‖ < ε ∧ p ∈ V := by
    have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 q, ‖p‖ < ε :=
      continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_of_lt_of_le hsmall (min_le_left ε (1/4))))
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ p in 𝓝[U] q, p ∈ V from nhdsWithin_le_nhds (hV.mem_nhds hqV))] with p hp hpv
    exact ⟨hp,hpv⟩
  have hjet : ‖iteratedFDerivWithin ℝ 2 F S q‖ ≤ |Real.log ‖q‖| * ‖cubicLogHessian 1 0‖ + B := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[U] q) hlim (hright.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,hlocal] with p hp hplocal
    have hpS : p ∈ S := ⟨(show 0 < p.1 from hp).le,hplocal.2⟩
    have hFp := boundaryDampedCosinePowerSeries_three_joint_contDiffAt_allOrders hp
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (hFp.of_le (by simp)) hpS]
    exact hbound p hp hplocal.1.le
  rw [← iteratedFDerivWithin_inter_open hV hqV]
  exact hjet


end SteklovLean.Realization.Finite
