module

public import SteklovLean.Realization.Finite.BoundaryDampedSquareScaledDerivatives
public import SteklovLean.Realization.Finite.BoundaryPowerSquareRotation

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- On the open native side, all derivatives above the logarithmic
threshold inherit the inverse-distance estimate of the true square mode. -/
theorem boundaryDampedPowerSeries_native_higher_jets_bound (m N : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 1 ≤ B ∧ ∀ q : ℝ × ℝ, 0 < q.1 → ‖q‖ ≤ ε →
      ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ‖q‖^(j+m+1) *
        (‖iteratedFDeriv ℝ (j+1+m) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) x.1 x.2) q‖ +
         ‖iteratedFDeriv ℝ (j+1+m) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) x.1 x.2) q‖) ≤
          B * ‖q‖^(m+1) := by
  obtain ⟨ε,K,hε,hK,hbound⟩ := boundaryDampedSquareSeries_native_higher_jets_bound N
  let B := (2:ℝ)^(m+1)*K
  have hB : 1 ≤ B := by
    dsimp [B]
    have hp : 1 ≤ (2:ℝ)^(m+1) := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨ε,B,hε,hB,?_⟩
  intro q hq hqε j hj hjN
  have hs := boundaryDampedPowerSeries_positive_jets_le_square hq m j
  have hk := hbound q hq hqε j hj hjN
  have hk' : ‖q‖^j * ‖iteratedFDeriv ℝ (j+1)
      (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q‖ ≤ K := by
    simpa only [boundaryDampedCosinePowerSeries_two] using hk
  calc
    _ ≤ ‖q‖^(j+m+1) * ((2:ℝ)^(m+1) * ‖iteratedFDeriv ℝ (j+1)
      (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q‖) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (norm_nonneg q) _)
    _ = ((2:ℝ)^(m+1)*‖q‖^(m+1)) *
        (‖q‖^j * ‖iteratedFDeriv ℝ (j+1)
          (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q‖) := by
      rw [show j+m+1 = j+(m+1) by omega, pow_add]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hk' (show 0 ≤ (2:ℝ)^(m+1)*‖q‖^(m+1) by positivity)
      dsimp [B]
      nlinarith

/-- At the threshold derivative order the same two actual modes have
uniform logarithmic growth in all open-side approach directions. -/
theorem boundaryDampedPowerSeries_native_threshold_jets_log_bound (m : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 1 ≤ B ∧ ∀ q : ℝ × ℝ, 0 < q.1 → ‖q‖ ≤ ε →
      ‖iteratedFDeriv ℝ (1+m) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) x.1 x.2) q‖ +
      ‖iteratedFDeriv ℝ (1+m) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) x.1 x.2) q‖ ≤
        B * (1+|Real.log ‖q‖|) := by
  obtain ⟨ε,K,hε,hK,hbound⟩ := boundaryDampedSquareSeries_scaled_gradient_log_bound
  let B := (2:ℝ)^(m+1)*K
  have hB : 1 ≤ B := by
    dsimp [B]
    have hp : 1 ≤ (2:ℝ)^(m+1) := one_le_pow₀ (by norm_num)
    nlinarith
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
  have hc : ‖iteratedFDeriv ℝ 1 (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q‖ ≤
      K*(1+|Real.log ‖q‖|) := by
    simpa only [boundaryDampedCosinePowerSeries_two, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_zero] using hh
  have hs := boundaryDampedPowerSeries_positive_jets_le_square hq m 0
  have hp : 0 ≤ (2:ℝ)^(m+1) := by positivity
  dsimp [B]
  nlinarith

/-- The higher-jet estimate holds for genuine derivatives within the closed
half-plane, including the two boundary rays. -/
theorem boundaryDampedPowerSeries_closed_higher_jets_bound (m N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ‖q‖^(j+m+1) *
        (‖iteratedFDerivWithin ℝ (j+1+m) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) x.1 x.2) {x | 0 ≤ x.1} q‖ +
         ‖iteratedFDerivWithin ℝ (j+1+m) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) x.1 x.2) {x | 0 ≤ x.1} q‖) ≤
          B * ‖q‖^(m+1) := by
  obtain ⟨ε,B,hε,hB,hbound⟩ := boundaryDampedPowerSeries_native_higher_jets_bound m N
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let S := H ∩ V
  let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
  let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hS : UniqueDiffOn ℝ S := hH.inter hV
  have hUSub : U ⊆ S := by
    intro p hp
    change 0 < p.1 at hp
    exact ⟨hp.le,dampedComplexPhase_mem_slitPlane hp⟩
  have hC : ContDiffOn ℝ ∞ C S := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).1
  have hA : ContDiffOn ℝ ∞ A S := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).2
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) (lt_min hε (by norm_num : (0:ℝ) < 1/4))] with q hq hne hside j hj hjN
  have hsmall : ‖q‖ < min ε (1/4) := by simpa [Metric.mem_ball,dist_zero_right] using hq
  have hqV : q ∈ V := dampedComplexPhase_punctured_closed_mem_slitPlane
    (le_trans hsmall.le (min_le_right ε (1/4))) hside hne
  have hqS : q ∈ S := ⟨hside,hqV⟩
  have hqcl : q ∈ closure U := by rw [nativeOpenHalfPlane_closure]; exact hside
  have : NeBot (𝓝[U] q) := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have hUS : 𝓝[U] q ≤ 𝓝[S] q := nhdsWithin_mono _ hUSub
  have hcont : ContinuousWithinAt (fun p => ‖p‖^(j+m+1) *
      (‖iteratedFDerivWithin ℝ (j+1+m) C S p‖ + ‖iteratedFDerivWithin ℝ (j+1+m) A S p‖)) S q :=
    (continuous_norm.continuousAt.pow _).continuousWithinAt.mul
      ((hC.continuousOn_iteratedFDerivWithin (by simp) hS q hqS).norm.add
       (hA.continuousOn_iteratedFDerivWithin (by simp) hS q hqS).norm)
  have hright : ContinuousAt (fun p : ℝ × ℝ => B * ‖p‖^(m+1)) q :=
    continuousAt_const.mul (continuous_norm.continuousAt.pow _)
  have hlocal : ∀ᶠ p : ℝ × ℝ in 𝓝[U] q, ‖p‖ < ε := by
    have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 q, ‖p‖ < ε :=
      continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_of_lt_of_le hsmall (min_le_left ε (1/4))))
    exact hn.filter_mono nhdsWithin_le_nhds
  have hjet : ‖q‖^(j+m+1) * (‖iteratedFDerivWithin ℝ (j+1+m) C S q‖ +
      ‖iteratedFDerivWithin ℝ (j+1+m) A S q‖) ≤ B * ‖q‖^(m+1) := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[U] q) (hcont.tendsto.mono_left hUS)
      (hright.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,hlocal] with p hp hpε
    have hpS : p ∈ S := hUSub hp
    have hCp : ContDiffAt ℝ ∞ C p := (hC.mono hUSub).contDiffAt (hU.mem_nhds hp)
    have hAp : ContDiffAt ℝ ∞ A p := (hA.mono hUSub).contDiffAt (hU.mem_nhds hp)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (hCp.of_le (by simp)) hpS,
      iteratedFDerivWithin_eq_iteratedFDeriv hS (hAp.of_le (by simp)) hpS]
    exact hbound p hp hpε.le j hj hjN
  change ‖q‖^(j+m+1) * (‖iteratedFDerivWithin ℝ (j+1+m) C H q‖ +
      ‖iteratedFDerivWithin ℝ (j+1+m) A H q‖) ≤ B * ‖q‖^(m+1)
  rw [← iteratedFDerivWithin_inter_open (f := C) hV hqV,
      ← iteratedFDerivWithin_inter_open (f := A) hV hqV]
  exact hjet

/-- Logarithmic threshold control also holds for the genuine closed-side
within-jets, uniformly up to the boundary rays. -/
theorem boundaryDampedPowerSeries_closed_threshold_jets_log_bound (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ‖iteratedFDerivWithin ℝ (1+m) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) x.1 x.2) {x | 0 ≤ x.1} q‖ +
      ‖iteratedFDerivWithin ℝ (1+m) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) x.1 x.2) {x | 0 ≤ x.1} q‖ ≤
        B * (1+|Real.log ‖q‖|) := by
  obtain ⟨ε,B,hε,hB,hbound⟩ := boundaryDampedPowerSeries_native_threshold_jets_log_bound m
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let S := H ∩ V
  let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
  let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hS : UniqueDiffOn ℝ S := hH.inter hV
  have hUSub : U ⊆ S := by
    intro p hp
    change 0 < p.1 at hp
    exact ⟨hp.le,dampedComplexPhase_mem_slitPlane hp⟩
  have hC : ContDiffOn ℝ ∞ C S := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).1
  have hA : ContDiffOn ℝ ∞ A S := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).2
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) (lt_min hε (by norm_num : (0:ℝ) < 1/4))] with q hq hne hside
  have hsmall : ‖q‖ < min ε (1/4) := by simpa [Metric.mem_ball,dist_zero_right] using hq
  have hqV : q ∈ V := dampedComplexPhase_punctured_closed_mem_slitPlane
    (le_trans hsmall.le (min_le_right ε (1/4))) hside hne
  have hqS : q ∈ S := ⟨hside,hqV⟩
  have hqcl : q ∈ closure U := by rw [nativeOpenHalfPlane_closure]; exact hside
  have : NeBot (𝓝[U] q) := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have hUS : 𝓝[U] q ≤ 𝓝[S] q := nhdsWithin_mono _ hUSub
  have hcont : ContinuousWithinAt (fun p => ‖iteratedFDerivWithin ℝ (1+m) C S p‖ +
      ‖iteratedFDerivWithin ℝ (1+m) A S p‖) S q :=
    (hC.continuousOn_iteratedFDerivWithin (by simp) hS q hqS).norm.add
      (hA.continuousOn_iteratedFDerivWithin (by simp) hS q hqS).norm
  have hright : ContinuousAt (fun p : ℝ × ℝ => B * (1+|Real.log ‖p‖|)) q :=
    continuousAt_const.mul (continuousAt_const.add
      (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hne)).abs)
  have hlocal : ∀ᶠ p : ℝ × ℝ in 𝓝[U] q, ‖p‖ < ε := by
    have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 q, ‖p‖ < ε :=
      continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_of_lt_of_le hsmall (min_le_left ε (1/4))))
    exact hn.filter_mono nhdsWithin_le_nhds
  have hjet : ‖iteratedFDerivWithin ℝ (1+m) C S q‖ +
      ‖iteratedFDerivWithin ℝ (1+m) A S q‖ ≤ B * (1+|Real.log ‖q‖|) := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[U] q) (hcont.tendsto.mono_left hUS)
      (hright.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,hlocal] with p hp hpε
    have hpS : p ∈ S := hUSub hp
    have hCp : ContDiffAt ℝ ∞ C p := (hC.mono hUSub).contDiffAt (hU.mem_nhds hp)
    have hAp : ContDiffAt ℝ ∞ A p := (hA.mono hUSub).contDiffAt (hU.mem_nhds hp)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (hCp.of_le (by simp)) hpS,
      iteratedFDerivWithin_eq_iteratedFDeriv hS (hAp.of_le (by simp)) hpS]
    exact hbound p hp hpε.le
  change ‖iteratedFDerivWithin ℝ (1+m) C H q‖ +
      ‖iteratedFDerivWithin ℝ (1+m) A H q‖ ≤ B * (1+|Real.log ‖q‖|)
  rw [← iteratedFDerivWithin_inter_open (f := C) hV hqV,
      ← iteratedFDerivWithin_inter_open (f := A) hV hqV]
  exact hjet

/-- For all powers at least three, the threshold and every higher closed
within-jet satisfy the quadratic-logarithmic scaled rate. -/
theorem boundaryDampedPowerSeries_closed_high_scaled_quadratic_log_bound
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ∀ k : ℕ, m+1 ≤ k → k ≤ m+N+1 →
      ‖q‖^k *
        (‖iteratedFDerivWithin ℝ k (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) x.1 x.2) {x | 0 ≤ x.1} q‖ +
         ‖iteratedFDerivWithin ℝ k (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) x.1 x.2) {x | 0 ≤ x.1} q‖) ≤
          B * ‖q‖^2 * (1+|Real.log ‖q‖|) := by
  obtain ⟨B₁,hB₁,hthreshold⟩ := boundaryDampedPowerSeries_closed_threshold_jets_log_bound m
  obtain ⟨B₂,hB₂,hhigher⟩ := boundaryDampedPowerSeries_closed_higher_jets_bound m N
  let B := max B₁ B₂
  have hB : 1 ≤ B := hB₁.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  filter_upwards [hthreshold,hhigher,Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1)] with q ht hh hq hne hside k hk hkN
  have hq1 : ‖q‖ ≤ 1 := by
    have : ‖q‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hq
    exact this.le
  have hp : ‖q‖^(m+1) ≤ ‖q‖^2 := pow_le_pow_of_le_one (norm_nonneg q) hq1 (by omega)
  have hlog : 1 ≤ 1+|Real.log ‖q‖| := by linarith [abs_nonneg (Real.log ‖q‖)]
  by_cases he : k = m+1
  · subst k
    have ht' := ht hne hside
    rw [Nat.add_comm 1 m] at ht'
    have hmult := mul_le_mul_of_nonneg_left ht' (pow_nonneg (norm_nonneg q) (m+1))
    have hBmax : B₁ ≤ B := le_max_left _ _
    have hz : 0 ≤ ‖q‖^2 * (1+|Real.log ‖q‖|) := by positivity
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ B₁*(1+|Real.log ‖q‖|) by positivity)
    have hmax := mul_le_mul_of_nonneg_right hBmax hz
    nlinarith
  · let j := k-(m+1)
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjN : j ≤ N := by dsimp [j]; omega
    have heq : j+m+1 = k := by dsimp [j]; omega
    have heq' : j+1+m = k := by dsimp [j]; omega
    have hh' := hh hne hside j hj hjN
    rw [heq,heq'] at hh'
    have hBmax : B₂ ≤ B := le_max_right _ _
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ B₂ by linarith)
    have hmax := mul_le_mul_of_nonneg_right hBmax (pow_nonneg (norm_nonneg q) 2)
    have hfac := mul_le_mul_of_nonneg_left hlog (show 0 ≤ B * ‖q‖^2 by positivity)
    nlinarith


end SteklovLean.Realization.Finite
