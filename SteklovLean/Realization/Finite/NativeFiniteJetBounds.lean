module

public import SteklovLean.Realization.Finite.BoundaryPowerModeNativeBounds
public import SteklovLean.Realization.Finite.NativeCenteredQuadratic

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- On a compact native half-disk, every within-jet up to a prescribed
finite regularity order is bounded by one constant. -/
theorem nativeHalfPlane_finite_jets_bounded (m : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ m f {q | 0 ≤ q.1}) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, j ≤ m → ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 → 0 ≤ q.1 →
      ‖iteratedFDerivWithin ℝ j f {q | 0 ≤ q.1} q‖ ≤ B := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let T : Set (ℝ × ℝ) := Metric.closedBall 0 1 ∩ H
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hTcompact : IsCompact T := by
    apply (isCompact_closedBall (0:ℝ × ℝ) 1).of_isClosed_subset
    · exact isClosed_closedBall.inter (isClosed_le continuous_const continuous_fst)
    · exact inter_subset_left
  have hb (j : Fin (m+1)) : ∃ B : ℝ, 0 < B ∧ ∀ q ∈ T,
      ‖iteratedFDerivWithin ℝ (j:ℕ) f H q‖ ≤ B := by
    have hj : (j:ℕ) ≤ m := by omega
    have hc : ContinuousOn (fun q => ‖iteratedFDerivWithin ℝ (j:ℕ) f H q‖) T :=
      ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hH).norm).mono inter_subset_right
    obtain ⟨B,hB⟩ := hTcompact.bddAbove_image hc
    refine ⟨max B 0+1,by positivity,?_⟩
    intro q hq
    exact (hB (mem_image_of_mem _ hq)).trans (by linarith [le_max_left B 0])
  choose K hK hbound using hb
  let B : ℝ := (∑ j : Fin (m+1), K j)+1
  have hB : 0 < B := by
    dsimp [B]
    have hs : 0 ≤ ∑ j : Fin (m+1), K j := Finset.sum_nonneg (fun j _ => (hK j).le)
    linarith
  refine ⟨B,hB,?_⟩
  intro j hj q hq hside
  let i : Fin (m+1) := ⟨j,by omega⟩
  have hi : K i ≤ ∑ x : Fin (m+1), K x := Finset.single_le_sum (fun x _ => (hK x).le) (Finset.mem_univ i)
  have hqT : q ∈ T := ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hq,hside⟩
  exact (hbound i q hqT).trans (by dsimp [B]; linarith)

/-- Every centered inverse-power cosine and sine mode of order at least four
has the full family of quadratic-log weighted closed within-jets. -/
theorem boundaryDampedPowerSeries_centered_closed_weighted_jets {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
    let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ∀ j ≤ n, ‖q‖^j * (‖iteratedFDerivWithin ℝ j (nativeCenteredAffine C) H q‖ +
        ‖iteratedFDerivWithin ℝ j (nativeCenteredAffine A) H q‖) ≤
        B*‖q‖^2*(1+|Real.log ‖q‖|) := by
  dsimp only
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
  let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hCm : ContDiffOn ℝ m C H := (boundaryDampedPowerSeries_closed_finite_regularity m).1
  have hAm : ContDiffOn ℝ m A H := (boundaryDampedPowerSeries_closed_finite_regularity m).2
  have hC : ContDiffOn ℝ 2 C H := hCm.of_le (by exact_mod_cast hm)
  have hA : ContDiffOn ℝ 2 A H := hAm.of_le (by exact_mod_cast hm)
  obtain ⟨L,hL,hCfinite⟩ := nativeHalfPlane_finite_jets_bounded m hCm
  obtain ⟨T,hT,hAfinite⟩ := nativeHalfPlane_finite_jets_bounded m hAm
  obtain ⟨M,hM,hCbound⟩ := nativeCenteredAffine_C2_low_jets hC
  obtain ⟨K,hK,hAbound⟩ := nativeCenteredAffine_C2_low_jets hA
  obtain ⟨D,hD,hhigh⟩ := boundaryDampedPowerSeries_closed_high_scaled_quadratic_log_bound (m := m) (by omega) n
  let B := M+K+D+L+T+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  refine ⟨B,hB,?_⟩
  filter_upwards [hhigh,Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1/4)] with q hh hq hne hside j hj
  have hsmall : ‖q‖ < 1/4 := by simpa [Metric.mem_ball,dist_zero_right] using hq
  have hq1 : ‖q‖ ≤ 1 := by linarith
  have hqV : q ∈ V := dampedComplexPhase_punctured_closed_mem_slitPlane hsmall.le hside hne
  have hlog : 1 ≤ 1+|Real.log ‖q‖| := by linarith [abs_nonneg (Real.log ‖q‖)]
  have hW : 0 ≤ ‖q‖^2*(1+|Real.log ‖q‖|) := by positivity
  have hc := hCbound q hq1 hside
  have ha := hAbound q hq1 hside
  by_cases h0 : j = 0
  · subst j
    simp only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero]
    nlinarith [hc.1,ha.1,mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hlog)]
  · by_cases h1 : j = 1
    · subst j
      rw [pow_one,norm_iteratedFDerivWithin_one _ (hH q hside),norm_iteratedFDerivWithin_one _ (hH q hside)]
      have hmc := mul_le_mul_of_nonneg_left hc.2.1 (norm_nonneg q)
      have hma := mul_le_mul_of_nonneg_left ha.2.1 (norm_nonneg q)
      nlinarith [mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hlog)]
    · by_cases h2 : j = 2
      · subst j
        have hmc := mul_le_mul_of_nonneg_left hc.2.2 (sq_nonneg ‖q‖)
        have hma := mul_le_mul_of_nonneg_left ha.2.2 (sq_nonneg ‖q‖)
        nlinarith [mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hlog)]
      · have hj3 : 3 ≤ j := by omega
        have hcq : ContDiffWithinAt ℝ j C H q := by
          have he := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).1 q ⟨hside,hqV⟩
          rw [contDiffWithinAt_inter (hV.mem_nhds hqV)] at he
          exact he.of_le (by simp)
        have haq : ContDiffWithinAt ℝ j A H q := by
          have he := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).2 q ⟨hside,hqV⟩
          rw [contDiffWithinAt_inter (hV.mem_nhds hqV)] at he
          exact he.of_le (by simp)
        rw [nativeCenteredAffine_within_higher_jet hside (by omega) hcq,
          nativeCenteredAffine_within_higher_jet hside (by omega) haq]
        by_cases hjm : j ≤ m
        · have hcc := hCfinite j hjm q hq1 hside
          have haa := hAfinite j hjm q hq1 hside
          have hp : ‖q‖^j ≤ ‖q‖^2 := pow_le_pow_of_le_one (norm_nonneg q) hq1 (by omega)
          have hcprod := mul_le_mul_of_nonneg_left hcc (pow_nonneg (norm_nonneg q) j)
          have haprod := mul_le_mul_of_nonneg_left haa (pow_nonneg (norm_nonneg q) j)
          have hLp := mul_le_mul_of_nonneg_left hp hL.le
          have hTp := mul_le_mul_of_nonneg_left hp hT.le
          nlinarith [mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hlog)]
        · have hb := hh hne hside j (by omega) (by omega)
          have hb' : D ≤ B := by dsimp [B]; linarith
          exact hb.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hb') hW])


/-- Every centered inverse-power mode of order at least four has genuine
open weighted jets and closed punctured smoothness. -/
theorem boundaryDampedPowerSeries_centered_open_weighted_jets {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
      ContDiffAt ℝ n (nativeCenteredAffine C) q ∧
      ContDiffAt ℝ n (nativeCenteredAffine A) q ∧ ∀ j ≤ n,
        ‖q‖^j*(‖iteratedFDeriv ℝ j (nativeCenteredAffine C) q‖ +
          ‖iteratedFDeriv ℝ j (nativeCenteredAffine A) q‖) ≤
          B*‖q‖^2*(1+|Real.log ‖q‖|) := by
  dsimp only
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
  let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hUS : U ⊆ H ∩ dampedComplexPhase ⁻¹' Complex.slitPlane := by
    intro q hq
    change 0 < q.1 at hq
    exact ⟨hq.le,dampedComplexPhase_mem_slitPlane hq⟩
  obtain ⟨B,hB,hjets⟩ := boundaryDampedPowerSeries_centered_closed_weighted_jets hm n
  refine ⟨B,hB,?_⟩
  filter_upwards [hjets] with q hq hpos
  have hne : q ≠ 0 := by intro he; have hh := congrArg Prod.fst he; simp at hh; linarith
  have hC : ContDiffAt ℝ ∞ C q :=
    ((boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).1.mono hUS).contDiffAt (hU.mem_nhds hpos)
  have hA : ContDiffAt ℝ ∞ A q :=
    ((boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).2.mono hUS).contDiffAt (hU.mem_nhds hpos)
  have hc : ContDiffAt ℝ n (nativeCenteredAffine C) q := by
    exact (hC.of_le (by simp)).sub (contDiffAt_const.add (fderivWithin ℝ C H 0).contDiff.contDiffAt)
  have ha : ContDiffAt ℝ n (nativeCenteredAffine A) q := by
    exact (hA.of_le (by simp)).sub (contDiffAt_const.add (fderivWithin ℝ A H 0).contDiff.contDiffAt)
  refine ⟨hc,ha,?_⟩
  intro j hj
  have hh := hq hne hpos.le j hj
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hH (hc.of_le (by exact_mod_cast hj)) hpos.le,
    iteratedFDerivWithin_eq_iteratedFDeriv hH (ha.of_le (by exact_mod_cast hj)) hpos.le] at hh
  exact hh

/-- Both centered inverse-power modes remain smooth to all orders within
the punctured closed native half-plane. -/
theorem boundaryDampedPowerSeries_centered_punctured_contDiffWithin (m n : ℕ) :
    let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
    let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
    let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ContDiffWithinAt ℝ n (nativeCenteredAffine C) H q ∧
      ContDiffWithinAt ℝ n (nativeCenteredAffine A) H q := by
  dsimp only
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let V : Set (ℝ × ℝ) := dampedComplexPhase ⁻¹' Complex.slitPlane
  let C : ℝ × ℝ → ℝ := fun q => boundaryDampedCosinePowerSeries (m+2) q.1 q.2
  let A : ℝ × ℝ → ℝ := fun q => boundaryDampedSinePowerSeries (m+2) q.1 q.2
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  filter_upwards [Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1/4)] with q hq hne hside
  have hsmall : ‖q‖ < 1/4 := by simpa [Metric.mem_ball,dist_zero_right] using hq
  have hqV : q ∈ V := dampedComplexPhase_punctured_closed_mem_slitPlane hsmall.le hside hne
  have hc : ContDiffWithinAt ℝ n C H q := by
    have hh := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).1 q ⟨hside,hqV⟩
    rw [contDiffWithinAt_inter (hV.mem_nhds hqV)] at hh
    exact hh.of_le (by simp)
  have ha : ContDiffWithinAt ℝ n A H q := by
    have hh := (boundaryDampedPowerSeries_closed_contDiffOn (p := m+2) (by omega)).2 q ⟨hside,hqV⟩
    rw [contDiffWithinAt_inter (hV.mem_nhds hqV)] at hh
    exact hh.of_le (by simp)
  constructor
  · exact hc.sub (contDiffWithinAt_const.add (fderivWithin ℝ C H 0).contDiff.contDiffWithinAt)
  · exact ha.sub (contDiffWithinAt_const.add (fderivWithin ℝ A H 0).contDiff.contDiffWithinAt)


end SteklovLean.Realization.Finite
