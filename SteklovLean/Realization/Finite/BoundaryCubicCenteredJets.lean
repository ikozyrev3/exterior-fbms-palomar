module

public import SteklovLean.Realization.Finite.BoundaryCubicCenteredRate
public import SteklovLean.Realization.Finite.BoundaryCubicClosedJets

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The literal principal cubic series after subtracting its actual pole
 value and one-sided first Frechet jet. -/
def boundaryCubicCenteredPrincipal (q : ℝ × ℝ) : ℝ :=
  boundaryDampedCosinePowerSeries 3 q.1 q.2 - boundaryDampedCosinePowerSeries 3 0 0 +
    boundaryDampedSquareSeries 0 0*q.1

/-- Centering by the genuine affine first jet leaves all derivatives of
 order at least two unchanged on the closed native half-plane. -/
theorem boundaryCubicCenteredPrincipal_within_higher_jet {q : ℝ × ℝ}
    (hne : q ≠ 0) (hside : 0 ≤ q.1) (hsmall : ‖q‖ < 1/4) (j : ℕ) (hj : 2 ≤ j) :
    iteratedFDerivWithin ℝ j boundaryCubicCenteredPrincipal {p | 0 ≤ p.1} q =
      iteratedFDerivWithin ℝ j (fun p : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 p.1 p.2)
        {p | 0 ≤ p.1} q := by
  let H : Set (ℝ × ℝ) := {p | 0 ≤ p.1}
  let F : ℝ × ℝ → ℝ := fun p => boundaryDampedCosinePowerSeries 3 p.1 p.2
  let L : (ℝ × ℝ) →L[ℝ] ℝ := -boundaryDampedSquareSeries 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q : ℝ × ℝ → ℝ := fun p => boundaryDampedCosinePowerSeries 3 0 0 + L p
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext p
      change (0 ≤ p.1) ↔ (0 ≤ p.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hqV := dampedComplexPhase_punctured_closed_mem_slitPlane hsmall.le hside hne
  have hV : IsOpen (dampedComplexPhase ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage dampedComplexPhase_contDiff.continuous
  have hF : ContDiffWithinAt ℝ j F H q := by
    have hh := boundaryDampedCubic_principal_closed_contDiffOn.2.2 q ⟨hside,hqV⟩
    rw [contDiffWithinAt_inter (hV.mem_nhds hqV)] at hh
    exact hh.of_le (by simp)
  have hQ : ContDiffAt ℝ ∞ Q q := contDiffAt_const.add L.contDiff.contDiffAt
  have hzero : iteratedFDerivWithin ℝ j Q H q = 0 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hH (hQ.of_le (by simp)) hside]
    apply norm_eq_zero.mp
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
    have hjk : j = (k+1)+1 := by omega
    rw [hjk, ← norm_iteratedFDeriv_fderiv]
    have hder : fderiv ℝ Q = fun _ => L := by
      funext p
      simpa [Q] using ((hasFDerivAt_const (𝕜 := ℝ) (boundaryDampedCosinePowerSeries 3 0 0) p).add L.hasFDerivAt).fderiv
    rw [hder,iteratedFDeriv_succ_const]
    simp
  have hEq : boundaryCubicCenteredPrincipal = F-Q := by
    funext p
    dsimp [boundaryCubicCenteredPrincipal,F,Q,L]
    simp [L]
    ring
  rw [hEq,iteratedFDerivWithin_sub_apply hF (hQ.contDiffWithinAt.of_le (by simp)) hH hside,hzero,sub_zero]

/-- Every finite genuine centered within-jet has the common sharp
 quadratic-log weight on the punctured closed native half-plane. -/
theorem boundaryCubicCenteredPrincipal_closed_weighted_jets (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, q ≠ 0 → 0 ≤ q.1 →
      ∀ j ≤ n, ‖q‖^j*‖iteratedFDerivWithin ℝ j boundaryCubicCenteredPrincipal
        {p | 0 ≤ p.1} q‖ ≤ C*‖q‖^2*(1+|Real.log ‖q‖|) := by
  obtain ⟨A,hA,hval⟩ := boundaryDampedCosinePowerSeries_three_centered_quadratic_log
  obtain ⟨B,hB,hgrad⟩ := boundaryDampedCosinePowerSeries_three_centered_closed_gradient_log_bound
  obtain ⟨D,hD,hhess⟩ := boundaryDampedCosinePowerSeries_three_closed_hessian_log_bound
  obtain ⟨E,hE,hhigh⟩ := boundaryDampedCosinePowerSeries_three_closed_higher_jets_bound n
  let M : ℝ := ‖cubicLogHessian 1 0‖
  let C := A+B+D+E+M+1
  have hC : 0 < C := by dsimp [C,M]; positivity
  let H : Set (ℝ × ℝ) := {p | 0 ≤ p.1}
  let F : ℝ × ℝ → ℝ := fun p => boundaryDampedCosinePowerSeries 3 p.1 p.2
  let L : (ℝ × ℝ) →L[ℝ] ℝ := -boundaryDampedSquareSeries 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext p
      change (0 ≤ p.1) ↔ (0 ≤ p.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ⟨C,hC,?_⟩
  filter_upwards [hgrad,hhess,hhigh,Metric.ball_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1/4)] with q hqgrad hqhess hqhigh hqsmall hne hside j hj
  have hsmall : ‖q‖ < 1/4 := by simpa [Metric.mem_ball,dist_zero_right] using hqsmall
  have hq1 : ‖q‖ ≤ 1 := by linarith
  have hr : 0 ≤ ‖q‖ := norm_nonneg q
  have hlog : 0 ≤ |Real.log ‖q‖| := abs_nonneg _
  have hL : 0 ≤ M := norm_nonneg (cubicLogHessian 1 0)
  have hW : 0 ≤ ‖q‖^2*(1+|Real.log ‖q‖|) := by positivity
  have hFder := boundaryDampedCosinePowerSeries_three_closed_hasFDerivWithinAt q hside
  have hd : HasFDerivWithinAt boundaryCubicCenteredPrincipal
      ((-boundaryDampedSquareSeries q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        boundaryDampedCubicAngular q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)-L) H q := by
    have hh := hFder.sub ((hasFDerivWithinAt_const (𝕜 := ℝ) (boundaryDampedCosinePowerSeries 3 0 0) q H).add
      L.hasFDerivAt.hasFDerivWithinAt)
    convert hh using 1
    · funext p
      simp [boundaryCubicCenteredPrincipal,L]
      ring
    · simp
  have he1 : fderivWithin ℝ boundaryCubicCenteredPrincipal H q = fderivWithin ℝ F H q-L := by
    rw [hd.fderivWithin (hH q hside), hFder.fderivWithin (hH q hside)]
  by_cases h0 : j = 0
  · subst j
    simp only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs]
    have hv := hval q hside hq1
    dsimp [boundaryCubicCenteredPrincipal]
    have he : boundaryDampedCosinePowerSeries 3 q.1 q.2-boundaryDampedCosinePowerSeries 3 0 0+
        boundaryDampedSquareSeries 0 0*q.1 =
        boundaryDampedCosinePowerSeries 3 q.1 q.2-boundaryDampedCosinePowerSeries 3 0 0+
        q.1*boundaryDampedSquareSeries 0 0 := by ring
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show A ≤ C by dsimp [C]; linarith)) hW]
  · by_cases h1 : j = 1
    · subst j
      rw [pow_one,norm_iteratedFDerivWithin_one _ (hH q hside),he1]
      have hg := hqgrad hside
      change ‖fderivWithin ℝ F H q-L‖ ≤ B*‖q‖*(1+|Real.log ‖q‖|) at hg
      have hm := mul_le_mul_of_nonneg_left hg hr
      nlinarith [mul_nonneg (sub_nonneg.mpr (show B ≤ C by dsimp [C]; linarith)) hW]
    · have hj2 : 2 ≤ j := by omega
      rw [boundaryCubicCenteredPrincipal_within_higher_jet hne hside hsmall j hj2]
      by_cases h2 : j = 2
      · subst j
        have hh := hqhess hne hside
        change ‖iteratedFDerivWithin ℝ 2 F H q‖ ≤ |Real.log ‖q‖| * M+D at hh
        have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖q‖)
        have hmd : |Real.log ‖q‖| * M+D ≤ C*(1+|Real.log ‖q‖|) := by
          dsimp [C]
          nlinarith [mul_nonneg (by linarith : 0 ≤ A+B+D+E+1) hlog]
        exact hm.trans (by nlinarith [mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hmd)])
      · let k := j-2
        have hk0 : 1 ≤ k := by dsimp [k]; omega
        have hkn : k ≤ n := by dsimp [k]; omega
        have hkj : j = k+2 := by dsimp [k]; omega
        have hh := hqhigh hne hside k hk0 hkn
        change ‖q‖^k*‖iteratedFDerivWithin ℝ (k+2) F H q‖ ≤ E at hh
        rw [hkj,pow_add]
        have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖q‖)
        have hEC : E ≤ C*(1+|Real.log ‖q‖|) := by
          dsimp [C]
          nlinarith [mul_nonneg (by linarith : 0 ≤ A+B+D+E+M+1) hlog]
        nlinarith [mul_nonneg (sq_nonneg ‖q‖) (sub_nonneg.mpr hEC)]

/-- On the open side the centered principal series has the same
 all-order weighted bounds in ordinary Frechet derivatives. -/
theorem boundaryCubicCenteredPrincipal_open_weighted_jets (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.1 →
      ContDiffAt ℝ n boundaryCubicCenteredPrincipal q ∧ ∀ j ≤ n,
        ‖q‖^j*‖iteratedFDeriv ℝ j boundaryCubicCenteredPrincipal q‖ ≤
          C*‖q‖^2*(1+|Real.log ‖q‖|) := by
  obtain ⟨C,hC,hjets⟩ := boundaryCubicCenteredPrincipal_closed_weighted_jets n
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ⟨C,hC,?_⟩
  filter_upwards [hjets] with q hq hpos
  have hne : q ≠ 0 := by
    intro he
    have hh := congrArg Prod.fst he
    simp at hh
    linarith
  have hqSmooth : ContDiffAt ℝ n boundaryCubicCenteredPrincipal q := by
    have hF := (boundaryDampedCosinePowerSeries_three_joint_contDiffAt_allOrders hpos).of_le (show (n:ℕ∞ω) ≤ ∞ by simp)
    change ContDiffAt ℝ n (fun p : ℝ × ℝ => boundaryDampedCosinePowerSeries 3 p.1 p.2 -
      boundaryDampedCosinePowerSeries 3 0 0 + boundaryDampedSquareSeries 0 0*p.1) q
    exact (hF.sub contDiffAt_const).add (contDiffAt_const.mul contDiffAt_fst)
  refine ⟨hqSmooth,?_⟩
  intro j hj
  have hh := hq hne hpos.le j hj
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hH (hqSmooth.of_le (by exact_mod_cast hj)) hpos.le] at hh
  exact hh


end SteklovLean.Realization.Finite
