module

public import SteklovLean.Realization.Finite.BoundaryCosinePowerJetRecurrence

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The quarter-turn on the native height-angle plane. -/
def nativeQuarterTurn : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem nativeQuarterTurn_norm_le : ‖nativeQuarterTurn‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp only [nativeQuarterTurn, ContinuousLinearMap.prod_apply,
    neg_apply,  Prod.norm_def, norm_neg, one_mul]
  exact max_le (le_max_right _ _) (le_max_left _ _)

/-- The genuine inverse-square sine gradient is the quarter-turn of the
cosine gradient, on the entire open native side. -/
theorem boundaryDampedSquareSine_gradient_rotation {q : ℝ × ℝ} (hq : 0 < q.1) :
    fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries 2 x.1 x.2) q =
      (fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q).comp nativeQuarterTurn := by
  have hc := (boundaryDampedSquareSeries_joint_hasFDerivAt (h := q.1) (φ := q.2) hq).fderiv
  have hs := (boundaryDampedCubicAngular_joint_hasFDerivAt hq).fderiv
  have hc' : fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q =
      dampedLogKernel q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simpa only [boundaryDampedCosinePowerSeries_two,Prod.mk.eta] using hc
  have hs' : fderiv ℝ (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries 2 x.1 x.2) q =
      -Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      dampedLogKernel q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simpa only [boundaryDampedSinePowerSeries,boundaryDampedCubicAngular] using hs
  rw [hc', hs']
  apply ContinuousLinearMap.ext
  intro x
  change -Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)) * x.1 +
      dampedLogKernel q.1 q.2 * x.2 =
    dampedLogKernel q.1 q.2 * x.2 +
      Complex.arg (1-(Real.exp (-q.1):ℂ)*Complex.exp ((q.2:ℂ)*Complex.I)) * (-x.1)
  ring

/-- Every positive-order joint sine jet is bounded by the corresponding
cosine jet, including all directions and arbitrarily close to the edge. -/
theorem boundaryDampedSquareSine_joint_jets_le_cosine {q : ℝ × ℝ} (hq : 0 < q.1) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries 2 x.1 x.2) q‖ ≤
      ‖iteratedFDeriv ℝ (n+1) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q‖ := by
  let C : ℝ × ℝ → ℝ := fun x => boundaryDampedCosinePowerSeries 2 x.1 x.2
  let A : ℝ × ℝ → ℝ := fun x => boundaryDampedSinePowerSeries 2 x.1 x.2
  let R : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).flip nativeQuarterTurn
  have hR : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖v.comp nativeQuarterTurn‖ ≤ 1 * ‖v‖
    exact (ContinuousLinearMap.opNorm_comp_le v nativeQuarterTurn).trans (by
      simpa only [one_mul] using mul_le_of_le_one_right (norm_nonneg v) nativeQuarterTurn_norm_le)
  have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hsub : {x : ℝ × ℝ | 0 < x.1} ⊆
      {x : ℝ × ℝ | 0 ≤ x.1} ∩ dampedComplexPhase ⁻¹' Complex.slitPlane := by
    intro x hx
    change 0 < x.1 at hx
    exact ⟨hx.le,dampedComplexPhase_mem_slitPlane hx⟩
  have hC : ContDiffAt ℝ ∞ C q :=
    ((boundaryDampedPowerSeries_closed_contDiffOn (p := 2) (by omega)).1.mono hsub).contDiffAt
      (hopen.mem_nhds hq)
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ C) q := hC.fderiv_right (by simp)
  have he : fderiv ℝ A =ᶠ[𝓝 q] R ∘ fderiv ℝ C := by
    filter_upwards [hopen.mem_nhds hq] with x hx
    exact boundaryDampedSquareSine_gradient_rotation hx
  have hb := R.norm_iteratedFDeriv_comp_left hF (show (n : ℕ∞ω) ≤ ∞ by simp)
  rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).eq_of_nhds]
  simpa only [norm_iteratedFDeriv_fderiv] using
    hb.trans (mul_le_of_le_one_left (norm_nonneg _) hR)

/-- All positive-order higher power-mode jets reduce to the cosine
inverse-square jet alone, with an explicit constant. -/
theorem boundaryDampedPowerSeries_positive_jets_le_square
    {q : ℝ × ℝ} (hq : 0 < q.1) (m n : ℕ) :
    ‖iteratedFDeriv ℝ ((n+1)+m) (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries (m+2) x.1 x.2) q‖ +
    ‖iteratedFDeriv ℝ ((n+1)+m) (fun x : ℝ × ℝ => boundaryDampedSinePowerSeries (m+2) x.1 x.2) q‖ ≤
      (2:ℝ)^(m+1) * ‖iteratedFDeriv ℝ (n+1)
        (fun x : ℝ × ℝ => boundaryDampedCosinePowerSeries 2 x.1 x.2) q‖ := by
  have h := boundaryDampedPowerSeries_joint_jet_iterated_recurrence hq m (n+1)
  have hs := boundaryDampedSquareSine_joint_jets_le_cosine hq n
  have hp : 0 ≤ (2:ℝ)^m := by positivity
  rw [pow_succ]
  nlinarith


end SteklovLean.Realization.Finite
