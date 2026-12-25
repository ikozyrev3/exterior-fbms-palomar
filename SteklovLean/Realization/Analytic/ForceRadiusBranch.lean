module

public import SteklovLean.Realization.Analytic.DoublingForceBall
public import SteklovLean.Realization.Finite.ForceBallBranch

@[expose] public section

/-! **The radius of the construction is a force radius.** The modules `Realization.Finite` build the pregluing with one fixed radius `branchRadius` of the inverse branch in
thm:finitedoubling. The theorems of section 7 hold for every radius with `IsForceRadius`. The solution of the balancing equations is unique in a ball that
does not depend on `d`, hence the branch of `branchRadius` has the rates of thm:finitedoubling and both parts of the paper speak of the same data. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Set
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The chart of the configurations bounds its variation. -/
theorem norm_variation_le (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ A : ℝ, 0 < A ∧ ∀ v : DoublingInputVariations γ b, ‖v‖ ≤ A * ‖polygonDoublingInputChart γ b v - regularPolygonDoublingCoordinates γ b‖ := by
  obtain ⟨K, hK, h⟩ := (doublingInputEmbedding γ b).exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr (doublingInputEmbedding_injective γ b))
  refine ⟨K, hK, fun v => ?_⟩
  have h1 := h.le_mul_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  rwa [polygonDoublingInputChart_eq_add, add_sub_cancel_left]

/-- The rate of the branch of `branchRadius`: `|v(F)| ≤ C d log(1/d)` for all `|F| ≤ d²`. -/
theorem branchRadius_rate (γ b : ℕ) [NeZero γ] [NeZero b] :
    0 < ForceBallField.branchRadius γ b ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ‖forcedCoordinates γ b (ForceBallField.branchRadius γ b) d F - regularPolygonDoublingCoordinates γ b‖ ≤ D * (d * Real.log (1 / d)) ∧
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.1 = forcedCoordinates γ b (ForceBallField.branchRadius γ b) d F ∧
        criticalDoublingResidualMap d z = (0, 0, F) := by
  obtain ⟨L, hr, -, e, he, hest⟩ := Classical.choose_spec (ForceBallField.estimates γ b)
  change 0 < ForceBallField.branchRadius γ b at hr
  obtain ⟨A, hA, hv⟩ := norm_variation_le γ b
  obtain ⟨A', hA', hv'⟩ := polygonDoublingInputChart_ambient_deviation_bound γ b
  obtain ⟨ρ, δ, B, hρ, -, hB, hinv⟩ := polygonDoublingNativeResidualChart_uniform_inverse_balls γ b
  obtain ⟨C, hC, h0⟩ := polygonDoublingNativeResidualChart_zero_source_rate γ b
  have hsm : ∀ᶠ d : ℝ in 𝓝[>] 0, A * e d < ρ := by
    have := he.const_mul A
    rw [mul_zero] at this
    exact this.eventually_lt_const hρ
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ Real.log (1 / d) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.exp_pos (-1)))] with d (hd : 0 < d) (hd1 : d < Real.exp (-1))
    have h1 : 1 ≤ Real.log (1 / d) := by
      rw [one_div, Real.log_inv]
      have := Real.log_lt_log hd hd1
      rw [Real.log_exp] at this
      linarith
    exact ⟨hd, (hd1.le.trans (Real.exp_le_one_iff.mpr (by norm_num))).trans h1⟩
  refine ⟨hr, A' * (B * (1 + C)), by positivity, ?_⟩
  filter_upwards [hest, hinv, h0, hsm, hlog] with d a1 a2 a3 a4 ⟨hd, a5⟩ F hF
  obtain ⟨-, b1, z, hz, hzF, -⟩ := a1 F hF
  refine ⟨?_, z, hz, hzF⟩
  let v := polygonDoublingForceVariation γ b (ForceBallField.branchRadius γ b) d F
  have c1 : ‖v‖ ≤ ρ := ((hv v).trans (mul_le_mul_of_nonneg_left b1 hA.le)).trans a4.le
  have c2 : polygonDoublingNativeResidualChart γ b d v = (0, 0, F) := (polygonDoublingNativeResidualChart_eq_native v z hz).trans hzF
  have c3 := a2.2.2.2 v (mem_closedBall_zero_iff.mpr c1) 0 (Metric.mem_closedBall_self hρ.le)
  rw [sub_zero, c2] at c3
  have c4 : ‖((0, 0, F) : IndependentDoublingResiduals γ b)‖ ≤ d ^ 2 := by
    have : ‖((0, 0, F) : IndependentDoublingResiduals γ b)‖ = ‖F‖ := by simp [Prod.norm_def]
    exact this.trans_le hF
  have c5 : d ^ 2 ≤ d * Real.log (1 / d) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left a5 hd.le
  have c6 : ‖v‖ ≤ B * ((1 + C) * (d * Real.log (1 / d))) :=
    c3.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) hB.le)
  refine (hv' v).trans ((mul_le_mul_of_nonneg_left c6 hA'.le).trans_eq (by ring))

/-- **The radius `branchRadius` is a force radius**, so lem:sheet, prop:matrixdouble and thm:reference hold for the data of the constructed doubling. -/
theorem branchRadius_isForceRadius (γ b : ℕ) [NeZero γ] [NeZero b] : IsForceRadius γ b (ForceBallField.branchRadius γ b) := by
  obtain ⟨hr, D, hD, h⟩ := branchRadius_rate γ b
  refine ⟨hr, ⟨D, fun F hF => ?_⟩, h.mono fun d hd F hF => (hd F hF).2⟩
  have hn : ∀ᶠ d : ℝ in 𝓝[>] 0, ‖forcedCoordinates γ b (ForceBallField.branchRadius γ b) d (F d) - regularPolygonDoublingCoordinates γ b‖ ≤
      D * (d * Real.log (1 / d)) := by
    filter_upwards [h, hF] with d h1 h2 using (h1 _ h2).1
  refine ⟨hD, ?_, ?_, ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hn ?_)
    simpa only [mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul D
  · filter_upwards [hn, self_mem_nhdsWithin] with d h1 (hd : 0 < d)
    have h2 := (doublingCoordinateDifference_abs_le _ _).1.trans h1
    have h3 : Real.log (finiteDoublingWaistScale (doublingVarsigma (forcedCoordinates γ b (ForceBallField.branchRadius γ b) d (F d))) d) +
        doublingSourceGamma γ b / d = (doublingVarsigma (forcedCoordinates γ b (ForceBallField.branchRadius γ b) d (F d)) -
          doublingVarsigma (regularPolygonDoublingCoordinates γ b)) / d := by
      unfold finiteDoublingWaistScale
      rw [Real.log_exp, show doublingVarsigma (regularPolygonDoublingCoordinates γ b) = -doublingSourceGamma γ b from rfl]
      ring
    rw [h3, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact h2.trans_eq (by ring)
  · filter_upwards [hn] with d h1 i
    have h2 := ((doublingCoordinateDifference_abs_le _ _).2.2.2.2.1 i).trans h1
    rwa [show doublingOffset (regularPolygonDoublingCoordinates γ b) i = 0 from rfl, sub_zero] at h2


end Steklov.Realization.Analytic
