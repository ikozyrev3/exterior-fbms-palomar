module

public import SteklovLean.Realization.Finite.BoundaryKernelAngularIntegral
public import SteklovLean.Realization.Finite.BoundaryKernelDiagonalSeries
public import SteklovLean.Realization.Finite.BoundaryKernelParameterLimit

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The ACTUAL regular correction is jointly continuous in index and
angle even AT THE POLE. A proved local 1/n^2 majorant controls the original
coefficient difference uniformly; no continuity of a candidate diagonal is assumed. -/
theorem boundaryKernelRegularCorrection_joint_continuousAt {a theta : ℝ} (ha : -1 < a) :
    ContinuousAt (fun p : ℝ × ℝ => boundaryKernelRegularCorrection p.1 p.2) (a,theta) := by
  let C := fun b : ℝ => |b| / min 1 (1 + b)
  have hm : min 1 (1 + a) ≠ 0 := (lt_min (by norm_num : (0 : ℝ) < 1) (by linarith)).ne'
  have hC : ContinuousAt (fun p : ℝ × ℝ => C p.1) (a,theta) := by
    dsimp [C]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact hm
  let S := {p : ℝ × ℝ | -1 < p.1 ∧ C p.1 < C a + 1}
  have hS : S ∈ 𝓝 ((a,theta) : ℝ × ℝ) := by
    filter_upwards [(continuousAt_fst (p := (a,theta))).tendsto.eventually_const_lt ha,
      hC.tendsto.eventually_lt_const (lt_add_one (C a))] with p hp hCp
    exact ⟨hp,hCp⟩
  have hs : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ∑' k : ℕ, boundaryKernelDiagonalTerm p.1 p.2 k) S := by
    apply continuousOn_tsum (u := fun k : ℕ => (C a + 1) * (1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))))
    · intro k
      unfold boundaryKernelDiagonalTerm
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro p hp
        apply mul_ne_zero (by positivity)
        have hk := Nat.cast_nonneg (α := ℝ) k
        have hp' : -1 < p.1 := hp.1
        have hh : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + p.1 := by push_cast; linarith
        exact hh.ne'
    · exact hs.mul_left _
    · intro k p hp
      apply (boundaryKernelDiagonalTerm_norm_bound hp.1 p.2 k).trans
      exact mul_le_mul_of_nonneg_right hp.2.le (by positivity)
  exact hcont.continuousAt hS

/-- Canonical regular diagonal of the ORIGINAL centered article kernel,
defined by its actual punctured logarithmic limit rather than its desired value. -/
def boundaryArticleRegularDiagonal (c : ℝ) : ℝ :=
  limUnder (𝓝[≠] (0 : ℝ)) (fun theta : ℝ => boundaryArticleKernel c theta -
    c / (2 * criticality c) - Real.log |theta|)

/-- Genuine punctured regularization of the article kernel on its full
original annulus parameter range. -/
theorem boundaryArticleRegularDiagonal_hasLimit {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Tendsto (fun theta : ℝ => boundaryArticleKernel c theta - c / (2 * criticality c) - Real.log |theta|)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) *
        (boundaryKernelRegularCorrection (c - Real.sqrt (1 - c ^ 2)) 0 +
         boundaryKernelRegularCorrection (c + Real.sqrt (1 - c ^ 2)) 0))) := by
  obtain ⟨hm,hp⟩ := boundaryShiftKernel_indices hc hc1
  have hh := ((boundaryShiftKernel_log_diagonal_limit hm).add
    (boundaryShiftKernel_log_diagonal_limit hp)).const_mul (1 / 2 : ℝ)
  convert hh using 1
  funext theta
  unfold boundaryArticleKernel
  ring

theorem boundaryArticleRegularDiagonal_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    boundaryArticleRegularDiagonal c = (1 / 2 : ℝ) *
      (boundaryKernelRegularCorrection (c - Real.sqrt (1 - c ^ 2)) 0 +
       boundaryKernelRegularCorrection (c + Real.sqrt (1 - c ^ 2)) 0) :=
  (boundaryArticleRegularDiagonal_hasLimit hc hc1).limUnder_eq

/-- Canonical regular diagonal of the ORIGINAL limiting K_*. -/
def boundaryStarRegularDiagonal : ℝ :=
  limUnder (𝓝[≠] (0 : ℝ)) (fun theta : ℝ => boundaryStarKernel theta - Real.log |theta|)

theorem boundaryStarRegularDiagonal_hasLimit :
    Tendsto (fun theta : ℝ => boundaryStarKernel theta - Real.log |theta|)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) *
        (boundaryKernelRegularCorrection 0 0 + boundaryKernelRegularCorrection (Real.sqrt 2) 0))) := by
  have hh := ((boundaryShiftKernel_log_diagonal_limit (by norm_num : (-1 : ℝ) < 0)).add
    (boundaryShiftKernel_log_diagonal_limit
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Real.sqrt_nonneg (2 : ℝ))))).const_mul (1 / 2 : ℝ)
  convert hh using 1
  funext theta
  unfold boundaryStarKernel
  ring

theorem boundaryStarRegularDiagonal_eq :
    boundaryStarRegularDiagonal = (1 / 2 : ℝ) *
      (boundaryKernelRegularCorrection 0 0 + boundaryKernelRegularCorrection (Real.sqrt 2) 0) :=
  boundaryStarRegularDiagonal_hasLimit.limUnder_eq

/-- The actual regular diagonals converge for the EXACT source profile
c(d), including its genuinely negative lower index. -/
theorem boundaryArticleRegularDiagonal_critical_limit :
    Tendsto (fun d : ℝ => boundaryArticleRegularDiagonal (realizationCriticalParameter d))
      (𝓝[>] (0 : ℝ)) (𝓝 boundaryStarRegularDiagonal) := by
  have hc : Continuous realizationCriticalParameter := by unfold realizationCriticalParameter; fun_prop
  have hm : Continuous (fun d => realizationCriticalParameter d - Real.sqrt (1 - realizationCriticalParameter d ^ 2)) := by fun_prop
  have hp : Continuous (fun d => realizationCriticalParameter d + Real.sqrt (1 - realizationCriticalParameter d ^ 2)) := by fun_prop
  have hmi := (hm.continuousAt (x := 0)).tendsto.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
  have hpi := (hp.continuousAt (x := 0)).tendsto.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
  rw [realizationCriticalParameter_zero_indices.1] at hmi
  rw [realizationCriticalParameter_zero_indices.2] at hpi
  have hRm := (boundaryKernelRegularCorrection_joint_continuousAt (a := 0) (theta := 0) (by norm_num)).tendsto.comp hmi
  have hRp := (boundaryKernelRegularCorrection_joint_continuousAt (a := Real.sqrt 2) (theta := 0)
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Real.sqrt_nonneg _))).tendsto.comp hpi
  rw [boundaryStarRegularDiagonal_eq]
  have hlim : Tendsto (fun d : ℝ => (1 / 2 : ℝ) *
      (boundaryKernelRegularCorrection (realizationCriticalParameter d - Real.sqrt (1 - realizationCriticalParameter d ^ 2)) 0 +
       boundaryKernelRegularCorrection (realizationCriticalParameter d + Real.sqrt (1 - realizationCriticalParameter d ^ 2)) 0))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) *
        (boundaryKernelRegularCorrection 0 0 + boundaryKernelRegularCorrection (Real.sqrt 2) 0))) :=
    ((hRm.add hRp).const_mul (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with d hd0 hd1
  have hp' := realizationCriticalParameter_mem_Ioo (show d ∈ Set.Ioo (0 : ℝ) 1 from ⟨hd0,hd1⟩)
  exact (boundaryArticleRegularDiagonal_eq hp'.1 hp'.2).symm


end SteklovLean.Realization.Finite


