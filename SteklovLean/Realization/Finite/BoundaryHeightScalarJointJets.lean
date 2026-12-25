module

public import SteklovLean.Realization.Finite.BoundaryMatchingLogJets
public import SteklovLean.Realization.Finite.BoundaryRegularDiagonalNative
public import SteklovLean.Realization.Finite.CriticalDoublingCoordinates

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Compactness controls every genuine joint jet of a smooth factor times a
scalar error coefficient, at an arbitrary nonnegative source scale. -/
theorem compactSmoothScalarCoefficient_joint_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) {a scale : ℝ → ℝ}
    (hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ scale d)
    (ha : ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, |a d| ≤ A*scale d)
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y => a d*g y) x‖ ≤ C*scale d := by
  have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n g x‖) K := by
    intro x hx
    exact ((hg.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  obtain ⟨A,hA,hbound⟩ := ha
  refine ⟨A*(max B 0+1),by positivity,?_⟩
  filter_upwards [hbound,hscale] with d hd hs
  intro x hx
  change ‖iteratedFDeriv ℝ n (fun y => a d • g y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hg.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by simp)),
    norm_smul,Real.norm_eq_abs]
  have hb : ‖iteratedFDeriv ℝ n g x‖ ≤ max B 0+1 :=
    (hB (mem_image_of_mem _ hx)).trans (by linarith [le_max_left B 0])
  have hh := mul_le_mul hd hb (norm_nonneg _) (mul_nonneg hA.le hs)
  exact hh.trans_eq (by ring)

/-- ORIGINAL native self-diagonal contribution to the boundary height error,
with its variable source waist and actual regularized field value. -/
def doublingBoundarySelfHeightError {I J : Type*} (d : ℝ) (j : J)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  doublingBoundaryWeight y j*(d*boundaryCylinderPoleRegularPart (realizationCriticalParameter d)
    (doublingBoundaryAngle y j : AddCircle (2*Real.pi))
    (boundaryCylinderPoint (realizationCriticalParameter d)
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi)))-realizationCriticalParameter 0/2)

/-- All JOINT original-coordinate self-diagonal height jets are O(d) on
arbitrary compact carriers; angular constancy is derived from the actual regular part. -/
theorem doublingBoundarySelfHeightError_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (j : J)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBoundarySelfHeightError d j) x‖ ≤ C*d := by
  let a := fun d : ℝ => d*boundaryCylinderPoleRegularPart (realizationCriticalParameter d)
    (0 : AddCircle (2*Real.pi)) (boundaryCylinderPoint (realizationCriticalParameter d) 0)-
      realizationCriticalParameter 0/2
  have ha : ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, |a d| ≤ A*d := by
    obtain ⟨A,hA,hbound⟩ := criticalBoundaryRegularPart_self_linear_rate
    exact ⟨A,hA,hbound.mono (fun d hd => hd 0)⟩
  have hg : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) univ := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    exact hh.contDiffWithinAt
  have hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ d := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact le_of_lt hd
  obtain ⟨C,hC,hbound⟩ := compactSmoothScalarCoefficient_joint_rate isOpen_univ hK (subset_univ K) hg
    hscale ha n
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hdhalf
  intro x hx
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have he : doublingBoundarySelfHeightError d j =
      (fun y : FiniteDoublingCoordinates I J => a d*doublingBoundaryWeight y j) := by
    funext y
    dsimp only [doublingBoundarySelfHeightError,a]
    rw [boundaryCylinderPoleRegularPart_self_eq hc.1 hc.2,
      boundaryCylinderPoleRegularPart_self_eq hc.1 hc.2]
    ring
  rw [he]
  exact hd x hx

/-- All genuine JOINT coordinate jets of the original boundary matching
logarithm have the stronger O(d) rate on any compact positive-waist carrier. -/
theorem boundaryMatchingLog_joint_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (j : J)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, 0 < doublingBoundaryWeight x j) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        d*doublingBoundaryWeight y j*Real.log
          (2*realizationCriticalParameter d/doublingBoundaryWeight y j)) x‖ ≤ C*d := by
  let U : Set (FiniteDoublingCoordinates I J) := {y | 0 < doublingBoundaryWeight y j}
  have hweight : Continuous (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) := by
    unfold doublingBoundaryWeight; fun_prop
  have hU : IsOpen U := isOpen_Ioi.preimage hweight
  have hg : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) U := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    exact hh.contDiffWithinAt
  have he : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      doublingBoundaryWeight y j*Real.log (doublingBoundaryWeight y j)) U := by
    intro x hx
    exact ((hg.contDiffAt (hU.mem_nhds hx)).mul
      ((hg.contDiffAt (hU.mem_nhds hx)).log (ne_of_gt hx))).contDiffWithinAt
  have hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ d := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact le_of_lt hd
  have ha : ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      |d*Real.log (2*realizationCriticalParameter d)| ≤ A*d := by
    let A := |Real.log (2*realizationCriticalParameter 0)|+1
    have hA : 0 < A := by dsimp [A]; positivity
    refine ⟨A,hA,?_⟩
    have ht : Tendsto (fun d : ℝ => |Real.log (2*realizationCriticalParameter d)|)
        (𝓝[>] 0) (𝓝 |Real.log (2*realizationCriticalParameter 0)|) :=
      criticalBoundaryScale_log_continuousAt_zero.abs.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually_lt_const (show |Real.log (2*realizationCriticalParameter 0)| < A by dsimp [A]; linarith),
      self_mem_nhdsWithin] with d hd hdpos
    rw [abs_mul,abs_of_pos (show 0 < d from hdpos)]
    nlinarith only [mul_le_mul_of_nonneg_left hd.le (le_of_lt hdpos)]
  have hb : ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, |d| ≤ A*d := by
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    simp only [abs_of_pos (show 0 < d from hd),one_mul,le_refl]
  obtain ⟨Ca,hCa,harate⟩ := compactSmoothScalarCoefficient_joint_rate hU hK hpos hg hscale ha n
  obtain ⟨Cb,hCb,hbrate⟩ := compactSmoothScalarCoefficient_joint_rate hU hK hpos he hscale hb n
  refine ⟨Ca+Cb,add_pos hCa hCb,?_⟩
  filter_upwards [harate,hbrate,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hda hdb hdpos hdhalf
  intro x hx
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hsplit : (fun y : FiniteDoublingCoordinates I J => d*doublingBoundaryWeight y j*
      Real.log (2*realizationCriticalParameter d/doublingBoundaryWeight y j)) =ᶠ[𝓝 x]
      (fun y => (d*Real.log (2*realizationCriticalParameter d))*doublingBoundaryWeight y j-
        d*(doublingBoundaryWeight y j*Real.log (doublingBoundaryWeight y j))) := by
    filter_upwards [hweight.continuousAt.eventually (Ioi_mem_nhds (hpos x hx))] with y hy
    rw [Real.log_div (mul_ne_zero (by norm_num) hc.1.ne') (ne_of_gt hy)]
    ring
  have h1 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      (d*Real.log (2*realizationCriticalParameter d))*doublingBoundaryWeight y j) x :=
    contDiffAt_const.mul (hg.contDiffAt (hU.mem_nhds (hpos x hx)))
  have h2 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      d*(doublingBoundaryWeight y j*Real.log (doublingBoundaryWeight y j))) x :=
    contDiffAt_const.mul (he.contDiffAt (hU.mem_nhds (hpos x hx)))
  rw [(hsplit.iteratedFDeriv ℝ n).eq_of_nhds,
    fun_iteratedFDeriv_sub_apply (f := fun y => (d*Real.log (2*realizationCriticalParameter d))*doublingBoundaryWeight y j)
      (g := fun y => d*(doublingBoundaryWeight y j*Real.log (doublingBoundaryWeight y j)))
      (h1.of_le (by simp)) (h2.of_le (by simp))]
  exact (norm_sub_le _ _).trans ((add_le_add (hda x hx) (hdb x hx)).trans_eq (by ring))

end SteklovLean.Realization.Finite


