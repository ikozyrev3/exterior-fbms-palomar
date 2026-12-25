module

public import SteklovLean.Realization.Finite.ArticleStackingMiddle

@[expose] public section

/-! Uniform actual angular derivatives of the cancelled middle field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem stack_kernel_deriv_bound {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ v w : Real.Angle, ε ≤ angleChord (w-v) →
      |deriv (boundaryArticleKernel (4/5)) (w.toReal - v.toReal)| ≤ K := by
  let S := Set.Icc (-2*Real.pi) (2*Real.pi) ∩ {t : ℝ | ε ≤ angleChord (t : Real.Angle)}
  have hs : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le continuous_const (angleChord_continuous.comp (by fun_prop)))
  have h : ContinuousOn (deriv (boundaryArticleKernel (4/5))) S := by
    intro t ht
    have hn : (t : Real.Angle) ≠ 0 := by
      intro e
      have hh : ε ≤ angleChord (t : Real.Angle) := ht.2
      rw [e,angleChord_zero] at hh
      exact he.not_ge hh
    exact ((boundaryArticleKernel_contDiffAt_native (by norm_num : (0:ℝ)<4/5)
      (by norm_num) hn).derivWithin (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := hs.exists_bound_of_continuousOn h
  refine ⟨max K 1,by positivity,?_⟩
  intro v w hv
  rw [← Real.norm_eq_abs]
  apply le_trans (hK _ _) (le_max_left _ _)
  constructor
  · have h₁ := abs_le.mp (Real.Angle.abs_toReal_le_pi v)
    have h₂ := abs_le.mp (Real.Angle.abs_toReal_le_pi w)
    constructor <;> linarith
  change ε ≤ angleChord ((w.toReal - v.toReal : ℝ) : Real.Angle)
  simpa using hv

theorem stack_interface_slope {ell i : ℕ} {N : ℕ → ℕ}
    {a : (i : ℕ) → Fin (N i) → Real.Angle} {w : (i : ℕ) → Fin (N i) → ℝ}
    {ε L K : ℝ} (he : 0 < ε) (hL : 0 ≤ L) (hK : 0 < K)
    (hk : ∀ v u : Real.Angle, ε ≤ angleChord (u-v) →
      |deriv (boundaryArticleKernel (4/5)) (u.toReal-v.toReal)| ≤ K)
    (hm : stackMass ell N w L) (θ : Real.Angle)
    (ha : stackAway ell N a ε i (boundaryCylinderPoint (4/5) θ)) :
    ∃ r : ℝ, |r| ≤ L*K ∧ HasDerivAt (fun t : ℝ => stackingInterfaceField ell N a w i
      (boundaryCylinderPoint (4/5) (θ + (t : Real.Angle)))) r 0 := by
  have sep (hi : 0 < i ∧ i < ell) (j) : ε ≤ angleChord (θ - a i j) := by
    have h := ha hi j
    change ε ≤ |Real.artanh (4/5) - Real.artanh (4/5)| + angleChord (θ-a i j) at h
    simpa using h
  have ne (hi : 0 < i ∧ i < ell) (j) : θ ≠ a i j := by
    intro eq
    have h := sep hi j
    rw [eq,sub_self,angleChord_zero] at h
    exact he.not_ge h
  refine ⟨_,?_,stackingInterfaceField_trace_hasDerivAt ell N a w i θ ne⟩
  split
  · rename_i hi
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (hm i hi) hK.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hk _ _ (sep hi j)) (abs_nonneg _)
  rw [abs_zero]
  positivity

def stackMiddleTrace {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (u : ℕ → stackCylinder → ℝ) (i : ℕ) (j : Fin (N i)) (t : ℝ) :=
  let x := boundaryCylinderPoint (4/5) (a i j + (t : Real.Angle))
  (u i x + u (i+1) x)/2

def stackMiddleSlope {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (u : ℕ → stackCylinder → ℝ) (i : ℕ) (j : Fin (N i)) :=
  deriv (stackMiddleTrace a u i j) 0 / (4/5)

theorem stack_middle_slope (n : ℕ → ℕ) (m : ℕ) {d κ : ℝ} (hd : 0 < d) (hk : 0 < κ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ i, 0 < i ∧ i < m+2 → ∀ j,
        HasDerivAt (fun t : ℝ => stackMiddleTrace a u i j (t/(4/5))) (stackMiddleSlope a u i j) 0 ∧
        |stackMiddleSlope a u i j| ≤ κ * Real.sqrt τ := by
  obtain ⟨K,hK,bound⟩ := stack_kernel_deriv_bound (by positivity : 0 < d/3)
  have hN := stackSize_pos n m
  let A := stackSize n m * Real.exp 1 * K
  have hA : 0 < A := by unfold A; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    hr.eventually_lt_const (by positivity : 0 < κ * (4/5) / A)] with τ ht ht1 small
  change 0 < τ at ht
  intro v q z hq hq1 hs sep data α a u i hi j
  obtain ⟨mass,_⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  obtain ⟨hm,hp⟩ := stack_mark_away sep (by linarith : 3*(d/3) ≤ d) i hi j
  obtain ⟨r,br,dr⟩ := stack_interface_slope (by positivity) (by positivity) hK bound mass (a i j) hm
  obtain ⟨s,bs,ds⟩ := stack_interface_slope (by positivity) (by positivity) hK bound mass (a i j) hp
  have der : HasDerivAt (stackMiddleTrace a u i j) ((r-s)/2) 0 := by
    have H := (((hasDerivAt_const (0:ℝ) ((α i+α (i+1))*upsilon (4/5) (Real.artanh (4/5)))).add
      dr).sub ds).div_const 2
    rw [zero_add] at H
    apply H.congr_of_eventuallyEq
    filter_upwards with t
    simp only [stackMiddleTrace,u,stackingSheetField,Nat.add_sub_cancel,Pi.sub_apply,
      Pi.add_apply,boundaryCylinderPoint]
    ring
  unfold stackMiddleSlope
  rw [der.deriv]
  constructor
  · have D := (hasDerivAt_id' (0:ℝ)).div_const (4/5)
    have E := der
    rw [show (0:ℝ) = 0/(4/5) by norm_num] at E
    simpa only [Function.comp_def,div_eq_mul_inv,one_mul] using E.comp 0 D
  rw [lt_div_iff₀ hA] at small
  have b := mul_le_mul_of_nonneg_right small.le (Real.sqrt_nonneg τ)
  unfold A at b
  ring_nf at b
  rw [Real.sq_sqrt ht.le] at b
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<4/5)]
  linarith [abs_sub r s]


end SteklovLean.Realization.Finite.BridgeScale
