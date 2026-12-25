module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.ArticleStackingGapEstimate
public import SteklovLean.Realization.Finite.PolygonLogRegularValue

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

@[expose] public section

/-! **lem:continuity: the numbers of the stacking bridges are continuous in the force.** The phases and heights are `psi (1/s, f)`. The waists, the angles and the growth coefficients of the sheets are smooth functions of them, and the
exact force equations give the slopes of the half gaps as explicit functions of the waists and of the force. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {n : ℕ → ℕ} {m : ℕ}

/-- The phases and heights of the stacking for the force `f`. -/
def stackInput (psi : ℝ × StackingFinitePhases n m → StackingFinitePhases n m × StackingHeightVariables n m) (τ : ℝ) (f : StackingFinitePhases n m) : StackingNormalizedHeightInput n m :=
  (1 / |Real.log τ|, psi (1 / |Real.log τ|, f))

/-- **The phases and heights are continuous in the force** on a ball that does not depend on `τ`. -/
theorem stackInput_continuousOn {psi : ℝ × StackingFinitePhases n m → StackingFinitePhases n m × StackingHeightVariables n m} (hs : ContDiffAt ℝ ∞ psi 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ContinuousOn (stackInput psi τ) (closedBall 0 r) := by
  have h1 : ContDiffAt ℝ 1 psi 0 := hs.of_le (by exact_mod_cast le_top)
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (by simp))
  have lim : Tendsto (fun τ : ℝ => 1 / |Real.log τ|) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop.const_mul 1
    simpa [Function.comp_def, one_div] using h
  refine ⟨ε / 2, by positivity, ?_⟩
  filter_upwards [lim.eventually (Metric.ball_mem_nhds 0 hε)] with τ hτ f hf
  have hd : dist ((1 / |Real.log τ|, f) : ℝ × StackingFinitePhases n m) 0 < ε := by
    rw [Prod.dist_eq]
    exact max_lt hτ ((mem_closedBall.mp hf).trans_lt (by linarith))
  have c : ContinuousAt psi (1 / |Real.log τ|, f) := (ball hd).continuousAt
  exact (continuousAt_const.prodMk (c.comp (f := fun f : StackingFinitePhases n m => ((1 / |Real.log τ|, f) : ℝ × StackingFinitePhases n m)) (by fun_prop))).continuousWithinAt

/-- A row of the finite chart is continuous in the phases and heights. -/
theorem stackingRow_continuous (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (r : Fin (m + 2 + 1)) : Continuous fun p : StackingNormalizedHeightInput n m => (stackingNormalizedHeightEmbedding n m v p).2 r :=
  (continuous_apply r).comp (continuous_snd.comp (stackingNormalizedHeightEmbedding_contDiff n m v).continuous)

/-- The waists are continuous in the phases and heights. -/
theorem stackingPhysicalWaist_continuous (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) :
    Continuous fun p : StackingNormalizedHeightInput n m => stackingPhysicalWaist n m v q τ p r k := by
  unfold stackingPhysicalWaist stackingHeightChartXi
  split
  · rename_i h
    exact continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp (continuous_fst.mul ((continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp (stackingRow_continuous v ⟨r, h⟩)))))))
  · fun_prop

theorem stackingPhysicalHeightOffset_continuous (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (r : ℕ) : Continuous fun p : StackingNormalizedHeightInput n m => stackingPhysicalHeightOffset n m v p r := by
  unfold stackingPhysicalHeightOffset
  split
  · rename_i h
    exact continuous_fst.comp (stackingRow_continuous v ⟨r, h⟩)
  · fun_prop

/-- The growth coefficients of the sheets are continuous in the phases and heights. -/
theorem stackingPhysicalRadialGrowth_continuous (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (ell : ℕ) (rho : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    Continuous fun p : StackingNormalizedHeightInput n m => stackingPhysicalRadialGrowth ell rho (stackingPhysicalHeightOffset n m v p) s k := by
  have e := stackingPhysicalHeightOffset_continuous (n := n) (m := m) v
  unfold stackingPhysicalRadialGrowth stackingGrowthFromHeights stackingGrowthPrimitive stackingPhysicalHalfHeights
  fun_prop

/-- The real lifts of the angles are continuous in the phases and heights. -/
theorem stackingHeightChartAngle_continuous (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) :
    Continuous fun p : StackingNormalizedHeightInput n m => stackingHeightChartAngle (stackingHeightSourceCount n) (m + 2) r k (stackingNormalizedHeightEmbedding n m v p) := by
  unfold stackingHeightChartAngle
  split
  · rename_i h
    exact (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp (stackingRow_continuous v ⟨r, h⟩)))
  · fun_prop

theorem stackingNativePrescribedForce_continuous (e) : Continuous fun f : StackingFinitePhases n m => stackingNativePrescribedForce n m f e :=
   (continuous_apply e.2).comp ((continuous_apply (stackingNativeBridgeIndex n m e)).comp continuous_subtype_val)

/-- **The slopes of the half gaps are continuous in the force**: by the exact force equations they are `w f / (4/5)`, with the reaction force at the first bridge. -/
theorem stackGapSlope_continuousOn (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {q τ : ℝ} (hq : 0 < q) (hτ : 0 < τ) {s : Set (StackingFinitePhases n m)} {z : StackingFinitePhases n m → StackingNormalizedHeightInput n m} (hz : ContinuousOn z s)
    (ex : ∀ f ∈ s, stackingPhysicalExactEquations n m v q τ |Real.log τ| (z f) f) (i : Fin (m + 1)) (j : Fin (n i.val + 1)) :
    ContinuousOn (fun f => stackGapSlope (m + 2) (stackingPhysicalAngle n m v (z f)) (stackingPhysicalWaist n m v q τ (z f))
      (stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v (z f)) |Real.log τ|) (i.val + 1) j) s := by
  have w (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) : ContinuousOn (fun f => stackingPhysicalWaist n m v q τ (z f) r k) s := (stackingPhysicalWaist_continuous v q τ r k).comp_continuousOn hz
  unfold stackGapSlope
  refine ((w (i.val + 1) j).mul ?_).div_const _
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    refine ContinuousOn.congr ?_ fun f hf => (ex f hf).2.2
    refine (((w 1 0).pow 2).inv₀ fun f _ => ?_).neg.mul (continuousOn_finsetSum _ fun e _ => ((w e.1.val e.2).pow 2).mul (stackingNativePrescribedForce_continuous e).continuousOn)
    exact pow_ne_zero 2 (mul_pos hτ (mul_pos (pow_pos hq _) (Real.exp_pos _))).ne'
  · refine ContinuousOn.congr ?_ fun f hf => (ex f hf).2.1 i j h
    exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)).continuousOn

/-- The trace of an interface field at a moving point of the edge and its angular derivative are continuous, as long as the point stays away from the poles. -/
theorem interface_trace_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X} (ell : ℕ) (N : ℕ → ℕ) {θ w : X → (i : ℕ) → Fin (N i) → ℝ} (hθ : ∀ i j, ContinuousOn (fun x => θ x i j) s) (hw : ∀ i j, ContinuousOn (fun x => w x i j) s)
    {t : X → ℝ} (ht : ContinuousOn t s) (i : ℕ) (sep : ∀ x ∈ s, 0 < i ∧ i < ell → ∀ j, (t x : Real.Angle) ≠ (θ x i j : Real.Angle)) :
    ContinuousOn (fun x => stackingInterfaceField ell N (fun r k => (θ x r k : Real.Angle)) (w x) i (boundaryCylinderPoint (4/5) (t x : Real.Angle))) s ∧
    ∃ g : X → ℝ, ContinuousOn g s ∧ ∀ x ∈ s, HasDerivAt (fun φ : ℝ => stackingInterfaceField ell N (fun r k => (θ x r k : Real.Angle)) (w x) i (boundaryCylinderPoint (4/5) ((t x : Real.Angle) + (φ : Real.Angle)))) (g x) 0 := by
  by_cases hi : 0 < i ∧ i < ell
  · have ne (x) (hx : x ∈ s) (j) : ((t x - θ x i j : ℝ) : Real.Angle) ≠ 0 := by
      rw [Real.Angle.coe_sub]
      exact sub_ne_zero.mpr (sep x hx hi j)
    have sm (x) (hx : x ∈ s) (j) := boundaryArticleKernel_contDiffAt_native (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num) (ne x hx j)
    constructor
    · simp only [stackingInterfaceField, ite_eq_left hi]
      refine continuousOn_finsetSum _ fun j _ => (hw i j).mul ?_
      refine ContinuousOn.congr (f := fun x => boundaryArticleKernel (4 / 5) (t x - θ x i j)) (fun x hx => ?_) fun x hx => boundaryOtherSource_value_real_difference (by norm_num) (by norm_num) _ _ (sep x hx hi j)
      exact (sm x hx j).continuousAt.comp_continuousWithinAt (f := fun x => t x - θ x i j) ((ht x hx).sub (hθ i j x hx))
    · refine ⟨fun x => ∑ j, w x i j * deriv (boundaryArticleKernel (4 / 5)) (t x - θ x i j), continuousOn_finsetSum _ fun j _ => (hw i j).mul fun x hx => ?_, fun x hx => ?_⟩
      · exact ((sm x hx j).derivWithin (m := ∞) (by simp)).continuousAt.comp_continuousWithinAt (f := fun x => t x - θ x i j) ((ht x hx).sub (hθ i j x hx))
      · have h := stackingInterfaceField_trace_hasDerivAt ell N (fun r k => (θ x r k : Real.Angle)) (w x) i (t x : Real.Angle) (sep x hx)
        simp only [ite_eq_left hi, stackingKernel_deriv_real_lifts] at h
        exact h
  · simp only [stackingInterfaceField, ite_eq_right hi]
    exact ⟨continuousOn_const, fun _ => 0, continuousOn_const, fun x _ => hasDerivAt_const _ _⟩

theorem stackMiddle_eq {ell : ℕ} {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (w : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) (i : ℕ) (j : Fin (N i)) :
    stackMiddle a (stackingSheetField ell N a w α) i j = ((α i + α (i + 1)) * upsilon (4 / 5) (Real.artanh (4 / 5)) + stackingInterfaceField ell N a w (i - 1) (boundaryCylinderPoint (4 / 5) (a i j)) -
      stackingInterfaceField ell N a w (i + 1) (boundaryCylinderPoint (4 / 5) (a i j))) / 2 := by
  simp only [stackMiddle, stackingSheetField, Nat.add_sub_cancel]
  change (_ * upsilon (4 / 5) (Real.artanh (4 / 5)) + _ - _ + (_ * upsilon (4 / 5) (Real.artanh (4 / 5)) + _ - _)) / 2 = _
  ring

/-- **The middle heights and the middle slopes at the stacking bridges are continuous in the force.** -/
theorem stackMiddle_continuousOn (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {q τ d : ℝ} (hd : 0 < d) {X : Type*} [TopologicalSpace X] {s : Set X} {z : X → StackingNormalizedHeightInput n m} (hz : ContinuousOn z s)
    (sep : ∀ f ∈ s, stackingPhaseMetricSeparated n m v (z f).2.1 d) (i : ℕ) (hi : 0 < i ∧ i < m + 2) (j : Fin (stackingHeightSourceCount n i)) :
    let u := fun f => stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v (z f)) (stackingPhysicalWaist n m v q τ (z f))
      (stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v (z f)) |Real.log τ|)
    ContinuousOn (fun f => stackMiddle (stackingPhysicalAngle n m v (z f)) (u f) i j) s ∧ ContinuousOn (fun f => stackMiddleSlope (stackingPhysicalAngle n m v (z f)) (u f) i j) s := by
  intro u
  let θ (f : X) (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) := stackingHeightChartAngle (stackingHeightSourceCount n) (m + 2) r k (stackingNormalizedHeightEmbedding n m v (z f))
  have hθ (r) (k : Fin (stackingHeightSourceCount n r)) : ContinuousOn (fun f => θ f r k) s := (stackingHeightChartAngle_continuous v r k).comp_continuousOn hz
  have hw (r) (k : Fin (stackingHeightSourceCount n r)) : ContinuousOn (fun f => stackingPhysicalWaist n m v q τ (z f) r k) s := (stackingPhysicalWaist_continuous v q τ r k).comp_continuousOn hz
  have hα (k : ℕ) : ContinuousOn (fun f => stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v (z f)) |Real.log τ| k) s :=
    (stackingPhysicalRadialGrowth_continuous v (m + 2) _ _ k).comp_continuousOn hz
  obtain ⟨p1, r, hr, dr⟩ := interface_trace_continuousOn (m + 2) (stackingHeightSourceCount n) hθ hw (hθ i j) (i - 1) fun f hf h k => stackingPhysicalAngle_prev_ne n m v (z f) d hd (sep f hf) i hi h j k
  obtain ⟨p2, r', hr', dr'⟩ := interface_trace_continuousOn (m + 2) (stackingHeightSourceCount n) hθ hw (hθ i j) (i + 1) fun f hf h k => stackingPhysicalAngle_next_ne n m v (z f) d hd (sep f hf) i hi h j k
  constructor
  · refine ContinuousOn.congr ((((((hα i).add (hα (i + 1))).mul_const (upsilon (4 / 5) (Real.artanh (4 / 5)))).add p1).sub p2).div_const 2) fun f hf => ?_
    exact stackMiddle_eq (stackingPhysicalAngle n m v (z f)) (stackingPhysicalWaist n m v q τ (z f)) _ i j
  · refine ContinuousOn.congr (((hr.sub hr').div_const 2).div_const (4 / 5)) fun f hf => ?_
    unfold stackMiddleSlope
    congr 1
    refine HasDerivAt.deriv ?_
    have H := (((hasDerivAt_const (0 : ℝ) ((stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v (z f)) |Real.log τ| i +
      stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v (z f)) |Real.log τ| (i + 1)) * upsilon (4 / 5) (Real.artanh (4 / 5)))).add (dr f hf)).sub (dr' f hf)).div_const 2
    rw [zero_add] at H
    refine H.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [stackMiddleTrace, u, stackingSheetField, Nat.add_sub_cancel, Pi.sub_apply, Pi.add_apply, boundaryCylinderPoint]
    unfold θ stackingPhysicalAngle
    ring


end Steklov.Realization.Analytic
