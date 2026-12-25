module

public import SteklovLean.Realization.Analytic.DoublingNecks
public import SteklovLean.Realization.Analytic.StackingGlued
public import SteklovLean.Realization.Analytic.StackingMiddleContinuity
public import SteklovLean.Realization.Assembly.StackingGapForce

@[expose] public section

/-! # The half necks of the stackings as functions of the phases and heights

**rem:continuity**, first part for the stackings. Near a point `x₀` of a family of phases and heights and near a point of the neck, the
chart `stackingHalfNeck` of the bridge `(i, j)` is one function of finitely many numbers `neckVector` and the point; it has six
derivatives up to the edges, and the numbers are continuous in the parameter of the family. The parameter space is arbitrary; for the
stackings it is the ball of the forces. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic SteklovLean.Realization.Finite.BridgeTail Jets Collar
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ → ℕ} {m : ℕ}

/-- The real lifts of the angles of the bridges. -/
def heightAngle (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) : ℝ :=
  stackingHeightChartAngle (stackingHeightSourceCount n) (m + 2) r k (stackingNormalizedHeightEmbedding n m v z)

/-- The growths of the sheets. -/
def heightGrowth (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) : ℕ → ℝ :=
  stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|

/-- The heights of the sheets. -/
def heightSheets (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) : ℕ → stackCylinder → ℝ :=
  stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v z) (stackingPhysicalWaist n m v q τ z) (heightGrowth v q τ z)

/-- The middle height and the middle slope at the bridge `(i, j)`. -/
def heightCentre (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) : ℝ × ℝ :=
  (stackMiddle (stackingPhysicalAngle n m v z) (heightSheets v q τ z) i j, stackMiddleSlope (stackingPhysicalAngle n m v z) (heightSheets v q τ z) i j)

/-- The half gap at the bridge `(i, j)`. -/
def heightGap (W : ℝ × ℝ → ℝ × ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) : ℂ → ℝ :=
  stackGap W (m + 2) (stackingPhysicalAngle n m v z) (stackingPhysicalWaist n m v q τ z) (heightGrowth v q τ z) i j

/-- The slope of the half gap at the bridge `(i, j)`. -/
def heightSlope (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) : ℝ :=
  stackGapSlope (m + 2) (stackingPhysicalAngle n m v z) (stackingPhysicalWaist n m v q τ z) (heightGrowth v q τ z) i j

/-- The conditions of the finite problem on the phases and heights. -/
def goodHeights (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ d : ℝ) (z : StackingNormalizedHeightInput n m) : Prop :=
  ‖z.2.2‖ < |Real.log τ| ∧ stackingPhaseMetricSeparated n m v z.2.1 d ∧ stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z

/-- `B` is a middle graph of the bridge `(i, j)` with the estimates of `stackMiddleGraph` and base points smaller than `κ`. -/
def bridgeGraph (W : ℝ × ℝ → ℝ × ℝ) (κ d r₀ A β : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i))
    (B : ℝ → ℝ → ℝ) : Prop :=
  smallMiddleGraph κ d W (m + 2) r₀ (stackingPhysicalAngle n m v z) (stackingPhysicalWaist n m v q τ z) (heightGrowth v q τ z) (heightCentre v q τ z i j).1 (heightCentre v q τ z i j).2 i j B ∧
    halfInnerData A r₀ τ (stackingPhysicalWaist n m v q τ z i j) (heightSlope v q τ z i j) β B (heightGap W v q τ z i j)

/-- The frame of the middle graph. -/
def neckFrame (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) :
    MiddleFrame (middlePoles (stackingHeightSourceCount n) i) :=
  middleFrame (heightAngle v z) (stackingPhysicalWaist n m v q τ z) (heightGrowth v q τ z) (m + 2) (heightCentre v q τ z i j) i j

/-- The data of the half gap. -/
def neckGap (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) :
    LiftedData Empty (Fin (stackingHeightSourceCount n i) ⊕ middlePoles (stackingHeightSourceCount n) i) :=
  stackGapData (heightAngle v z) (stackingPhysicalWaist n m v q τ z) (heightGrowth v q τ z) (m + 2) i j

/-- The numbers `(a, k, 0, c)` of the bridge. -/
def neckNumbers (W : ℝ × ℝ → ℝ × ℝ) (κ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) : ℝ × ℝ × ℝ × ℝ :=
  (stackingPhysicalWaist n m v q τ z i j, articleBridgeMiddleGraphTraceFreeCoefficient fun x y => jointGraph (middleSurface W) κ (neckFrame v q τ i j z, (x, y)), 0, heightSlope v q τ z i j)

/-- The space of all numbers on which the neck of a bridge of the interface `i` depends. -/
abbrev NeckVector (n : ℕ → ℕ) (i : ℕ) : Type :=
  (MiddleFrame (middlePoles (stackingHeightSourceCount n) i) × LiftedData Empty (Fin (stackingHeightSourceCount n i) ⊕ middlePoles (stackingHeightSourceCount n) i)) × (ℝ × ℝ × ℝ × ℝ) × ℝ

/-- All numbers on which the neck depends; the last one is its length. -/
def neckVector (W : ℝ × ℝ → ℝ × ℝ) (κ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) : NeckVector n i :=
  ((neckFrame v q τ i j z, neckGap v q τ i j z), neckNumbers W κ v q τ i j z, cutLength τ (stackingPhysicalWaist n m v q τ z i j))

/-- The half neck of the bridge `(i, j)` with the middle graph `B`. -/
def heightNeck (W : ℝ × ℝ → ℝ × ℝ) (χ ψ : ℝ → ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (B : ℝ → ℝ → ℝ)
    (outer : ℝ → ℝ × ℝ → ℝ) : ℝ × ℝ → ExteriorAmbient :=
  stackingHalfNeck τ χ ψ (cutLength τ (stackingPhysicalWaist n m v q τ z i j)) (stackingPhysicalWaist n m v q τ z i j) (heightSlope v q τ z i j) B (heightGap W v q τ z i j) outer

theorem coe_ne_of_dist {d t a b : ℝ} (h : d < dist (a : Real.Angle) (b : Real.Angle)) (ht : |t| < d) : ((a + t - b : ℝ) : Real.Angle) ≠ 0 := by
  intro e
  have e1 : (a : Real.Angle) - (b : Real.Angle) = ((-t : ℝ) : Real.Angle) := by
    rw [← sub_eq_zero, ← Real.Angle.coe_sub, ← Real.Angle.coe_sub, ← e]
    congr 1
    ring
  rw [dist_eq_norm, e1] at h
  have h2 : ‖((-t : ℝ) : Real.Angle)‖ ≤ ‖(-t : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
  rw [norm_neg, Real.norm_eq_abs] at h2
  linarith

/-- The other poles of the half gap stay away from the pole of the bridge. -/
theorem neckGap_separated (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) {d : ℝ} {z : StackingNormalizedHeightInput n m} (sep : stackingPhaseMetricSeparated n m v z.2.1 d) {i : ℕ} (hi : 0 < i ∧ i < m + 2)
    (j : Fin (stackingHeightSourceCount n i)) (k) (hk : k ≠ .inl j) (t : ℝ) (ht : |t| < min d 3) : (((neckGap v q τ i j z).2.1 (.inl j) + t - (neckGap v q τ i j z).2.1 k : ℝ) : Real.Angle) ≠ 0 := by
  have td : |t| < d := ht.trans_le (min_le_left _ _)
  have t3 : |t| < 3 := ht.trans_le (min_le_right _ _)
  have away : ((heightAngle v z i j + t - (heightAngle v z i j + Real.pi) : ℝ) : Real.Angle) ≠ 0 := by
    intro e
    obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp e
    rw [zsmul_eq_mul] at hn
    obtain ⟨t1, t2⟩ := abs_lt.mp t3
    have hπ := Real.pi_gt_three
    have a1 : (n : ℝ) < 0 := by by_contra h; have h := not_lt.mp h; nlinarith
    have a2 : (-1 : ℝ) < n := by by_contra h; have h := not_lt.mp h; nlinarith
    have b1 : n < 0 := by exact_mod_cast a1
    have b2 : -1 < n := by exact_mod_cast a2
    omega
  rcases k with k | k | k
  · have hne : k ≠ j := fun h => hk (by rw [h])
    refine coe_ne_of_dist (d := d) ?_ td
    exact stack_marks_angle (k := i) sep hi hi (.inr rfl) (.inr rfl) k j fun h => hne (by simpa using h)
  · change ((heightAngle v z i j + t - (if 0 < i - 1 ∧ i - 1 < m + 2 then heightAngle v z (i - 1) k else heightAngle v z i j + Real.pi) : ℝ) : Real.Angle) ≠ 0
    split
    · rename_i h
      exact coe_ne_of_dist (stackingPhysicalAngle_prev_dist n m v z sep i hi h j k) td
    · exact away
  · change ((heightAngle v z i j + t - (if 0 < i + 1 ∧ i + 1 < m + 2 then heightAngle v z (i + 1) k else heightAngle v z i j + Real.pi) : ℝ) : Real.Angle) ≠ 0
    split
    · rename_i h
      refine coe_ne_of_dist (d := d) ?_ td
      rw [dist_comm]
      exact stackingPhysicalAngle_prev_dist n m v z sep (i + 1) h hi k j
    · exact away

/-- The data of the half gap are continuous in the phases and heights. -/
theorem neckGap_continuous (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) : Continuous (neckGap (m := m) v q τ i j) := by
  have hθ (r) (k : Fin (stackingHeightSourceCount n r)) : Continuous fun z : StackingNormalizedHeightInput n m => heightAngle v z r k := stackingHeightChartAngle_continuous v r k
  have hw (r) (k : Fin (stackingHeightSourceCount n r)) : Continuous fun z : StackingNormalizedHeightInput n m => stackingPhysicalWaist n m v q τ z r k := stackingPhysicalWaist_continuous v q τ r k
  have hα (k : ℕ) : Continuous fun z : StackingNormalizedHeightInput n m => heightGrowth v q τ z k := stackingPhysicalRadialGrowth_continuous v (m + 2) _ _ k
  refine Continuous.prodMk (continuous_pi fun e => e.elim) (Continuous.prodMk (continuous_pi fun k => ?_) (Continuous.prodMk (continuous_pi fun e => e.elim) (Continuous.prodMk (continuous_pi fun k => ?_) ?_)))
  · rcases k with k | k | k
    · exact hθ i k
    · by_cases h : 0 < i - 1 ∧ i - 1 < m + 2
      · simp only [Sum.elim_inr, Sum.elim_inl, ite_eq_left h]; exact hθ _ _
      · simp only [Sum.elim_inr, Sum.elim_inl, ite_eq_right h]; exact (hθ _ _).add continuous_const
    · by_cases h : 0 < i + 1 ∧ i + 1 < m + 2
      · simp only [Sum.elim_inr, ite_eq_left h]; exact hθ _ _
      · simp only [Sum.elim_inr, ite_eq_right h]; exact (hθ _ _).add continuous_const
  · rcases k with k | k | k
    · exact hw i k
    · by_cases h : 0 < i - 1 ∧ i - 1 < m + 2
      · simp only [Sum.elim_inr, Sum.elim_inl, ite_eq_left h]; exact ((hw _ _).div_const 2).neg
      · simp only [Sum.elim_inr, Sum.elim_inl, ite_eq_right h]; exact continuous_const
    · by_cases h : 0 < i + 1 ∧ i + 1 < m + 2
      · simp only [Sum.elim_inr, ite_eq_left h]; exact ((hw _ _).div_const 2).neg
      · simp only [Sum.elim_inr, ite_eq_right h]; exact continuous_const
  · exact ((hα _).sub (hα _)).div_const 2

/-- What `heightNeck` is near one point of the family: one function of `neckVector` and the point. -/
def IsNeckFunction {X : Type} [TopologicalSpace X] (W : ℝ × ℝ → ℝ × ℝ) (χ ψ : ℝ → ℝ) (κ κ' d r₀ A β : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (s : Set X) (z : X → StackingNormalizedHeightInput n m)
    (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (x₀ : X) (v₀ : ℝ × ℝ) (N : NeckVector n i × ℝ × ℝ → ExteriorAmbient) : Prop :=
  ContDiffWithinAt ℝ 6 N {y | |y.2.2| ≤ Real.pi / 2} (neckVector W κ v q τ i j (z x₀), v₀) ∧
    ∀ᶠ y : X × ℝ × ℝ in 𝓝[s ×ˢ {p | |p.2| ≤ Real.pi / 2}] (x₀, v₀), ∀ (B : ℝ → ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ), bridgeGraph W κ' d r₀ A β v q τ (z y.1) i j B →
      heightNeck W χ ψ v q τ (z y.1) i j B outer y.2 = N (neckVector W κ v q τ i j (z y.1), y.2)

/-- **The half necks of a bridge depend continuously on the parameter**: the numbers are continuous, the cut has the radius `5/2 √τ`, and near every point up to and slightly beyond the cut the necks are one function of the numbers. -/
def NecksContinuous {X : Type} [TopologicalSpace X] (W : ℝ × ℝ → ℝ × ℝ) (χ ψ : ℝ → ℝ) (κ κ' d r₀ A β : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (s : Set X) (z : X → StackingNormalizedHeightInput n m)
    (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) : Prop :=
  ContinuousOn (fun x => neckVector W κ v q τ i j (z x)) s ∧
    (∀ x ∈ s, let a := stackingPhysicalWaist n m v q τ (z x) i j; 0 < a ∧ 0 < cutLength τ a ∧ a * Real.cosh (cutLength τ a) = 5 / 2 * Real.sqrt τ) ∧
    ∀ x₀ ∈ s, ∀ v₀ : ℝ × ℝ, |v₀.2| ≤ Real.pi / 2 → |v₀.1| < cutLength τ (stackingPhysicalWaist n m v q τ (z x₀) i j) + 1 / 8 →
      ∃ N, IsNeckFunction W χ ψ κ κ' d r₀ A β v q τ s z i j x₀ v₀ N

/-- The numbers of a bridge are small. -/
theorem neck_numbers_small {L : ℝ} (hL : 1 ≤ L) (A : ℝ) {r₀ β : ℝ} (hr₀ : 0 < r₀) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (g : ℂ → ℝ), halfInnerData A r₀ τ a c β B g →
    GoodNeck true (Real.sqrt τ) L (a, articleBridgeMiddleGraphTraceFreeCoefficient B, 0, c) (cutLength τ a) := by
  let N := max 1 A
  have N1 : 1 ≤ N := le_max_left _ _
  have NA : A ≤ N := le_max_right _ _
  have cp := Real.cosh_pos 1
  let ε := min (min (1 / (N * (56 + 3 * N))) (1 / (2 * N * (Real.cosh 1 + 1)))) (min (min (1 / (24 * N ^ 2)) 1) (1 / (40 * L) / N))
  have hε : 0 < ε := by positivity
  have p1 : ε ≤ 1 / (N * (56 + 3 * N)) := (min_le_left _ _).trans (min_le_left _ _)
  have p2 : ε ≤ 1 / (2 * N * (Real.cosh 1 + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have p3 : ε ≤ 1 / (24 * N ^ 2) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have p4 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have p5 : ε ≤ 1 / (40 * L) / N := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 by positivity))] with τ ht hτ a c B g data
  change 0 < τ at ht
  have sm : Real.sqrt τ ≤ ε := (Real.sqrt_le_left hε.le).mpr hτ.le
  obtain ⟨⟨k, t, mid⟩, ha, -, h2, h3, -⟩ := data
  have mid := mid (1 / 2) (by norm_num) (by norm_num)
  have ek : articleBridgeMiddleGraphTraceFreeCoefficient B = k := traceFree_eq (ρ := 1) one_pos (fun _ _ => rfl) mid
  have h2' : a ≤ N * τ := h2.trans (mul_le_mul_of_nonneg_right NA ht.le)
  refine goodNeck_of_small true hL ht (smallNumbers_of_bounds N1 ht (sm.trans p1) (sm.trans p2) (sm.trans p3) (sm.trans p4) ha h2' ?_ ?_) ?_
  · rw [ek]; exact (mid.coeff hr₀).1.trans NA
  · rw [abs_zero, zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right NA ha.le)
  · change a ≤ _
    have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < N)).mp (sm.trans p5)
    calc a ≤ N * τ := h2'
      _ = Real.sqrt τ * N * Real.sqrt τ := by rw [mul_right_comm, Real.mul_self_sqrt ht.le, mul_comm]
      _ ≤ 1 / (40 * L) * Real.sqrt τ := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)

/-- The coefficient of the middle graph, read from the graph of the frame. -/
theorem neck_traceFree {W : ℝ × ℝ → ℝ × ℝ} {κ κ' d r₀ A β q τ : ℝ} (hr₀ : 0 < r₀) {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} {i : ℕ} {j : Fin (stackingHeightSourceCount n i)}
    (reg : ∀ B, bridgeGraph W κ' d r₀ A β v q τ z i j B → ∀ y ∈ ball (0 : ℝ × ℝ) r₀, uncurry B y = jointGraph (middleSurface W) κ (neckFrame v q τ i j z, y))
    {B : ℝ → ℝ → ℝ} (hB : bridgeGraph W κ' d r₀ A β v q τ z i j B) : articleBridgeMiddleGraphTraceFreeCoefficient B = (neckNumbers W κ v q τ i j z).2.1 :=
  traceFree_congr (by filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) hr₀] with y hy using reg B hB y hy)

section core
variable {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} {d : ℝ} {i : ℕ} {χ ψ : ℝ → ℝ} {L κ κ' r r₀ ρ₁ A β q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {X : Type} [TopologicalSpace X] {s : Set X} {z : X → StackingNormalizedHeightInput n m}
  {j : Fin (stackingHeightSourceCount n i)}

/-- The numbers of the neck are continuous. -/
theorem neckVector_continuousOn (hL : 1 ≤ L) (hr : 0 < r) (hz : ContinuousOn z s) (cπ : ContinuousOn (fun x => neckFrame v q τ i j (z x)) s) (cs : ContinuousOn (fun x => heightSlope v q τ (z x) i j) s)
    (reg : ∀ x ∈ s, ∀ y ∈ ball (0 : ℝ × ℝ) r, ContDiffAt ℝ ∞ (jointGraph (middleSurface W) κ) (neckFrame v q τ i j (z x), y))
    (numbers : ∀ x ∈ s, GoodNeck true (Real.sqrt τ) L (neckNumbers W κ v q τ i j (z x)) (cutLength τ (stackingPhysicalWaist n m v q τ (z x) i j))) :
    ContinuousOn (fun x => neckVector W κ v q τ i j (z x)) s := by
  have cw : ContinuousOn (fun x => stackingPhysicalWaist n m v q τ (z x) i j) s := (stackingPhysicalWaist_continuous v q τ i j).comp_continuousOn hz
  refine (ContinuousOn.prodMk cπ ((neckGap_continuous v q τ i j).comp_continuousOn hz)).prodMk (ContinuousOn.prodMk (cw.prodMk (ContinuousOn.prodMk (fun x hx => ?_) (continuousOn_const.prodMk cs))) fun x hx => ?_)
  · exact (traceFree_continuousAt_param (reg x hx 0 (mem_ball_self hr))).comp_continuousWithinAt (f := fun x => neckFrame v q τ i j (z x)) (cπ x hx)
  · exact ((numbers x hx).cutLength_continuousAt hL).comp_continuousWithinAt (f := fun x => stackingPhysicalWaist n m v q τ (z x) i j) (cw x hx)

theorem slot_first {P Q E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {k : WithTop ℕ∞} {F : P × E → ℝ} {a : P} {c : Q} {u : E} (h : ContDiffAt ℝ k F (a, u)) :
    ContDiffAt ℝ k (fun y : (P × Q) × E => F (y.1.1, y.2)) ((a, c), u) :=
  ContDiffAt.comp ((a, c), u) (g := F) (f := fun y : (P × Q) × E => (y.1.1, y.2)) h (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem slot_second {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {k : WithTop ℕ∞} {F : Q × ℝ × ℝ → ℝ} {a : P} {c : Q} {u : ℝ × ℝ} (h : ContDiffWithinAt ℝ k F {y | 0 ≤ y.2.1} (c, u)) :
    ContDiffWithinAt ℝ k (fun y : (P × Q) × ℝ × ℝ => F (y.1.2, y.2)) {y | true = true → 0 ≤ y.2.1} ((a, c), u) :=
  ContDiffWithinAt.comp ((a, c), u) (g := F) (f := fun y : (P × Q) × ℝ × ℝ => (y.1.2, y.2)) (t := {y : Q × ℝ × ℝ | 0 ≤ y.2.1}) h (contDiffAt_fst.snd.prodMk contDiffAt_snd).contDiffWithinAt fun _ hy => hy rfl

/-- The neck near one point of the family. -/
theorem exists_isNeckFunction (hW : marksInverse W δ) (hi : 0 < i ∧ i < m + 2) (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (hL : 1 ≤ L) (hψ : ∀ x, |1 - ψ x| ≤ L) (hr₀ : 0 < r₀) (ht : 0 < τ) (e1 : 8 * Real.sqrt τ ≤ r) (e2 : 4 * Real.sqrt τ ≤ ρ₁) (e3 : 8 * Real.sqrt τ ≤ r₀) (e4 : Real.sqrt τ ≤ 1 / 2)
    (hρδ : ρ₁ ≤ δ) (base : ∀ x : ℝ × ℝ, ‖x‖ ≤ ρ₁ → ContDiffAt ℝ 7 (markBase W) x)
    (gapReg : ∀ P : LiftedData Empty (Fin (stackingHeightSourceCount n i) ⊕ middlePoles (stackingHeightSourceCount n) i), (∀ k, k ≠ .inl j → ∀ t : ℝ, |t| < min d 3 → ((P.2.1 (.inl j) + t - P.2.1 k : ℝ) : Real.Angle) ≠ 0) →
        ∀ x : ℝ × ℝ, 0 ≤ x.1 → x ≠ 0 → ‖x‖ ≤ ρ₁ → ContDiffWithinAt ℝ 6 (stackGapLift W (.inl j)) {y | 0 ≤ y.2.1} (P, x))
    (sep : ∀ x ∈ s, stackingPhaseMetricSeparated n m v (z x).2.1 d)
    (reg : ∀ x ∈ s, ∀ y ∈ ball (0 : ℝ × ℝ) r, ContDiffAt ℝ ∞ (jointGraph (middleSurface W) κ) (neckFrame v q τ i j (z x), y))
    (graph : ∀ x ∈ s, ∀ B, bridgeGraph W κ' d r₀ A β v q τ (z x) i j B → ∀ y ∈ ball (0 : ℝ × ℝ) r₀, uncurry B y = jointGraph (middleSurface W) κ (neckFrame v q τ i j (z x), y))
    (numbers : ∀ x ∈ s, GoodNeck true (Real.sqrt τ) L (neckNumbers W κ v q τ i j (z x)) (cutLength τ (stackingPhysicalWaist n m v q τ (z x) i j)))
    (cv : ContinuousOn (fun x => neckVector W κ v q τ i j (z x)) s) {x₀ : X} (hx₀ : x₀ ∈ s) {v₀ : ℝ × ℝ} (hφ : |v₀.2| ≤ Real.pi / 2) (hv : |v₀.1| < cutLength τ (stackingPhysicalWaist n m v q τ (z x₀) i j) + 1 / 8) :
    ∃ N, IsNeckFunction W χ ψ κ κ' d r₀ A β v q τ s z i j x₀ v₀ N := by
  have s0 := Real.sqrt_pos.mpr ht
  have xy (x : ℂ) : ‖((x.re, x.im) : ℝ × ℝ)‖ ≤ ‖x‖ := max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
  obtain ⟨N, cN, ev⟩ := exists_neck_function hc he hs hn hm cψ ψ0 hL hψ (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤)) true s0 e4 (numbers x₀ hx₀) hv (fun _ => hφ)
    (fun u hu => slot_first (c := neckGap v q τ i j (z x₀)) ((reg x₀ hx₀ u (mem_ball_zero_iff.mpr (by linarith))).of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤))))
    (fun u u1 u0 hu => slot_second (a := neckFrame v q τ i j (z x₀)) (gapReg (neckGap v q τ i j (z x₀)) (neckGap_separated v q τ (sep x₀ hx₀) hi j) u (u1 rfl) u0 (by linarith)))
  have lim : Tendsto (fun y : X × ℝ × ℝ => (neckVector W κ v q τ i j (z y.1), y.2)) (𝓝[s ×ˢ {p | |p.2| ≤ Real.pi / 2}] (x₀, v₀)) (𝓝 (neckVector W κ v q τ i j (z x₀), v₀)) := by
    have t1 : Tendsto (fun y : X × ℝ × ℝ => y.1) (𝓝[s ×ˢ {p | |p.2| ≤ Real.pi / 2}] (x₀, v₀)) (𝓝[s] x₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
    exact ((cv x₀ hx₀).tendsto.comp t1).prodMk_nhds (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨N, cN.mono fun y hy _ => hy, ?_⟩
  filter_upwards [lim.eventually ev, eventually_mem_nhdsWithin] with y h1 hy B outer hB
  have g := numbers y.1 hy.1
  obtain ⟨g1, g2, g3, g4⟩ := g.small
  have k := h1 (uncurry B) (gapPlane (heightGap W v q τ (z y.1) i j)) (fun sign x => interpolant χ (neckNumbers W κ v q τ i j (z y.1)).1 (neckNumbers W κ v q τ i j (z y.1)).2.1 (neckNumbers W κ v q τ i j (z y.1)).2.2.2
    (Real.sqrt τ) B (gapPlane (heightGap W v q τ (z y.1) i j)) outer sign (x.re, x.im)) (fun _ => hy.2) g (fun u hu => graph y.1 hy.1 B hB u (mem_ball_zero_iff.mpr (by linarith)))
    (fun x l1 l2 re => stackGap_eq_lift hW (heightAngle v (z y.1)) _ _ hi j (re rfl) ((xy x).trans (by linarith)) ((base _ ((xy x).trans (by linarith))).differentiableAt (by norm_num)))
    (fun sg hsg => ⟨_, tailHeight_isBridgeTail hc he hs hn hm g1 g2 g3 (g4.trans (by linarith)) hsg (uncurry B), tailHeight_isBridgeTail hc he hs hn hm g1 g2 g3 g4 hsg (uncurry B),
      fun x _ l2 _ => threeStage_inner s0 _ _ _ l2⟩)
  rw [← k]
  unfold heightNeck stackingHalfNeck
  simp only [neck_traceFree hr₀ (graph y.1 hy.1) hB]
  rfl
end core

/-- The conditions of `stacking_neck_functions` on one family and one bridge. -/
def NeckFamily (W : ℝ × ℝ → ℝ × ℝ) (κ' d r₀ A β : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) : Prop :=
  ContinuousOn z s ∧ (∀ x ∈ s, goodHeights v q τ d (z x)) ∧ ContinuousOn (fun x => heightSlope v q τ (z x) i j) s ∧ ∀ x ∈ s, ∃ B, bridgeGraph W κ' d r₀ A β v q τ (z x) i j B

/-- **rem:continuity for the half necks of the stackings.** `κ` depends only on `W`, `d` and the numbers of the poles. -/
theorem stacking_neck_functions {W : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : 0 < i ∧ i < m + 2)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) → tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ → ∀ (κ' A r₀ β q : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m) (j), NeckFamily W κ' d r₀ A β v q τ s z i j → NecksContinuous W χ ψ κ κ' d r₀ A β v q τ s z i j := by
  obtain ⟨L, hL, hψ⟩ := exists_cutoff_bound cψ ψ0 ψ1
  obtain ⟨κ, r, hκ, hr, mid⟩ := stacking_middleGraph hW n m hd i hi
  obtain ⟨ρ₁, hρ₁, hρδ, base, gapReg⟩ := stackGapLift_regular hW (lt_min hd (by norm_num : (0 : ℝ) < 3))
  obtain ⟨K, r', hK, -, small⟩ := stack_middle_graph_small hW n m hd hr
  refine ⟨κ, hκ, fun χ hc he hs hn hm κ' A r₀ β q hκ' hr₀ hq hq1 => ?_⟩
  have lim : Tendsto (fun τ : ℝ => K * (τ * |Real.log τ|)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => τ * |Real.log τ|) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs
      simp only [Real.rpow_one, abs_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [abs_mul, abs_of_pos (show 0 < τ from hτ), mul_comm]
    simpa using h1.const_mul K
  let ε := min (min (r / 8) (ρ₁ / 4)) (min (r₀ / 8) (1 / 2))
  have hε : 0 < ε := by positivity
  filter_upwards [small, neck_numbers_small hL A (β := β) hr₀, lim.eventually (gt_mem_nhds hr), self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 by positivity))]
    with τ small good hKr ht hτ v X _ s z j fam
  obtain ⟨hz, adm, cs, ex⟩ := fam
  change 0 < τ at ht
  have sm : Real.sqrt τ ≤ ε := (Real.sqrt_le_left hε.le).mpr hτ.le
  have e1 : ε ≤ r / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ρ₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ r₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cπ, mid⟩ := mid v q τ s z hz (fun x hx => (adm x hx).2.1) j
  -- the middle graph near the frame
  have reg (x : X) (hx : x ∈ s) : (∀ y ∈ ball (0 : ℝ × ℝ) r, ContDiffAt ℝ ∞ (jointGraph (middleSurface W) κ) (neckFrame v q τ i j (z x), y)) ∧
      ∀ B, bridgeGraph W κ' d r₀ A β v q τ (z x) i j B → ∀ y ∈ ball (0 : ℝ × ℝ) r₀, uncurry B y = jointGraph (middleSurface W) κ (neckFrame v q τ i j (z x), y) := by
    obtain ⟨g1, g2, g3⟩ := adm x hx
    obtain ⟨_, _, _, -, -, -, -, -, -, -, ⟨⟨b1, b2, b3, b4⟩, -⟩, -⟩ := small v q (z x) hq hq1 g1 g2 g3 i hi j
    obtain ⟨h1, h2⟩ := mid x hx b1 b2 (b3.trans_lt hKr) fun l => (b4 l).trans_lt hKr
    exact ⟨h1, fun B hB => h2 κ' r₀ B hκ' hB.1⟩
  have numbers (x : X) (hx : x ∈ s) : GoodNeck true (Real.sqrt τ) L (neckNumbers W κ v q τ i j (z x)) (cutLength τ (stackingPhysicalWaist n m v q τ (z x) i j)) := by
    obtain ⟨B, hB⟩ := ex x hx
    have h := good _ _ _ _ hB.2
    rw [neck_traceFree hr₀ (reg x hx).2 hB] at h
    exact h
  have cv := neckVector_continuousOn hL hr hz cπ cs (fun x hx => (reg x hx).1) numbers
  exact ⟨cv, fun x hx => ⟨(numbers x hx).small.1, (numbers x hx).pos, (numbers x hx).cut⟩, fun x₀ hx₀ v₀ hφ hv =>
    exists_isNeckFunction hW hi hc he hs hn hm cψ ψ0 hL hψ hr₀ ht (by linarith) (by linarith) (by linarith) (by linarith) hρδ base (fun P => gapReg (.inl j) P) (fun x hx => (adm x hx).2.1)
      (fun x hx => (reg x hx).1) (fun x hx => (reg x hx).2) numbers cv hx₀ hφ hv⟩


end SteklovLean.Realization.Assembly
