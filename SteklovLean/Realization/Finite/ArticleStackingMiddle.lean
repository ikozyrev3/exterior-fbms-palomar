module

public import SteklovLean.Realization.Finite.ArticleStackingChart

@[expose] public section

/-! The singular interface cancels in the physical middle height at every mark. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


variable {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i+1) → Real.Angle}
  {z : StackingNormalizedHeightInput n m} {d ε : ℝ}

theorem stack_mark_away (sep : stackingPhaseMetricSeparated n m v z.2.1 d)
    (he : 3*ε ≤ d) (i : ℕ) (hi : 0 < i ∧ i < m+2)
    (j : Fin (stackingHeightSourceCount n i)) :
    let a := stackingPhysicalAngle n m v z
    let x := boundaryCylinderPoint (4/5) (a i j)
    stackAway (m+2) (stackingHeightSourceCount n) a ε (i-1) x ∧
      stackAway (m+2) (stackingHeightSourceCount n) a ε (i+1) x := by
  intro a x
  have adj (r : ℕ) (hr : 0 < r) (hr' : r+1 < m+2)
      (l : Fin (stackingHeightSourceCount n (r+1))) (k : Fin (stackingHeightSourceCount n r)) :
      d < dist (a (r+1) l) (a r k) := by
    cases r with
    | zero => omega
    | succ t =>
      unfold a
      rw [stackingPhysicalAngle_active n m v z ⟨t+1,by omega⟩ l,
        stackingPhysicalAngle_active n m v z ⟨t,by omega⟩ k]
      exact sep.2 ⟨t,by omega⟩ l k
  have away (r) (k : Fin (stackingHeightSourceCount n r)) (h : d < dist (a i j) (a r k)) :
      ε ≤ cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a r k)) x := by
    change ε ≤ |Real.artanh (4/5) - Real.artanh (4/5)| + angleChord (a i j - a r k)
    rw [sub_self,abs_zero,zero_add]
    linarith [stack_dist_chord (a i j) (a r k)]
  constructor
  · intro h k
    apply away
    cases i with
    | zero => omega
    | succ t => exact adj t h.1 hi.2 j k
  intro h k
  apply away
  rw [dist_comm]
  exact adj i hi.1 h.2 k j

def stackMiddle {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (u : ℕ → stackCylinder → ℝ) (i : ℕ) (j : Fin (N i)) :=
  let x := boundaryCylinderPoint (4/5) (a i j)
  (u i x + u (i+1) x)/2

theorem stack_middle_bound {τ q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (ht1 : τ < 1)
    (hs : ‖z.2.2‖ < |Real.log τ|) (sep : stackingPhaseMetricSeparated n m v z.2.1 d)
    (he : 3*τ ≤ d) (data : stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v z) |Real.log τ|
    let a := stackingPhysicalAngle n m v z
    let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
      (stackingPhysicalWaist n m v q τ z) α
    ∀ i, 0 < i ∧ i < m+2 → ∀ j, |stackMiddle a u i j| ≤ stackFactor n m τ ∧
      ContinuousAt (fun x => (u i x + u (i+1) x)/2) (boundaryCylinderPoint (4/5) (a i j)) := by
  intro α a u i hi j
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  have := stackSize_pos n m
  obtain ⟨hm,hp⟩ := stack_mark_away sep he i hi j
  obtain ⟨cm,bm'⟩ := hm.interface ht ht1.le (by positivity) bm
  obtain ⟨cp,bp⟩ := hp.interface ht ht1.le (by positivity) bm
  let J := stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
    (stackingPhysicalWaist n m v q τ z)
  have eq : (fun x => (u i x + u (i+1) x)/2) = fun x =>
      ((α i + α (i+1)) * upsilon (4/5) x.1 + J (i-1) x - J (i+1) x)/2 := by
    funext x
    unfold u stackingSheetField J
    rw [Nat.add_sub_cancel]
    ring
  constructor
  · let x := boundaryCylinderPoint (4/5) (a i j)
    change |(fun y => (u i y + u (i+1) y)/2) x| ≤ _
    rw [eq]
    have hu : upsilon (4/5) x.1 = 1 := upsilon_boundary (by norm_num) (by norm_num)
    dsimp only
    rw [hu,mul_one]
    have h1 := ba i (Finset.mem_Icc.mpr (by omega))
    have h2 := ba (i+1) (Finset.mem_Icc.mpr (by omega))
    unfold stackFactor
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2,abs_le.mp bm',abs_le.mp bp]
  rw [eq]
  have ct : Continuous (fun x : stackCylinder => (x.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (((continuousAt_const.mul (((upsilon_contDiff (4/5)).continuous.comp ct).continuousAt)).add
    cm).sub cp).div_const _


end SteklovLean.Realization.Finite.BridgeScale
