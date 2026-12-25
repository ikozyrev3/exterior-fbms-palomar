module

public import SteklovLean.Realization.Finite.StackingEndGrowth
public import SteklovLean.Realization.Finite.StackingPhysicalFamily

@[expose] public section

noncomputable section
open Filter
open scoped ContDiff Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Explicit source normalizations and actual outgoing growth, all on the
SAME physical data. This proposition only names the literal formulas. -/
def stackingPhysicalNormalizedEndData (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau s : ℝ)
    (p : StackingNormalizedHeightInput n m) : Prop :=
  let alpha := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
    (stackingPhysicalHeightOffset n m v p) s
  (∀ i : Fin (m+1), (∑ j, (p.2.2 i).2.val j) = 0) ∧
  (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
    stackingPhysicalWaist n m v q tau p (i.val+1) j = tau*q^i.val*Real.exp ((p.2.2 i).2.val j/s)) ∧
  (∀ i : Fin (m+1), stackingHalfGapHeight alpha (i.val+1) = tau*q^i.val*(s+(p.2.2 i).1)) ∧
  stackingPhysicalAngle n m v p 1 0 = 0 ∧
  (∑ k ∈ Finset.Icc 1 (m+2), alpha k) = 0 ∧
  ∀ (i : Fin (m+1)) (theta : Real.Angle),
    0 < (14/25:ℝ)*stackingHalfGapHeight alpha (i.val+1) ∧
    Tendsto (fun t : ℝ =>
      (stackingSheetField (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha (i.val+2) (stackingEndPoint (4/5) t theta) -
        stackingSheetField (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) (stackingEndPoint (4/5) t theta))/t)
      atTop (𝓝 ((14/25:ℝ)*stackingHalfGapHeight alpha (i.val+1)))

/-- Every normalization and outgoing limit is derived from actual formulas,
not supplied as target geometric data. -/
theorem stackingPhysical_normalized_end_data (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hv : v 0 = stackingFirstPolygon (n 0+1))
    (q tau s : ℝ) (p : StackingNormalizedHeightInput n m)
    (hq : 0 < q) (hd : p.1 = 1/s) (ht : Real.exp (-s) = tau) (hheight : ‖p.2.2‖ < s) :
    stackingPhysicalNormalizedEndData n m v q tau s p := by
  dsimp only [stackingPhysicalNormalizedEndData]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (p.2.2 i).2.property
  · intro i j
    rw [stackingPhysicalWaist_active]
    unfold stackingForceWaistFactor
    rw [hd]
    rw [show (1/s)*(p.2.2 i).2.val j = (p.2.2 i).2.val j/s by ring]
    ring
  · intro i
    rw [stackingPhysicalRadialGrowth_halfGap _ _ _ _ _ (by omega),
      stackingPhysicalHeightOffset_active,ht]
    simp only [Nat.add_sub_cancel_right]
  · have hv0 : v 0 0 = 0 := by rw [hv]; exact stackingFirstPolygon_zero _
    have hh := stackingNormalizedHeightEmbedding_gauge n m v hv0 p
    unfold stackingPhysicalAngle
    rw [hh]
    exact Real.Angle.coe_zero
  · exact stackingPhysicalRadialGrowth_sum (m+2) (by omega) _ _ s
  · intro i theta
    refine ⟨mul_pos (by norm_num : (0:ℝ)<14/25)
      (stackingPhysicalRadialGrowth_halfGap_pos n m v p q s hq hheight i),?_⟩
    exact stackingSheetDifference_end_div_tendsto _ _ _ _ _ (i.val+1) theta

/-- The SAME small-tau quantitative family now includes every explicit
source normalization and strictly positive actual outgoing growth. -/
theorem stacking_exists_source_normalized_physical_ends (gamma B m : ℕ) :
    let n := stackingPhaseCountExcess gamma B
    ∃ v : (i : ℕ) → Fin (n i+1) → Real.Angle,
      v 0 = stackingFirstPolygon (n 0+1) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ eps : ℝ, 0 < eps → ∃ q delta r C L tau0 : ℝ,
        0 < q ∧ q < min eps 1 ∧ 0 < delta ∧ 0 < r ∧ 0 < C ∧ 0 < L ∧ 0 < tau0 ∧ tau0 < 1 ∧
        ∃ psi : (ℝ × StackingFinitePhases n m) → (StackingFinitePhases n m × StackingHeightVariables n m),
          ‖(psi 0).1‖ ≤ K*q ∧ ContDiffAt ℝ ∞ psi 0 ∧
          (∀ i : Fin m, stackingLiftedDistinctGapPlacement
            (fun k => stackingShiftedPhase n m v (psi 0).1 ⟨i.val,by omega⟩ k)
            (fun j => stackingShiftedPhase n m v (psi 0).1 ⟨i.val+1,by omega⟩ j)) ∧
          (∀ k : ℕ, ∃ D : ℝ, 0 < D ∧
            ∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r,
              ‖iteratedFDeriv ℝ k (fun z => stackingShapeCoordinates n m v (z.1,psi z)) t‖ < D) ∧
          ∀ (tau : ℝ) (f : StackingFinitePhases n m), 0 < tau → tau < tau0 → ‖f‖ ≤ r/2 →
            let s := |Real.log tau|
            let p : StackingNormalizedHeightInput n m := (1/s,psi (1/s,f))
            (0 < s ∧ C < s ∧
            (1/s,f) ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r ∧
            stackingPhysicalExactEquations n m v q tau s p f ∧
            stackingPhaseMetricSeparated n m v p.2.1 delta ∧ ContDiffAt ℝ ∞ psi (1/s,f) ∧
            ‖p.2.2‖ < C ∧ ‖p.2.1-(psi 0).1‖ ≤ L*(1/s+‖f‖) ∧
            (∀ i : Fin m, stackingLiftedDistinctGapPlacement
              (fun k => stackingShiftedPhase n m v p.2.1 ⟨i.val,by omega⟩ k)
              (fun j => stackingShiftedPhase n m v p.2.1 ⟨i.val+1,by omega⟩ j)) ∧
            (∀ i : Fin (m+1), 0 < stackingHalfGapHeight
              (stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
                (stackingPhysicalHeightOffset n m v p) s) (i.val+1)) ∧
            (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
              |stackingPhysicalWaist n m v q tau p (i.val+1) j/(tau*q^i.val)-1| ≤ 2*C/s)) ∧ stackingPhysicalNormalizedEndData n m v q tau s p := by
  dsimp only
  obtain ⟨v,hv,K,hK,hlocal⟩ := stacking_exists_source_quantitative_physical_family gamma B m
  refine ⟨v,hv,K,hK,?_⟩
  intro eps heps
  obtain ⟨q,delta,r,C,L,tau0,hq,hqe,hdelta,hr,hC,hL,ht0,ht01,psi,hbase,hs0,hgap0,hder,hphysical⟩ := hlocal eps heps
  refine ⟨q,delta,r,C,L,tau0,hq,hqe,hdelta,hr,hC,hL,ht0,ht01,psi,hbase,hs0,hgap0,hder,?_⟩
  intro tau f ht hsmall hf
  have H := hphysical tau f ht hsmall hf
  have Hcopy := H
  obtain ⟨hs,hCs,hmem,hmatch,hsep,hsmooth,hheight,hrate,hgap,hpos,hwaist⟩ := Hcopy
  have hexp := stacking_exp_neg_abs_log tau ht (hsmall.trans ht01)
  refine ⟨H,?_⟩
  exact stackingPhysical_normalized_end_data _ m v hv q tau |Real.log tau|
    (1/|Real.log tau|,psi (1/|Real.log tau|,f)) hq rfl hexp (hheight.trans hCs)


end SteklovLean.Realization.Finite
