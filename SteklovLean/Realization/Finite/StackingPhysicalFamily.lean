module

public import SteklovLean.Realization.Finite.StackingFirstNativeForce
public import SteklovLean.Realization.Finite.StackingQuantitativeFamily
public import SteklovLean.Realization.Finite.StackingSmallTau
public import SteklovLean.Realization.Finite.StackingWaistRate

@[expose] public section

noncomputable section
open scoped ContDiff Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A single explicit tau threshold enforces both compact-domain inclusion
and strict positivity of all reconstructed physical heights. -/
theorem stackingPhysical_tau_threshold (C r tau : ℝ) (hC : 0 < C) (hr : 0 < r)
    (ht : 0 < tau) (hsmall : tau < Real.exp (-(1+C+2/r))) :
    tau < 1 ∧ 0 < |Real.log tau| ∧ C < |Real.log tau| ∧
      1/|Real.log tau| < r/2 ∧ Real.exp (-|Real.log tau|) = tau := by
  have hsum : 0 < 1+C+2/r := by positivity
  have ht1 : tau < 1 := hsmall.trans (Real.exp_lt_one_iff.mpr (by linarith))
  have hl := (Real.log_lt_iff_lt_exp ht).mpr hsmall
  have ha : |Real.log tau| = -Real.log tau := abs_of_neg (Real.log_neg ht ht1)
  have hs : 0 < |Real.log tau| := by rw [ha]; linarith
  have hCs : C < |Real.log tau| := by rw [ha]; have := div_pos (by norm_num : (0:ℝ)<2) hr; linarith
  have hrs : 2/r < |Real.log tau| := by rw [ha]; linarith
  have hprod := (div_lt_iff₀ hr).mp hrs
  have hd : 1/|Real.log tau| < r/2 := (div_lt_iff₀ hs).mpr (by nlinarith)
  exact ⟨ht1,hs,hCs,hd,stacking_exp_neg_abs_log tau ht ht1⟩

/-- Literal ORIGINAL matching equations, including the omitted first force.
This is a proposition naming equations; its realization is proved below. -/
def stackingPhysicalExactEquations (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau s : ℝ)
    (p : StackingNormalizedHeightInput n m) (f : StackingFinitePhases n m) : Prop :=
  let alpha := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
    (stackingPhysicalHeightOffset n m v p) s
  (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
    stackingHeightResidual (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) j = 0) ∧
  (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)), ¬(i=0 ∧ j=0) →
    stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) j = f.val i j) ∧
  stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
    (stackingPhysicalWaist n m v q tau p) alpha 1 0 =
    -((stackingPhysicalWaist n m v q tau p 1 0)^2)⁻¹ *
      ∑ e ∈ Finset.univ.erase (stackingFirstNativeBridge n m),
        (stackingPhysicalWaist n m v q tau p e.1.val e.2)^2 * stackingNativePrescribedForce n m f e

theorem stackingPhysicalExactEquations_of_full_zero (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau s : ℝ)
    (p : StackingNormalizedHeightInput n m) (f : StackingFinitePhases n m)
    (hq : q ≠ 0) (hs : s ≠ 0) (hd : p.1 = 1/s) (ht : Real.exp (-s) = tau)
    (delta : ℝ) (hdelta : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v p.2.1 delta)
    (hzero : stackingFullMatchingMap n m v q f p = 0) :
    stackingPhysicalExactEquations n m v q tau s p f := by
  have hn := stackingFullMatchingMap_zero_native n m v q s p f hq hs hd delta hdelta hsep hzero
  have hf := stackingFullMatchingMap_first_native_force n m v q s p f hq hs hd delta hdelta hsep hzero
  rw [ht] at hn hf
  exact ⟨hn.1,hn.2,hf⟩

/-- Quantitative ONE-family realization on the actual source interval:
EVERY small tau and every force in a CLOSED positive force ball. -/
theorem stacking_exists_source_quantitative_physical_family (gamma B m : ℕ) :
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
            0 < s ∧ C < s ∧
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
              |stackingPhysicalWaist n m v q tau p (i.val+1) j/(tau*q^i.val)-1| ≤ 2*C/s) := by
  dsimp only
  obtain ⟨v,hv,K,hK,hlocal⟩ := stacking_exists_source_quantitative_compact_family gamma B m
  refine ⟨v,hv,K,hK,?_⟩
  intro eps heps
  obtain ⟨q,delta,r,C,L,hq,hqe,hdelta,hr,hC,hL,psi,hbase,hall,hder⟩ := hlocal eps heps
  let tau0 := Real.exp (-(1+C+2/r))
  have hsum : 0 < 1+C+2/r := by positivity
  have ht01 : tau0 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmem0 : (0 : ℝ × StackingFinitePhases (stackingPhaseCountExcess gamma B) m) ∈ Metric.closedBall 0 r :=
    Metric.mem_closedBall_self hr.le
  have hb0 := hall 0 hmem0
  refine ⟨q,delta,r,C,L,tau0,hq,hqe,hdelta,hr,hC,hL,Real.exp_pos _,ht01,psi,hbase,
    hb0.2.2.1,hb0.2.2.2.2.2,hder,?_⟩
  intro tau f ht hsmall hf
  obtain ⟨ht1,hs,hCs,hd,hexp⟩ := stackingPhysical_tau_threshold C r tau hC hr ht hsmall
  let s := |Real.log tau|
  have habs : |1/s| = 1/s := abs_of_pos (one_div_pos.mpr (show 0 < s from hs))
  have hhalf : r/2 ≤ r := by linarith
  have hmem : (1/s,f) ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r := by
    simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,habs]
    exact max_le (le_trans hd.le hhalf) (hf.trans hhalf)
  obtain ⟨hzero,hsep,hsmooth,hheight,hrate,hgap⟩ := hall (1/s,f) hmem
  have hphys := stackingPhysicalExactEquations_of_full_zero _ m v q tau s (1/s,psi (1/s,f)) f
    (ne_of_gt hq) (ne_of_gt hs) rfl hexp delta hdelta hsep hzero
  have hrate' : ‖(psi (1/s,f)).1-(psi 0).1‖ ≤ L*(1/s+‖f‖) := by
    simpa only [habs] using hrate
  refine ⟨hs,hCs,hmem,hphys,hsep,hsmooth,hheight,hrate',hgap,?_,?_⟩
  · intro i
    exact stackingPhysicalRadialGrowth_halfGap_pos _ m v (1/s,psi (1/s,f)) q s hq (hheight.trans hCs) i
  · intro i j
    exact stackingPhysicalWaist_relative_error_large_s _ m v q tau s C (ne_of_gt hq) (ne_of_gt ht)
      hs hCs.le (1/s,psi (1/s,f)) rfl hheight.le i j


end SteklovLean.Realization.Finite
