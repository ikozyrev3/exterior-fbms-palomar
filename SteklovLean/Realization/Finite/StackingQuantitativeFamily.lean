module

public import SteklovLean.Realization.Finite.StackingFullGaps
public import SteklovLean.Realization.Finite.StackingPhaseRate
public import SteklovLean.Realization.Finite.StackingPolygonRate
public import SteklovLean.Realization.Finite.StackingShapeDerivatives
public import SteklovLean.Realization.Finite.StackingUnifiedFamily

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Quantitative compact full-family construction preserves the EXACT base
and combines all local analytic and native gap facts on one domain. -/
theorem stackingFullBase_quantitative_compact_family (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (x : StackingFinitePhases n m) (Y : StackingHeightVariables n m)
    (delta : ℝ) (hd : 0 < delta) (hsep : stackingPhaseMetricSeparated n m v x delta)
    (hgap : ∀ i : Fin m, stackingLiftedDistinctGapPlacement
      (fun k => stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k)
      (fun j => stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j))
    (hzero : stackingFullMatchingMap n m v q 0 (0,(x,Y)) = 0)
    (E : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
      (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)))
    (hE : HasFDerivAt (fun p => stackingFullMatchingMap n m v q 0 (0,p)) E.toContinuousLinearMap (x,Y)) :
    ∃ r C L : ℝ, 0 < r ∧ 0 < C ∧ 0 < L ∧
      ∃ psi : (ℝ × StackingFinitePhases n m) → (StackingFinitePhases n m × StackingHeightVariables n m),
        psi 0 = (x,Y) ∧
        (∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r,
          stackingFullMatchingMap n m v q t.2 (t.1,psi t) = 0 ∧
          stackingPhaseMetricSeparated n m v (psi t).1 (delta/2) ∧ ContDiffAt ℝ ∞ psi t ∧
          ‖(psi t).2‖ < C ∧ ‖(psi t).1-(psi 0).1‖ ≤ L*(|t.1|+‖t.2‖) ∧
          ∀ i : Fin m, stackingLiftedDistinctGapPlacement
            (fun k => stackingShiftedPhase n m v (psi t).1 ⟨i.val,by omega⟩ k)
            (fun j => stackingShiftedPhase n m v (psi t).1 ⟨i.val+1,by omega⟩ j)) ∧
        (∀ k : ℕ, ∃ D : ℝ, 0 < D ∧
          ∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r,
            ‖iteratedFDeriv ℝ k (fun z => stackingShapeCoordinates n m v (z.1,psi z)) t‖ < D) := by
  obtain ⟨psi,hpsi,hsmooth,hsol⟩ :=
    stackingFullMatchingMap_exists_implicit n m v q x Y delta hd hsep hzero E hE
  have hreg := stackingFullFamily_eventually_smooth n m v q x Y delta hd hsep E hE psi hpsi hsmooth hsol
  have hbase : stackingPhaseMetricSeparated n m v (psi 0).1 delta := by simpa only [hpsi] using hsep
  have hgbase : ∀ i : Fin m, stackingLiftedDistinctGapPlacement
      (fun k => stackingShiftedPhase n m v (psi 0).1 ⟨i.val,by omega⟩ k)
      (fun j => stackingShiftedPhase n m v (psi 0).1 ⟨i.val+1,by omega⟩ j) := by
    simpa only [hpsi] using hgap
  have hgeom := stackingPhaseMetricSeparated_family 0 n m v (fun t => (psi t).1)
    hsmooth.continuousAt.fst delta hd hbase
  have hg := stackingFullFamily_gapPlacement 0 n m v (fun t => (psi t).1) hsmooth.continuousAt.fst hgbase
  obtain ⟨L,hL,hrate⟩ := stackingSmoothFamily_phase_rate n m psi hsmooth
  let C := ‖(psi 0).2‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m), ‖(psi t).2‖ < C :=
    hsmooth.continuousAt.snd.norm.eventually
      (gt_mem_nhds (show ‖(psi 0).2‖ < C by dsimp [C]; linarith))
  have hdata := hsol.and (hgeom.and (hreg.and (hb.and (hrate.and hg))))
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hdata
  have hsub := Metric.closedBall_subset_ball (x := (0 : ℝ × StackingFinitePhases n m)) (half_lt_self hR)
  have hall : ∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) (R/2),
      stackingFullMatchingMap n m v q t.2 (t.1,psi t) = 0 ∧
      stackingPhaseMetricSeparated n m v (psi t).1 (delta/2) ∧ ContDiffAt ℝ ∞ psi t ∧
      ‖(psi t).2‖ < C ∧ ‖(psi t).1-(psi 0).1‖ ≤ L*(|t.1|+‖t.2‖) ∧
      ∀ i : Fin m, stackingLiftedDistinctGapPlacement
        (fun k => stackingShiftedPhase n m v (psi t).1 ⟨i.val,by omega⟩ k)
        (fun j => stackingShiftedPhase n m v (psi t).1 ⟨i.val+1,by omega⟩ j) := by
    intro t ht
    exact hball (a := t) (hsub ht)
  refine ⟨R/2,C,L,half_pos hR,hC,hL,psi,hpsi,hall,?_⟩
  apply stackingFiniteParameter_compact_derivative_bounds n m
  intro t ht
  exact (stackingShapeCoordinates_contDiff n m v).contDiffAt.comp t
    (contDiffAt_fst.prodMk (hall t ht).2.2.1)

/-- ONE source family combines quantitative polygon proximity, all exact
matching equations, native gaps and uniform all-order physical shape bounds. -/
theorem stacking_exists_source_quantitative_compact_family (gamma B m : ℕ) :
    let n := stackingPhaseCountExcess gamma B
    ∃ v : (i : ℕ) → Fin (n i+1) → Real.Angle,
      v 0 = stackingFirstPolygon (n 0+1) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ eps : ℝ, 0 < eps → ∃ q delta r C L : ℝ,
        0 < q ∧ q < min eps 1 ∧ 0 < delta ∧ 0 < r ∧ 0 < C ∧ 0 < L ∧
        ∃ psi : (ℝ × StackingFinitePhases n m) → (StackingFinitePhases n m × StackingHeightVariables n m),
          ‖(psi 0).1‖ ≤ K*q ∧
          (∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r,
            stackingFullMatchingMap n m v q t.2 (t.1,psi t) = 0 ∧
            stackingPhaseMetricSeparated n m v (psi t).1 delta ∧ ContDiffAt ℝ ∞ psi t ∧
            ‖(psi t).2‖ < C ∧ ‖(psi t).1-(psi 0).1‖ ≤ L*(|t.1|+‖t.2‖) ∧
            ∀ i : Fin m, stackingLiftedDistinctGapPlacement
              (fun k => stackingShiftedPhase n m v (psi t).1 ⟨i.val,by omega⟩ k)
              (fun j => stackingShiftedPhase n m v (psi t).1 ⟨i.val+1,by omega⟩ j)) ∧
          (∀ k : ℕ, ∃ D : ℝ, 0 < D ∧
            ∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r,
              ‖iteratedFDeriv ℝ k (fun z => stackingShapeCoordinates n m v (z.1,psi z)) t‖ < D) := by
  dsimp only
  obtain ⟨v,hv,K,hK,hlocal⟩ := stacking_exists_source_polygon_rate_full_base gamma B m
  refine ⟨v,hv,K,hK,?_⟩
  intro eps heps
  obtain ⟨q,delta,hq,hqe,hdelta,x,Y,hbound,hzero,hsep,hgap,E,hE⟩ := hlocal eps heps
  obtain ⟨r,C,L,hr,hC,hL,psi,hpsi,hall,hder⟩ :=
    stackingFullBase_quantitative_compact_family _ m v q x Y delta hdelta hsep hgap hzero E hE
  refine ⟨q,delta/2,r,C,L,hq,hqe,half_pos hdelta,hr,hC,hL,psi,?_,hall,hder⟩
  simpa only [hpsi] using hbound


end SteklovLean.Realization.Finite
