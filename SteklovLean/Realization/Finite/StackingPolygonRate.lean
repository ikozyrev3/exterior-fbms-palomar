module

public import SteklovLean.Realization.Finite.StackingFullDerivative
public import SteklovLean.Realization.Finite.StackingGapPersistence

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual ratio/force phase IFT has linear displacement from the
original recursive polygon configuration, uniformly near (q,F)=(0,0). -/
theorem stackingRatioPhaseFamily_linear_rate (n : ℕ → ℕ) (m : ℕ)
    (psi : (ℝ × StackingFinitePhases n m) → StackingFinitePhases n m)
    (hzero : psi 0 = 0) (hs : ContDiffAt ℝ ∞ psi 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ × StackingFinitePhases n m),
      ‖psi t‖ ≤ K*(|t.1|+‖t.2‖) := by
  obtain ⟨K,hK,hbound⟩ := (hs.differentiableAt (by simp)).isBigO_sub.exists_pos
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound.bound] with t ht
  simp only [hzero,sub_zero,Prod.norm_def,Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)) hK.le)


/-- One K works for arbitrarily small positive source ratios: actual
limiting phases are O(q), with all gap, separation and inverse facts retained. -/
theorem stacking_exists_source_linear_ratio_gap_phases (gamma B m : ℕ) :
    let n := stackingPhaseCountExcess gamma B
    ∃ v : (i : ℕ) → Fin (n i+1) → Real.Angle,
      v 0 = stackingFirstPolygon (n 0+1) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ eps : ℝ, 0 < eps → ∃ q delta : ℝ,
        0 < q ∧ q < min eps 1 ∧ 0 < delta ∧
        ∃ x : StackingFinitePhases n m, ‖x‖ ≤ K*q ∧
          stackingFiniteRatioForce n m v (q,x) = stackingFiniteScaledForcing n m (q,0) ∧
          stackingPhaseMetricSeparated n m v x delta ∧
          (∀ i : Fin m, stackingLiftedDistinctGapPlacement
            (fun k => stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k)
            (fun j => stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j)) ∧
          ∃ e : StackingFinitePhases n m ≃L[ℝ] StackingFinitePhases n m,
            HasFDerivAt (fun z => stackingFiniteRatioForce n m v (q,z)) e.toContinuousLinearMap x := by
  dsimp only
  obtain ⟨v,hv,psi,hpsi,hsmooth,delta,hdelta,hlocal⟩ :=
    stacking_exists_source_gap_preserving_implicit_phases gamma B m
  obtain ⟨K,hK,hrate⟩ := stackingRatioPhaseFamily_linear_rate _ m psi hpsi hsmooth
  obtain ⟨rho,hrho,hball⟩ := Metric.mem_nhds_iff.mp (hlocal.and hrate)
  refine ⟨v,hv,K,hK,?_⟩
  intro eps heps
  let q := min rho (min eps 1)/2
  have hmin : 0 < min rho (min eps 1) := lt_min hrho (lt_min heps zero_lt_one)
  have hq : 0 < q := half_pos hmin
  have hqs : q < min rho (min eps 1) := half_lt_self hmin
  have hmem : (q,(0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m)) ∈
      Metric.ball (0 : ℝ × StackingFinitePhases (stackingPhaseCountExcess gamma B) m) rho := by
    simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hq,norm_zero]
    exact max_lt (lt_of_lt_of_le hqs (min_le_left _ _)) hrho
  have hh := hball (a := (q,0)) hmem
  refine ⟨q,delta,hq,lt_of_lt_of_le hqs (min_le_right _ _),hdelta,psi (q,0),?_,
    hh.1.1,hh.1.2.1,hh.1.2.2.1,hh.1.2.2.2.2⟩
  simpa only [abs_of_pos hq,norm_zero,add_zero] using hh.2

/-- A constructed FULL nondegenerate base with the quantitative O(q)
polygon displacement and the native source gaps, uniformly in small q. -/
theorem stacking_exists_source_polygon_rate_full_base (gamma B m : ℕ) :
    let n := stackingPhaseCountExcess gamma B
    ∃ v : (i : ℕ) → Fin (n i+1) → Real.Angle,
      v 0 = stackingFirstPolygon (n 0+1) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ eps : ℝ, 0 < eps → ∃ q delta : ℝ,
        0 < q ∧ q < min eps 1 ∧ 0 < delta ∧
        ∃ x : StackingFinitePhases n m, ∃ Y : StackingHeightVariables n m, ‖x‖ ≤ K*q ∧
          stackingFullMatchingMap n m v q 0 (0,(x,Y)) = 0 ∧
          stackingPhaseMetricSeparated n m v x delta ∧
          (∀ i : Fin m, stackingLiftedDistinctGapPlacement
            (fun k => stackingShiftedPhase n m v x ⟨i.val,by omega⟩ k)
            (fun j => stackingShiftedPhase n m v x ⟨i.val+1,by omega⟩ j)) ∧
          ∃ E : (StackingFinitePhases n m × StackingHeightVariables n m) ≃L[ℝ]
              (StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)),
            HasFDerivAt (fun p => stackingFullMatchingMap n m v q 0 (0,p)) E.toContinuousLinearMap (x,Y) := by
  dsimp only
  obtain ⟨v,hv,K,hK,hlocal⟩ := stacking_exists_source_linear_ratio_gap_phases gamma B m
  refine ⟨v,hv,K,hK,?_⟩
  intro eps heps
  obtain ⟨q,delta,hq,hqe,hdelta,x,hbound,hforce,hsep,hgap,e,he⟩ := hlocal eps heps
  let Y := stackingCanonicalLimitHeight _ m v (fun r => q^(r-1)) x
  let E := stackingFullTriangularEquiv _ m e
    (fderiv ℝ (stackingHeightLimitConstant _ m v (fun r => q^(r-1))) x)
  refine ⟨q,delta,hq,hqe,hdelta,x,Y,hbound,?_,hsep,hgap,E,?_⟩
  · exact (stackingFullMatchingMap_canonical_zero_iff _ m v hv q 0 x).mpr hforce
  · exact stackingFullMatchingMap_zero_hasFDerivAt _ m v hv q 0 x Y delta hdelta hsep e he


end SteklovLean.Realization.Finite
