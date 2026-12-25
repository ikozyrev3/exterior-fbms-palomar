module

public import SteklovLean.Realization.Finite.StackingWeightedForce

@[expose] public section

noncomputable section
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Compact derivative bounds with an arbitrary normed target, so actual
physical shape coordinates can reuse the original finite parameter carrier. -/
theorem stackingFiniteParameter_compact_derivative_bounds (n : ℕ → ℕ) (m : ℕ)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (psi : (ℝ × StackingFinitePhases n m) → Z)
    (r : ℝ)
    (hs : ∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r, ContDiffAt ℝ ∞ psi t) :
    ∀ k : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ t ∈ Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r,
        ‖iteratedFDeriv ℝ k psi t‖ < D := by
  intro k
  let V := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × StackingFinitePhases n m)
    Z
  have hnorm : Continuous (fun a : V => ‖a‖) := by
    convert! (continuous_norm (E := V)) using 1
  have hc : ContinuousOn (fun t => ‖iteratedFDeriv ℝ k psi t‖)
      (Metric.closedBall (0 : ℝ × StackingFinitePhases n m) r) := by
    intro t ht
    have hd := (hs t ht).continuousAt_iteratedFDeriv (k := k) (by simp)
    have hn : ContinuousAt (fun t => ‖iteratedFDeriv ℝ k psi t‖) t := by
      convert! hnorm.continuousAt.comp hd using 1
    exact hn.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℝ × StackingFinitePhases n m) r).bddAbove_image hc
  refine ⟨max C 0+1,by positivity,?_⟩
  intro t ht
  have hb : ‖iteratedFDeriv ℝ k psi t‖ ≤ C := hC (Set.mem_image_of_mem _ ht)
  exact lt_of_le_of_lt (hb.trans (le_max_left _ _)) (by linarith)

/-- Actual native real angles, physical waist ratios and source height data. -/
abbrev StackingShapeCoordinates (n : ℕ → ℕ) (m : ℕ) :=
  ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) ×
    (((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) × StackingHeightVariables n m)

/-- Literal normalized physical coordinates used by the original matching fields. -/
def stackingShapeCoordinates (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : StackingNormalizedHeightInput n m) : StackingShapeCoordinates n m :=
  ((fun i j => stackingForceChartAngle n m v i j p),
    ((fun i j => stackingForceWaistFactor n m i j p),p.2.2))

/-- Smoothness is proved from actual angle and exponential waist formulas. -/
theorem stackingShapeCoordinates_contDiff (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) :
    ContDiff ℝ ∞ (stackingShapeCoordinates n m v) := by
  have ha : ContDiff ℝ ∞ (fun p : StackingNormalizedHeightInput n m =>
      fun i j => stackingForceChartAngle n m v i j p) :=
    contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j => stackingForceChartAngle_contDiff n m v i j))
  have hw : ContDiff ℝ ∞ (fun p : StackingNormalizedHeightInput n m =>
      fun i j => stackingForceWaistFactor n m i j p) :=
    contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j => stackingForceWaistFactor_contDiff n m i j))
  exact ha.prodMk (hw.prodMk contDiff_snd.snd)


end SteklovLean.Realization.Finite
