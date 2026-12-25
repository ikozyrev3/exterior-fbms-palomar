module

public import SteklovLean.FinitePunctureHausdorff
public import SteklovLean.Realization.Finite.NativeEndPlaneLimits

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold Topology
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


/-- Local separation from every old point follows from escape of the
inverse coordinate. The desired infinity condition is proved, not assumed. -/
theorem RegularGraphEndPresentation.puncture_lies_at_infinity
    (G : RegularGraphEndPresentation F.toFun) (q : OpenPartialHomeomorph M ℂ)
    {R : ℝ} (hR : 0 < R) (ht : q.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < R})
    (hi : Tendsto q.symm (𝓝[≠] (0 : ℂ))
      (nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous))) :
    FinitePunctureHausdorff.PuncturesLieAtInfinity (fun _ : Unit ↦ q) (fun _ ↦ R) := by
  intro x j
  let T := ‖G.horizontal x‖+1
  have hh := (G.horizontal_norm_native_end_tendsto F.contMDiff_two.continuous).comp hi
  have hf : ∀ᶠ w in 𝓝[≠] (0 : ℂ), T < ‖G.horizontal (q.symm w)‖ :=
    hh.eventually (eventually_gt_atTop T)
  obtain ⟨ε,hε,hbound⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
  let δ := min ε (R/2)
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδR : δ < R := (min_le_right _ _).trans_lt (by linarith)
  let U := {y : M | ‖G.horizontal y‖ < T}
  have hU : IsOpen U := isOpen_lt (G.horizontal_continuous F.contMDiff_two.continuous).norm continuous_const
  refine ⟨δ,hδ,hδR,U,hU,by dsimp [U,T]; linarith,?_⟩
  intro y hy hys
  by_contra h
  have hsmall : ‖q y‖ < δ := lt_of_not_ge h
  have hqt := q.map_source hys
  rw [ht] at hqt
  have hlarge := hbound (y := q y) (by simpa only [dist_zero_right] using hsmall.trans_le (min_le_left ε (R/2)))
    (by simpa using hqt.1)
  rw [q.left_inv hys] at hlarge
  exact (not_lt_of_ge hy.le) hlarge


open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


end SteklovLean.Realization.Finite


