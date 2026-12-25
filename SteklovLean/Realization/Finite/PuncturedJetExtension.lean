module

public import SteklovLean.Realization.Finite.NativeQuadraticLogJets

@[expose] public section

/-! Extension of equality across an isolated puncture. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

theorem eventuallyEq_of_punctured_eq_of_continuousAt
    {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
    {f g : E → F} {z : E} [(𝓝[≠] z).NeBot]
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (he : f =ᶠ[𝓝[≠] z] g) : f =ᶠ[𝓝 z] g := by
  have hz : f z = g z := tendsto_nhds_unique
    ((tendsto_nhdsWithin_of_tendsto_nhds hf.tendsto).congr' he)
    (tendsto_nhdsWithin_of_tendsto_nhds hg.tendsto)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
  by_cases h : x = z
  · simpa [h] using hz
  · exact hx h

end SteklovLean.Realization.Finite

namespace SteklovLean.Realization.Finite

/-- Independent native lifts with fixed source and displacement in the
radial-angular plane. -/
def nativeFixedSourceCoordinates (a : ℝ) (w : ℝ × ℝ) : ArticlePoleCoordinates :=
  ((a+w.1,a),(w.2,0))

theorem nativeFixedSourceCoordinates_relative (a : ℝ) (w : ℝ × ℝ) :
    polePlaneCoordinates (articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)) = w := by
  rw [relativePlane_coordinates]
  ext <;> simp [nativeFixedSourceCoordinates]

theorem nativeFixedSourceCoordinates_zero (a : ℝ) :
    articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a 0) = 0 := by
  change Complex.orthonormalBasisOneI.repr
    (articlePoleRelativeDisplacement (nativeFixedSourceCoordinates a 0)) = 0
  simp [articlePoleRelativeDisplacement, nativeFixedSourceCoordinates]

theorem nativeFixedSourceCoordinates_ne {a : ℝ} {w : ℝ × ℝ} (hw : w ≠ 0) :
    articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w) ≠ 0 := by
  intro hh
  have he := nativeFixedSourceCoordinates_relative a w
  rw [hh] at he
  have h0 : polePlaneCoordinates (0 : PolePlane) = 0 := by
    rw [polePlaneCoordinates_eq_clm, map_zero]
  rw [h0] at he
  exact hw he.symm

theorem nativeFixedSourceCoordinates_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (nativeFixedSourceCoordinates a) := by
  unfold nativeFixedSourceCoordinates
  fun_prop

end SteklovLean.Realization.Finite
