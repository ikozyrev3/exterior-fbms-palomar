module

public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonUniform
import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # Actual Poisson continuity in radius, including the closed boundary -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Filter Set
local instance localInstance_88eb218c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem continuous_poissonKernel_radius :
    Continuous (fun p : Ico (0 : ℝ) 1 × AddCircle (2 * Real.pi) =>
      circlePoissonKernel p.1.val p.2) := by
  have hc : Continuous (fun p : Ico (0 : ℝ) 1 × AddCircle (2 * Real.pi) =>
      (fourier 1 p.2 : ℂ)) := (map_continuous (fourier 1)).comp continuous_snd
  have hr : Continuous (fun p : Ico (0 : ℝ) 1 × AddCircle (2 * Real.pi) =>
      (p.1.val : ℂ)) := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  unfold circlePoissonKernel poissonKernel
  exact (((hc.sub continuous_const).norm.pow 2).sub ((hr.sub continuous_const).norm.pow 2)).div
    (((hc.sub continuous_const).sub (hr.sub continuous_const)).norm.pow 2)
    (fun p => pow_ne_zero _ (norm_ne_zero_iff.mpr (by
      simpa only [sub_zero] using circlePoissonKernel_denominator_ne p.1.property.1 p.1.property.2 p.2)))

/-- Interior-radius continuity is derived from the actual parametric
integral; continuity of an abstract multiplier is not assumed. -/
theorem continuous_circlePoisson_radius (F : C(AddCircle (2 * Real.pi), ℝ)) :
    Continuous (fun r : Ico (0 : ℝ) 1 =>
      circlePoissonContinuousCLM r.property.1 r.property.2 F) := by
  let : LocallyCompactSpace (Ico (0 : ℝ) 1) := isLocallyClosed_Ico.locallyCompactSpace
  apply ContinuousMap.continuous_of_continuous_uncurry _
  change Continuous (fun p : Ico (0 : ℝ) 1 × AddCircle (2 * Real.pi) =>
    ∫ y, circlePoissonKernel p.1.val y * F (p.2 - y) ∂AddCircle.haarAddCircle)
  have hk : Continuous (fun p : (Ico (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
      circlePoissonKernel p.1.1.val p.2) :=
    by
      have hp : Continuous (fun p : (Ico (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) => (p.1.1, p.2)) := by fun_prop
      have hc := continuous_poissonKernel_radius.comp hp
      simpa only [Function.comp_def] using! hc
  have hf : Continuous (fun p : (Ico (0 : ℝ) 1 × AddCircle (2 * Real.pi)) × AddCircle (2 * Real.pi) =>
      F (p.1.2 - p.2)) := F.continuous.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous
      (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) (hk.mul hf) isCompact_univ

/-- Strong continuity on the full closed radius interval. At r=1 the
family has value F, and the left limit is proved from uniform convergence. -/
theorem continuousOn_circlePoissonFamily (F : C(AddCircle (2 * Real.pi), ℝ)) :
    ContinuousOn (fun r => circlePoissonFamily r F) (Icc (0 : ℝ) 1) := by
  intro r hr
  by_cases h1 : r = 1
  · subst r
    have hv : circlePoissonFamily 1 F = F := by simp [circlePoissonFamily]
    have hlt : ContinuousWithinAt (fun r => circlePoissonFamily r F) (Iio (1 : ℝ)) 1 := by
      rw [ContinuousWithinAt, hv]
      exact tendsto_circlePoissonFamily F
    exact (continuousWithinAt_Iio_iff_Iic.mp hlt).mono (fun x hx => hx.2)
  · have hr1 : r < 1 := lt_of_le_of_ne hr.2 h1
    have hi : ContinuousOn (fun r => circlePoissonFamily r F) (Ico (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (fun r : Ico (0 : ℝ) 1 => circlePoissonFamily r.val F) =
          (fun r : Ico (0 : ℝ) 1 => circlePoissonContinuousCLM r.property.1 r.property.2 F) := by
        funext r
        rw [circlePoissonFamily_eq r.property.1 r.property.2]
      change Continuous (fun r : Ico (0 : ℝ) 1 => circlePoissonFamily r.val F)
      rw [he]
      exact continuous_circlePoisson_radius F
    exact (hi r ⟨hr.1, hr1⟩).mono_of_mem_nhdsWithin
      (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr1)] with x hx hx1
        exact ⟨hx.1, hx1⟩)

def circlePoissonClosedRadius (F : C(AddCircle (2 * Real.pi), ℝ)) :
    C(Icc (0 : ℝ) 1, C(AddCircle (2 * Real.pi), ℝ)) :=
  ⟨fun r => circlePoissonFamily r.val F,
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_circlePoissonFamily F)⟩

@[simp] theorem circlePoissonClosedRadius_one (F : C(AddCircle (2 * Real.pi), ℝ)) :
    circlePoissonClosedRadius F ⟨1, by constructor <;> norm_num⟩ = F := by
  change circlePoissonFamily 1 F = F
  simp [circlePoissonFamily]

/-- Actual coordinate differentiation commutes with Poisson averaging,
including the identity branch at the boundary radius. -/
theorem hasDerivAt_circlePoissonFamily (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) (r t : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonFamily r F (x : AddCircle (2 * Real.pi)))
      (circlePoissonFamily r G (t : AddCircle (2 * Real.pi))) t := by
  unfold circlePoissonFamily
  split_ifs with h
  · exact hasDerivAt_circleKernelConvolutionMap
      ⟨circlePoissonKernel r, continuous_circlePoissonKernel h.1 h.2⟩ F G hd t
  · exact hd t

end Steklov.Realization.Analytic.Holder
