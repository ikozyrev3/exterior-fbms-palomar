module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.Holder.CircleParametricDerivative
public import SteklovLean.Realization.Analytic.Holder.CirclePositiveAverage

@[expose] public section

/-! # Positive circle convolution preserves actual C²,α jets
Coordinate derivatives commute with the integral by joint continuity. The
output compatibility and norm estimate are proved, not supplied as fields.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_4e684ad9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleKernelConvolutionMap (K F : C(AddCircle (2 * Real.pi), ℝ)) : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨fun x => ∫ y, K y * F (x - y) ∂AddCircle.haarAddCircle, by
    have hc : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) => K p.2 * F (p.1 - p.2)) :=
      (K.continuous.comp continuous_snd).mul (F.continuous.comp (continuous_fst.sub continuous_snd))
    simpa only [Measure.restrict_univ] using!
      continuous_parametric_integral_of_continuous (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) hc isCompact_univ⟩

theorem norm_circleKernelConvolutionMap_le (K F : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) :
    ‖circleKernelConvolutionMap K F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
  intro x
  exact norm_circle_positive_average_le K
    ⟨fun y => F (x - y), F.continuous.comp (continuous_const.sub continuous_id)⟩ hK hmass ‖F‖
    (fun y => F.norm_coe_le_norm (x - y))

theorem hasDerivAt_circle_translate (F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) (y : AddCircle (2 * Real.pi)) (t : ℝ) :
    HasDerivAt (fun x : ℝ => F ((x : AddCircle (2 * Real.pi)) - y))
      (G ((t : AddCircle (2 * Real.pi)) - y)) t := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  simpa only [AddCircle.coe_sub, one_mul, mul_one] using! (hd (t - y)).comp t ((hasDerivAt_id t).sub_const y)

theorem hasDerivAt_circleKernelConvolutionMap (K F G : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleKernelConvolutionMap K F (x : AddCircle (2 * Real.pi)))
      (circleKernelConvolutionMap K G (t : AddCircle (2 * Real.pi))) t := by
  have hsub : Continuous (fun p : ℝ × AddCircle (2 * Real.pi) => (p.1 : AddCircle (2 * Real.pi)) - p.2) :=
    ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_fst).sub continuous_snd
  exact hasDerivAt_circleIntegral_of_continuous
    (F := fun x y => K y * F ((x : AddCircle (2 * Real.pi)) - y))
    (G := fun x y => K y * G ((x : AddCircle (2 * Real.pi)) - y))
    ((K.continuous.comp continuous_snd).mul (F.continuous.comp hsub))
    ((K.continuous.comp continuous_snd).mul (G.continuous.comp hsub))
    (fun y x => (hasDerivAt_circle_translate F G hd y x).const_mul (K y)) t

def circleKernelAverageC2Jet (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (f : CircleC2Jet α) : CircleC2Jet α :=
  circleC2JetOfFunctions (circleKernelConvolutionMap K f.val.1) (circleKernelConvolutionMap K f.val.2.1)
    (circleKernelAverageSource K hK hmass f.val.2.2)
    (hasDerivAt_circleKernelConvolutionMap K _ _ (circleC2Jet_first_hasDerivAt f))
    (hasDerivAt_circleKernelConvolutionMap K _ (sourceToContinuousCLM α f.val.2.2) (circleC2Jet_second_hasDerivAt f))

theorem norm_circleKernelAverageC2Jet_le (K : C(AddCircle (2 * Real.pi), ℝ))
    (hK : ∀ y, 0 ≤ K y) (hmass : (∫ y, K y ∂AddCircle.haarAddCircle) = 1) {α : ℝ≥0}
    (f : CircleC2Jet α) : ‖circleKernelAverageC2Jet K hK hmass f‖ ≤ ‖f‖ := by
  rw [norm_circleC2Jet_eq, norm_circleC2Jet_eq]
  exact max_le_max (norm_circleKernelConvolutionMap_le K f.val.1 hK hmass)
    (max_le_max (norm_circleKernelConvolutionMap_le K f.val.2.1 hK hmass)
      (norm_circleKernelAverageSource_le K hK hmass f.val.2.2))

end Steklov.Realization.Analytic.Holder
