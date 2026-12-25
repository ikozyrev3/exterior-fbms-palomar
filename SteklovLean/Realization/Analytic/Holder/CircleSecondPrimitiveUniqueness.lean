module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CircleC2Ext
public import SteklovLean.Realization.Analytic.Holder.CircleConvolutionSmoothing
public import SteklovLean.Realization.Analytic.Holder.CircleMeanZeroCarriers
public import SteklovLean.Realization.Analytic.Holder.CircleMomentExt
public import SteklovLean.Realization.Analytic.Holder.CircleParametricSynthesis

@[expose] public section

/-! Uniqueness of the actual periodic second-derivative problem after fixing
its Haar mean. No derivative equation is assumed for a constructed witness. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_6eaea499_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem circleMeanZeroC2_eq_zero_of_second_zero {α : ℝ≥0} (f : CircleMeanZeroC2Jet α)
    (hf : f.val.val.2.2=0) : f=0 := by
  have hv : f.val.val.1=0 := by
    apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
    intro sine n
    cases n with
    | zero =>
      simp only [Nat.cast_zero]
      cases sine
      · have hm := (mem_circleMeanZeroC2Submodule_iff f.val).mp f.property
        simpa only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
          fourier_zero,Complex.one_re,one_mul,circleMean] using hm
      · simp only [angularMoment,realAngularMode,ite_true,circleSine,fourier_zero,
          Complex.one_im,zero_mul,MeasureTheory.integral_zero]
    | succ n =>
      have hm := angularMoment_second_coordinate_derivative f.val.val.1 f.val.val.2.1
        (sourceToContinuousCLM α f.val.val.2.2)
        (circleC2Jet_first_hasDerivAt f.val) (circleC2Jet_second_hasDerivAt f.val) sine (n.succ : ℤ)
      have hz : angularMoment (2*Real.pi) (sourceToContinuousCLM α f.val.val.2.2) sine (n.succ : ℤ)=0 := by
        rw [hf,map_zero]
        exact (Neck.continuousAngularMomentCLM sine (n.succ : ℤ)).map_zero
      rw [hz] at hm
      have hn : ((n.succ : ℕ) : ℤ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
      have hne : -((((n.succ : ℕ) : ℤ) : ℝ)^2)≠0 :=
        neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hn))
      exact (mul_eq_zero.mp hm.symm).resolve_left hne
  apply Subtype.ext
  apply circleC2Jet_ext_value
  intro θ
  exact DFunLike.congr_fun hv θ


end Steklov.Realization.Analytic.Holder
