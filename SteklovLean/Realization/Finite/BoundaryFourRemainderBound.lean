module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Combine the four different losses before replacing the inverse
criticality by the logarithmic scale. -/
theorem verticalFourRemainders_bound
    {α r a τ d b M B K J D E : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hτ : 0 < τ) (hw : τ ≤ 4*a) (hd : 0 < d)
    (hM : 0 < M) (hb : |b| ≤ M)
    (hB : 0 < B) (hK : 0 < K) (hJ : 0 < J) (hD : 0 < D) (hE : 0 < E)
    (P U V I : ℂ → ℝ)
    (S : Set ℂ) (hu : UniqueDiffOn ℝ S)
    (hp : MemScaledHolder S 4 α r P ∧ scaledHolderNorm S 4 α r P ≤
      (B/(2*d)+K)*r^2*(1+|Real.log r|))
    (hg : MemScaledHolder S 4 α r U ∧ scaledHolderNorm S 4 α r U ≤ J*r^2)
    (hv : MemScaledHolder S 4 α r V ∧ scaledHolderNorm S 4 α r V ≤ D/d*M*r^2)
    (hi : MemScaledHolder S 4 α r I ∧ scaledHolderNorm S 4 α r I ≤ E*M*r^2) :
    let Q := a • P + (τ*(b/d)) • U + τ • V + τ • I
    MemScaledHolder S 4 α r Q ∧ scaledHolderNorm S 4 α r Q ≤
      a*((B+K+4*M*(J+D+E))*(1+d⁻¹)*r^2*(1+|Real.log r|)) := by
  intro Q
  have h1 := hp.1.const_smul hu a
  have h2 := hg.1.const_smul hu (τ*(b/d))
  have h3 := hv.1.const_smul hu τ
  have h4 := hi.1.const_smul hu τ
  have h12 := h1.add h2 hu
  have h123 := h12.add h3 hu
  refine ⟨h123.add h4 hu,?_⟩
  have hpn := (scaledHolderNorm_add_le hu h123 h4).trans
    (add_le_add (scaledHolderNorm_add_le hu h12 h3) le_rfl)
  have hnorm := add_le_add (add_le_add (scaledHolderNorm_add_le hu h1 h2)
    (le_refl (scaledHolderNorm S 4 α r (τ • V)))) (le_refl (scaledHolderNorm S 4 α r (τ • I)))
  apply (hpn.trans hnorm).trans
  rw [scaledHolderNorm_smul S hu hp.1,scaledHolderNorm_smul S hu hg.1,
    scaledHolderNorm_smul S hu hv.1,scaledHolderNorm_smul S hu hi.1]
  simp only [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos ha,abs_of_pos hτ,abs_of_pos hd]
  have hc : B/(2*d)+K ≤ (B+K)*(1+d⁻¹) := by
    rw [show B/(2*d) = B/2*d⁻¹ by ring]
    nlinarith [show 0 < B*d⁻¹ by positivity,show 0 < K*d⁻¹ by positivity]
  have hpp := mul_le_mul_of_nonneg_left (hp.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg r))
      (by positivity))) ha.le
  have hgg := mul_le_mul (mul_le_mul hw (div_le_div_of_nonneg_right hb hd.le)
    (by positivity) (by positivity)) hg.2 (scaledHolderNorm_nonneg ..) (by positivity)
  have hvv := mul_le_mul hw hv.2 (scaledHolderNorm_nonneg ..) (by positivity)
  have hii := mul_le_mul hw hi.2 (scaledHolderNorm_nonneg ..) (by positivity)
  apply (add_le_add (add_le_add (add_le_add hpp hgg) hvv) hii).trans
  have haux : (J+D)*d⁻¹+E ≤ (J+D+E)*(1+d⁻¹)*(1+|Real.log r|) := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (abs_nonneg _)))
    nlinarith [show 0 < E*d⁻¹ by positivity]
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left haux (show 0 ≤ 4*a*M*r^2 by positivity)]


end SteklovLean.Realization.Finite
