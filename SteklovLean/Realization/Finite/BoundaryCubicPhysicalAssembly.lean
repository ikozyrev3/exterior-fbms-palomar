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
public import SteklovLean.Realization.Finite.ScaledHolderIsometry
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The physical first-order Taylor remainder with a specified true jet. -/
def physicalCentered (f : ℂ → ℝ) (L : ℂ →L[ℝ] ℝ) : ℂ → ℝ :=
  fun z => f z-(f 0+L z)

/-- A local quadratic-logarithmic scaled Hölder estimate. -/
def PhysicalQuadraticLogHolder (k : ℕ) (α : ℝ) (f : ℂ → ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
    MemScaledHolder (complexHalfAnnulus r (2*r)) k α r f ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f ≤ C*r^2*(1+|Real.log r|)

/-- The scaled quadratic-logarithmic class is stable under addition. -/
theorem physicalQuadraticLogHolder_add {k : ℕ} {α : ℝ} {f g : ℂ → ℝ}
    (hf : PhysicalQuadraticLogHolder k α f) (hg : PhysicalQuadraticLogHolder k α g) :
    PhysicalQuadraticLogHolder k α (f+g) := by
  obtain ⟨ε₁,C₁,hε₁,hC₁,hf⟩ := hf
  obtain ⟨ε₂,C₂,hε₂,hC₂,hg⟩ := hg
  refine ⟨min ε₁ ε₂,C₁+C₂,lt_min hε₁ hε₂,by positivity,?_⟩
  intro r hr hre
  have h1 := hf r hr (hre.trans_le (min_le_left _ _))
  have h2 := hg r hr (hre.trans_le (min_le_right _ _))
  let D := complexHalfAnnulus r (2*r)
  have hD : UniqueDiffOn ℝ D := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  refine ⟨h1.1.add h2.1 hD,?_⟩
  have hh := scaledHolderNorm_add_le hD h1.1 h2.1
  exact hh.trans (by nlinarith [h1.2,h2.2])

/-- Centering commutes exactly with addition, including the chosen jets. -/
theorem physicalCentered_add (f g : ℂ → ℝ) (L M : ℂ →L[ℝ] ℝ) :
    physicalCentered (f+g) (L+M) = physicalCentered f L + physicalCentered g M := by
  funext z
  simp only [physicalCentered,Pi.add_apply,add_apply]
  ring

/-- A quadratic estimate implies the common quadratic-logarithmic one. -/
theorem physicalQuadraticLogHolder_of_quadratic {k : ℕ} {α : ℝ} {f : ℂ → ℝ}
    (hf : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r f ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f ≤ C*r^2) :
    PhysicalQuadraticLogHolder k α f := by
  obtain ⟨ε,C,hε,hC,hf⟩ := hf
  refine ⟨ε,C,hε,hC,?_⟩
  intro r hr hre
  obtain ⟨hm,hb⟩ := hf r hr hre
  refine ⟨hm,hb.trans ?_⟩
  nlinarith [mul_nonneg (mul_nonneg hC.le (sq_nonneg r)) (abs_nonneg (Real.log r))]


end SteklovLean.Realization.Finite
