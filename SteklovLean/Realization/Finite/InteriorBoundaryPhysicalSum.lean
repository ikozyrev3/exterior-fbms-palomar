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
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- Both actual boundary coefficients of a far interior source have the
same uniform exponential decay, for every source and observation angle. -/
theorem interiorPole_boundary_far_uniform_coefficients :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ (p : InteriorCylinderPole c), Real.artanh c+1 ≤ (p.1.1 : ℝ) →
      ∀ θ : AddCircle (2*Real.pi),
      let ψ := Real.Angle.toReal (θ-p.1.2)
      |interiorCylinderPolePullback c p (Real.artanh c) ψ| ≤
        C*Real.exp (-((p.1.1 : ℝ)-Real.artanh c)) ∧
      |deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ| ≤
        C*Real.exp (-((p.1.1 : ℝ)-Real.artanh c)) := by
  obtain ⟨A,hA,hval⟩ := boundaryPoleJetSeries_far_bound 0 0
  obtain ⟨B,hB,hder⟩ := boundaryPoleJetSeries_far_bound 0 1
  refine ⟨2*(A+B),by positivity,?_⟩
  intro c hc hc1 p hp θ
  let ψ := Real.Angle.toReal (θ-p.1.2)
  let F : ℝ → ℝ := fun t => interiorCylinderPoleFieldExtension c p
    (boundaryCylinderPoint c (θ+(t : AddCircle (2*Real.pi))))
  let G : ℝ → ℝ := fun t => interiorCylinderPolePullback c p (Real.artanh c) (ψ+t)
  have hphase : p.1.2+(ψ : AddCircle (2*Real.pi)) = θ := by
    have he : (ψ : AddCircle (2*Real.pi)) = θ-p.1.2 := Real.Angle.coe_toReal _
    rw [he]
    abel
  have heq : F = G := by
    funext t
    dsimp [F,G,interiorCylinderPolePullback]
    rw [dite_eq_left le_rfl]
    congr 1
    apply Prod.ext
    · exact Subtype.ext rfl
    · change θ+(t : AddCircle (2*Real.pi)) = p.1.2+((ψ+t : ℝ) : AddCircle (2*Real.pi))
      rw [AddCircle.coe_add,← add_assoc,hphase]
  have hF0 := interiorCylinderPoleFieldExtension_boundary_eq_jetSeries hc hc1 p hp θ 0
  have hFd := interiorCylinderPoleFieldExtension_boundary_hasDerivAt hc hc1 p hp θ
  let α := Real.Angle.toReal ((p.1.2 : Real.Angle)-(θ : Real.Angle))
  change F 0 = 2*boundaryPoleJetSeries 0 0 c p.1.1 (α-0) at hF0
  have h0 : |F 0| ≤ 2*A*Real.exp (-((p.1.1 : ℝ)-Real.artanh c)) := by
    rw [hF0,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := hval c hc hc1 p.1.1 α hp
    nlinarith
  have h1 : |deriv F 0| ≤ 2*B*Real.exp (-((p.1.1 : ℝ)-Real.artanh c)) := by
    rw [hFd.deriv,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := hder c hc hc1 p.1.1 α hp
    nlinarith
  have hGd : deriv G 0 = deriv (fun y => interiorCylinderPolePullback c p (Real.artanh c) y) ψ := by
    dsimp [G]
    simp only [deriv_comp_const_add,add_zero]
  rw [heq] at h0 h1
  rw [hGd] at h1
  dsimp only [G] at h0
  simp only [add_zero] at h0
  constructor <;> nlinarith [Real.exp_pos (-((p.1.1 : ℝ)-Real.artanh c))]


end SteklovLean.Realization.Finite
