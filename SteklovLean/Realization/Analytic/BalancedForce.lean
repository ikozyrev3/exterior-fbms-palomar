module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.IndependentDoublingResiduals
public import SteklovLean.Realization.Nonlinear.Brouwer

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

/-! **The fixed point of thm:existence for the doublings, in terms of the amplitudes.** By lem:pairing the actual force at a bridge is `-c P z` with `c > 0` and `P` close to `-Id`; by prop:forcemap it is close to the prescribed force `F`. So the rescaled amplitudes `c z(F)` are close to `F` and
continuous in `F`, and Brouwer's theorem for this map gives a force with `z(F) = 0`; the components that are not in the space of forces vanish by the reflection symmetry. The continuity of the flux integrals is not used. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Filter Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField
set_option autoImplicit false

/-- `f` is the force `-c P z` with a matrix `P` at distance at most `1/8` from `-Id`. -/
def IsFullPairing (c : ℝ) (z : ℝ × ℝ) (f : ℝ × ℝ) : Prop :=
  ∃ P : Fin 2 → Fin 2 → ℝ, (∀ i j, |P i j - (if i = j then -1 else 0)| ≤ 1 / 8) ∧ f.1 = -c * (P 0 0 * z.1 + P 0 1 * z.2) ∧ f.2 = -c * (P 1 0 * z.1 + P 1 1 * z.2)

/-- `f` is the force `-c P z` with a number `P` at distance at most `1/8` from `-1`. -/
def IsHalfPairing (c z f : ℝ) : Prop := ∃ P : ℝ, |P + 1| ≤ 1 / 8 ∧ f = -c * (P * z)

theorem IsFullPairing.near {c r : ℝ} {z f F : ℝ × ℝ} (h : IsFullPairing c z f) (h1 : |f.1 - F.1| ≤ r / 2) (h2 : |f.2 - F.2| ≤ r / 2) (b1 : |F.1| ≤ r) (b2 : |F.2| ≤ r) : |c * z.1 - F.1| ≤ r ∧ |c * z.2 - F.2| ≤ r := by
  obtain ⟨P, hP, e1, e2⟩ := h
  have key {p q x y f F : ℝ} (hp : |p + 1| ≤ 1 / 8) (hq : |q| ≤ 1 / 8) (e : f = -(p * x + q * y)) (hf : |f - F| ≤ r / 2) : |x - F| ≤ r / 2 + (|x| + |y|) / 8 := by
    have a : x - F = (f - F) + ((p + 1) * x + q * y) := by rw [e]; ring
    rw [a]
    have b := abs_add_le (f - F) ((p + 1) * x + q * y)
    have c := abs_add_le ((p + 1) * x) (q * y)
    rw [abs_mul, abs_mul] at c
    nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg x), mul_le_mul_of_nonneg_right hq (abs_nonneg y)]
  have p00 := hP 0 0
  have p01 := hP 0 1
  have p10 := hP 1 0
  have p11 := hP 1 1
  simp only [if_true, sub_neg_eq_add, show ((0 : Fin 2) = 1) = False from by simp, show ((1 : Fin 2) = 0) = False from by simp, if_false, sub_zero] at p00 p01 p10 p11
  have k1 := key (x := c * z.1) (y := c * z.2) p00 p01 (by rw [e1]; ring) h1
  have k2 := key (x := c * z.2) (y := c * z.1) p11 p10 (by rw [e2]; ring) h2
  have t1 : |c * z.1| ≤ |c * z.1 - F.1| + |F.1| := by simpa using abs_add_le (c * z.1 - F.1) F.1
  have t2 : |c * z.2| ≤ |c * z.2 - F.2| + |F.2| := by simpa using abs_add_le (c * z.2 - F.2) F.2
  constructor <;> linarith

theorem IsHalfPairing.near {c r z f F : ℝ} (h : IsHalfPairing c z f) (h1 : |f - F| ≤ r / 2) (b1 : |F| ≤ r) : |c * z - F| ≤ r := by
  obtain ⟨P, hP, e⟩ := h
  have a : c * z - F = (f - F) + (P + 1) * (c * z) := by rw [e]; ring
  have b := abs_add_le (f - F) ((P + 1) * (c * z))
  rw [← a, abs_mul] at b
  have t : |c * z| ≤ |c * z - F| + |F| := by simpa using abs_add_le (c * z - F) F
  have k := mul_le_mul_of_nonneg_right hP (abs_nonneg (c * z))
  have r0 := (abs_nonneg F).trans b1
  linarith

/-- The prescribed angular force at the centre `i`: zero at the centres fixed by the reflection. -/
def prescribedAngular {γ b : ℕ} [NeZero γ] [NeZero b] (F : IndependentDoublingForces γ b) (i : ZMod γ) : ℝ := if h : i.val < (-i).val then F.2.1 ⟨i, h⟩ else 0

/-- **A force with vanishing amplitudes.** `zF`, `zH` are continuous amplitudes on the ball of radius `r` with the reflection symmetry `i ↦ -i`, `cF`, `cH` positive continuous factors; the actual forces `fF`, `fH` satisfy the pairing and are `r / 2`-close to the prescribed ones at one centre of each orbit of the reflection. -/
theorem exists_balanced_force {γ b : ℕ} [NeZero γ] [NeZero b] {r : ℝ} (hr : 0 ≤ r) {zF fF : closedBall (0 : IndependentDoublingForces γ b) r → ZMod γ → ℝ × ℝ} {zH fH : closedBall (0 : IndependentDoublingForces γ b) r → ZMod b → ℝ}
    {cF : closedBall (0 : IndependentDoublingForces γ b) r → ZMod γ → ℝ} {cH : closedBall (0 : IndependentDoublingForces γ b) r → ZMod b → ℝ} (hzF : Continuous zF) (hzH : Continuous zH) (hcF : Continuous cF) (hcH : Continuous cH) (pF : ∀ F i, 0 < cF F i) (pH : ∀ F j, 0 < cH F j)
    (sF : ∀ F i, zF F (-i) = ((zF F i).1, -(zF F i).2)) (sH : ∀ F j, zH F (-j) = -zH F j)
    (hF : ∀ F i, IsFullPairing (cF F i) (zF F i) (fF F i)) (hH : ∀ F j, IsHalfPairing (cH F j) (zH F j) (fH F j)) (nF : ∀ F (i : EvenReflectionIndex γ), |(fF F i.1).1 - F.1.1 i| ≤ r / 2 ∧ |(fF F i.1).2 - prescribedAngular F.1 i.1| ≤ r / 2)
    (nH : ∀ F (j : FreeReflectionIndex b), |fH F j.1 - F.1.2.2 j| ≤ r / 2) : ∃ F, zF F = 0 ∧ zH F = 0 := by
  classical
  let Q : closedBall (0 : IndependentDoublingForces γ b) r → IndependentDoublingForces γ b := fun F => (fun i => cF F i.1 * (zF F i.1).1, fun i => cF F i.1 * (zF F i.1).2, fun j => cH F j.1 * zH F j.1)
  have hQ : Continuous Q := by
    refine (continuous_pi fun i => ?_).prodMk ((continuous_pi fun i => ?_).prodMk (continuous_pi fun j => ?_))
    · exact ((continuous_apply i.1).comp hcF).mul (continuous_fst.comp ((continuous_apply i.1).comp hzF))
    · exact ((continuous_apply i.1).comp hcF).mul (continuous_snd.comp ((continuous_apply i.1).comp hzF))
    · exact ((continuous_apply j.1).comp hcH).mul ((continuous_apply j.1).comp hzH)
  let P : IndependentDoublingForces γ b → IndependentDoublingForces γ b := fun F => if h : F ∈ closedBall 0 r then Q ⟨F, h⟩ else 0
  have eP (F : closedBall (0 : IndependentDoublingForces γ b) r) : P F.1 = Q F := dite_eq_left F.2
  have hP : ContinuousOn P (closedBall 0 r) := continuousOn_iff_continuous_domRestrict.mpr (hQ.congr fun F => (eP F).symm)
  obtain ⟨F, hF', e, -⟩ := Nonlinear.Brouwer.exists_zero_of_near_id hr hP fun F h => by
    have n : ‖F‖ ≤ r := mem_closedBall_zero_iff.mp h
    have b1 (i) : |F.1 i| ≤ r := (norm_le_pi_norm F.1 i).trans ((norm_fst_le F).trans n)
    have b2 (i) : |F.2.1 i| ≤ r := (norm_le_pi_norm F.2.1 i).trans ((norm_fst_le F.2).trans ((norm_snd_le F).trans n))
    have b3 (j) : |F.2.2 j| ≤ r := (norm_le_pi_norm F.2.2 j).trans ((norm_snd_le F.2).trans ((norm_snd_le F).trans n))
    have b4 (i : ZMod γ) : |prescribedAngular F i| ≤ r := by
      unfold prescribedAngular
      split_ifs with h
      · exact b2 ⟨i, h⟩
      · simpa using hr
    have q (i : EvenReflectionIndex γ) := (hF ⟨F, h⟩ i.1).near (F := (F.1 i, prescribedAngular F i.1)) (nF ⟨F, h⟩ i).1 (nF ⟨F, h⟩ i).2 (b1 i) (b4 i.1)
    have q2 (i : FreeReflectionIndex γ) : |cF ⟨F, h⟩ i.1 * (zF ⟨F, h⟩ i.1).2 - F.2.1 i| ≤ r := by
      have a := (q ⟨i.1, i.2.le⟩).2
      rwa [show prescribedAngular F i.1 = F.2.1 i from dite_eq_left i.2] at a
    rw [show P F = Q ⟨F, h⟩ from eP ⟨F, h⟩]
    exact norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hr).mpr fun i => (q i).1, norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg hr).mpr q2, (pi_norm_le_iff_of_nonneg hr).mpr fun j => (hH ⟨F, h⟩ j.1).near (nH ⟨F, h⟩ j) (b3 j)⟩⟩
  rw [show P F = Q ⟨F, hF'⟩ from eP ⟨F, hF'⟩] at e
  have e1 (i : EvenReflectionIndex γ) : (zF ⟨F, hF'⟩ i.1).1 = 0 := (mul_eq_zero.mp (congrFun (congrArg Prod.fst e) i)).resolve_left (pF _ _).ne'
  have e2 (i : FreeReflectionIndex γ) : (zF ⟨F, hF'⟩ i.1).2 = 0 := (mul_eq_zero.mp (congrFun (congrArg (fun q => q.2.1) e) i)).resolve_left (pF _ _).ne'
  have e3 (j : FreeReflectionIndex b) : zH ⟨F, hF'⟩ j.1 = 0 := (mul_eq_zero.mp (congrFun (congrArg (fun q => q.2.2) e) j)).resolve_left (pH _ _).ne'
  refine ⟨⟨F, hF'⟩, funext fun i => Prod.ext ?_ ?_, funext fun j => ?_⟩
  · rcases le_total i.val (-i).val with h | h
    · exact e1 ⟨i, h⟩
    · have a := e1 ⟨-i, by rwa [neg_neg]⟩
      rwa [sF] at a
  · rcases lt_trichotomy i.val (-i).val with h | h | h
    · exact e2 ⟨i, h⟩
    · have a := congrArg Prod.snd (sF ⟨F, hF'⟩ i)
      rw [← ZMod.val_injective γ h] at a
      change _ = -_ at a
      change _ = (0 : ℝ)
      linarith
    · have a := e2 ⟨-i, by rwa [neg_neg]⟩
      rw [sF] at a
      exact neg_eq_zero.mp a
  · rcases lt_trichotomy j.val (-j).val with h | h | h
    · exact e3 ⟨j, h⟩
    · have a := sH ⟨F, hF'⟩ j
      rw [← ZMod.val_injective b h] at a
      change _ = (0 : ℝ)
      linarith
    · have a := e3 ⟨-j, by rwa [neg_neg]⟩
      rw [sH] at a
      exact neg_eq_zero.mp a


end Steklov.Realization.Analytic
