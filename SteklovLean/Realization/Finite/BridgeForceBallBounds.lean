module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.DoublingResidualReflection
public import SteklovLean.Realization.Finite.IndependentDoublingResiduals

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The norm bound on the independent force vector controls every original
force, including reflected and fixed angular indices. -/
theorem reflected_full_forces_le_independent_norm
    {γ b : ℕ} [NeZero γ] [NeZero b] {c d : ℝ}
    (A : FiniteDoublingData c (ZMod γ) (ZMod b))
    (href : FiniteDoublingDataReflected A) (F : IndependentDoublingForces γ b)
    (hF : independentFiniteDoublingForces d A = F) (q : ℝ) (hq : ‖F‖ ≤ q) :
    (∀ i, |finiteDoublingFullRadialForce d A i| ≤ q) ∧
    (∀ i, |finiteDoublingFullAngularForce d A i| ≤ q) ∧
    (∀ j, |finiteDoublingBoundaryForce d A j| ≤ q) := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
  have hr (i : EvenReflectionIndex γ) : |finiteDoublingFullRadialForce d A i.1| ≤ q := by
    have he : finiteDoublingFullRadialForce d A i.1 = F.1 i := by
      have hh := congrArg (fun v : IndependentDoublingForces γ b => v.1 i) hF
      exact hh
    rw [he,← Real.norm_eq_abs]
    exact (norm_le_pi_norm F.1 i).trans ((norm_fst_le F).trans hq)
  have ha (i : FreeReflectionIndex γ) : |finiteDoublingFullAngularForce d A i.1| ≤ q := by
    have he : finiteDoublingFullAngularForce d A i.1 = F.2.1 i := by
      have hh := congrArg (fun v : IndependentDoublingForces γ b => v.2.1 i) hF
      exact hh
    rw [he,← Real.norm_eq_abs]
    exact (norm_le_pi_norm F.2.1 i).trans ((norm_fst_le F.2).trans ((norm_snd_le F).trans hq))
  have hb (i : FreeReflectionIndex b) : |finiteDoublingBoundaryForce d A i.1| ≤ q := by
    have he : finiteDoublingBoundaryForce d A i.1 = F.2.2 i := by
      have hh := congrArg (fun v : IndependentDoublingForces γ b => v.2.2 i) hF
      exact hh
    rw [he,← Real.norm_eq_abs]
    exact (norm_le_pi_norm F.2.2 i).trans ((norm_snd_le F.2).trans ((norm_snd_le F).trans hq))
  constructor
  · intro i
    rcases evenReflectionIndex_covers i with ⟨j,hj⟩ | ⟨j,hj⟩
    · simpa [hj] using hr j
    · have h := hr j
      rw [hj,finiteDoublingFullRadialForce_reflection d A href i] at h
      exact h
  constructor
  · intro i
    by_cases hi : -i = i
    · have h := finiteDoublingFullAngularForce_reflection d A href i
      rw [hi] at h
      have he : finiteDoublingFullAngularForce d A i = 0 := by linarith
      simpa [he] using hq0
    · rcases freeReflectionIndex_covers i hi with ⟨j,hj⟩ | ⟨j,hj⟩
      · simpa [hj] using ha j
      · have h := ha j
        rw [hj,finiteDoublingFullAngularForce_reflection d A href i,abs_neg] at h
        exact h
  · intro i
    by_cases hi : -i = i
    · have h := finiteDoublingBoundaryForce_reflection d A href i
      rw [hi] at h
      have he : finiteDoublingBoundaryForce d A i = 0 := by linarith
      simpa [he] using hq0
    · rcases freeReflectionIndex_covers i hi with ⟨j,hj⟩ | ⟨j,hj⟩
      · simpa [hj] using hb j
      · have h := hb j
        rw [hj,finiteDoublingBoundaryForce_reflection d A href i,abs_neg] at h
        exact h


open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)
open ForceBallField


end SteklovLean.Realization.Finite.BridgeScale


