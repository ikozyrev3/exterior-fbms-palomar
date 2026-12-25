module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import SteklovLean.ContGrad

@[expose] public section

open Bundle Set
open scoped Manifold Topology BigOperators Bundle ContDiff
noncomputable section
/-!
# Hessian and Laplacian relative to a supplied connection

For a Riemannian manifold and an explicitly supplied tangent covariant derivative, this file
defines the covariant Hessian of a scalar function as the derivative of its metric gradient and
the trace Hessian.  The definitions are deliberately relative to the supplied connection.

## Limitations

No regularity, metric compatibility, torsion-freeness, Levi--Civita uniqueness, Sobolev mapping
property, or agreement with the paper's Laplace--Beltrami operator is asserted here.
-/

namespace SteklovLean.CovariantHessian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def hessian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov (ContGrad.grad I f) x


omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A `C⁰` supplied connection sends a `C¹` gradient section to a continuous Hessian section.
This is a section-valued statement; it deliberately does not assert continuity or measurability of
the operator norm, whose Hom-bundle norm calculus is a separate missing ingredient. -/
theorem hessian_contMDiff_zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f))) :
    letI hess (x : M) : TotalSpace (E →L[ℝ] E)
        (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) := ⟨x, hessian I cov f x⟩
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0 hess := by
  apply contMDiffOn_univ.mp
  simpa only [hessian] using hcov.contMDiff.contMDiff hgrad.contMDiffOn

/- The preceding order-zero result is the first instance of the general section API.  Keeping
   the order parameter explicit is useful for the later C¹ chart-assembled connection work, while
   the regularity of the gradient remains an honest input rather than an inferred Sobolev fact. -/

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A continuous Hessian section can be applied to any supplied continuous tangent section.
This is the bundle-valued application seam used by local coordinate reductions; it does not
assert continuity of the Hessian operator norm. -/
theorem hessian_continuousOn_apply_of_continuous_section
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : cov.ContMDiffCovariantDerivative 0) {f : M → ℝ}
    (hgrad : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% (ContGrad.grad I f)))
    {v : ∀ x : M, TangentSpace I x} {s : Set M}
    (hv : ContinuousOn (fun x ↦ TotalSpace.mk' E x (v x)) s) :
    ContinuousOn
      (fun x ↦ TotalSpace.mk' E x (hessian I cov f x (v x))) s := by
  have hhess : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (hessian I cov f x)) :=
    hessian_contMDiff_zero I cov hcov hgrad
  exact hhess.continuous.continuousOn.clm_bundle_apply hv


/- A local frame on a set only gives continuity on that set.  This variant is kept separate from
the global theorem so a chart trivialization cannot be mistaken for a global frame. -/


/- The corresponding restriction-level density statement is the honest API for a local chart
frame. -/


def laplacian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (hessian I cov f x).toLinearMap


end SteklovLean.CovariantHessian

section AxiomCheck


end AxiomCheck
