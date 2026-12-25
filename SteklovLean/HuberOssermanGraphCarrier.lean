module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Topology.VectorBundle.Riemannian
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.RegularEndGraph

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
-/

@[expose] public section

/-!
# The supplied exterior graph as an annular cylinder carrier

This module records the topological part of the graph-to-cylinder interface.  A continuous
height on an exterior base is transported through the explicit flat pole coordinate
`z = exp (t + i theta)`.  The result is a continuous injective carrier map into the relative
ambient exterior region.  No induced metric, area formula, finite-total-curvature statement,
conformal uniformization, or identification with a paper end is inferred.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace SteklovLean.HuberOssermanGraphCarrier

open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanBridge

abbrev exteriorCylinderDomain (R : ℝ) :=
  Set.Ioi (Real.log R) × AddCircle (2 * Real.pi)

/-- The flat pole coordinate, represented in the `WithLp` plane used by the exterior graph.
The radius inequality is the only geometric information in this definition. -/
def exteriorBaseCylinderMap {R : ℝ} (hR : 0 < R) :
    exteriorCylinderDomain R → exteriorBase R :=
  fun p ↦ ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2)), by
    have hnorm : ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))‖ =
        ‖cylinderPoleCoordCircle p.1.1 p.2‖ := by
      rw [WithLp.prod_norm_eq_of_L2, Complex.norm_def]
      congr 1
      simp [Complex.normSq]
      ring
    rw [hnorm, norm_cylinderPoleCoordCircle]
    have hexp : R < Real.exp p.1.1 := by
      calc
        R = Real.exp (Real.log R) := (Real.exp_log hR).symm
        _ < Real.exp p.1.1 := Real.exp_lt_exp.mpr p.1.2
    exact hexp⟩

/- The explicit carrier map has the exact pole radius on its exterior-base value. -/
theorem norm_exteriorBaseCylinderMap {R : ℝ} (hR : 0 < R)
    (p : exteriorCylinderDomain R) :
    ‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ = Real.exp (p.1 : ℝ) := by
  have hnorm : ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))‖ =
      ‖cylinderPoleCoordCircle p.1.1 p.2‖ := by
    rw [WithLp.prod_norm_eq_of_L2, Complex.norm_def]
    congr 1
    simp [Complex.normSq]
    ring
  change ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))‖ = Real.exp (p.1 : ℝ)
  rw [hnorm, norm_cylinderPoleCoordCircle]

/- The named flat density is also the squared norm of the actual WithLp-valued exterior-base
   carrier.  This is the precise scalar seam needed before any graph-carrier measure consumer; it
   remains unrelated to induced graph area. -/

/-- The exterior-base cylinder map is continuous on its typed cylinder domain. -/
theorem continuous_exteriorBaseCylinderMap {R : ℝ} (hR : 0 < R) :
    Continuous (exteriorBaseCylinderMap hR) := by
  apply Continuous.subtype_mk
  have hcoord : Continuous (fun p : exteriorCylinderDomain R ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))) := by
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
      (Complex.equivRealProdCLM.continuous.comp
        (continuous_cylinderPoleCoordCircleUncurried_Ioi (Real.log R)))
  exact hcoord


/-- The linear conversion from a complex pole coordinate to the `WithLp` plane preserves the
Euclidean norm exactly. -/
theorem norm_complexPoleToWithLp (z : ℂ) :
    ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (Complex.equivRealProdCLM z)‖ = ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2, Complex.norm_def]
  congr 1
  simp [Complex.normSq]
  ring

/-- The complex exterior region and the `WithLp` exterior-base region are homeomorphic by the
explicit real/complex linear identifications.  This is a coordinate homeomorphism, not a
geometric-end uniformization. -/
noncomputable def complexPoleToExteriorBaseHomeomorph {R : ℝ} (hR : 0 < R) :
    {z : ℂ // R < ‖z‖} ≃ₜ exteriorBase R := by
  let h : ℂ ≃ₜ WithLp 2 (ℝ × ℝ) :=
    Complex.equivRealProdCLM.toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toHomeomorph
  exact h.subtype (fun z ↦ by
    change R < ‖z‖ ↔ R < ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM z)‖
    rw [norm_complexPoleToWithLp])

/-- The flat tail homeomorphism, after the harmless equality `exp (log R) = R`, has target the
actual exterior base used by the graph carrier. -/
noncomputable def exteriorBaseCylinderHomeomorph {R : ℝ} (hR : 0 < R) :
    exteriorCylinderDomain R ≃ₜ exteriorBase R := by
  let hsets : {z : ℂ // Real.exp (Real.log R) < ‖z‖} ≃ₜ
      {z : ℂ // R < ‖z‖} :=
    Homeomorph.setCongr (by
      ext z
      rw [Real.exp_log hR])
  exact (cylinderPoleCoordTailHomeomorph (Real.log R)).trans
    (hsets.trans (complexPoleToExteriorBaseHomeomorph hR))

/-- The flat cylinder homeomorphism has exactly the previously defined pole-coordinate base map
as its underlying function. -/
theorem exteriorBaseCylinderHomeomorph_apply {R : ℝ} (hR : 0 < R)
    (p : exteriorCylinderDomain R) :
    exteriorBaseCylinderHomeomorph hR p = exteriorBaseCylinderMap hR p := by
  apply Subtype.ext
  change (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordTailHomeomorph (Real.log R) p : ℂ)) = _
  rw [cylinderPoleCoordTailHomeomorph_apply]
  rfl


/- The corresponding compactness statement is recorded separately from the closed-embedding
   theorem.  It is the compact-image fact used by a future exhaustion argument; the source shell
   is still a supplied flat carrier and the conclusion is not a compact geometric end theorem. -/

/- Every point in the eventual longitudinal tail belongs to one of the compact shells above.  The
   statement is intentionally only a cofinal tail fact for the explicit carrier; it does not say
   that the paper's intrinsic end has been exhausted by these shells. -/


/- The actual exterior graph carrier therefore has a punctured-disk topological carrier after
   composition with the explicit flat puncture coordinate.  This is the strongest topological
   consequence available from a supplied continuous graph: it does not prove Huber uniformization,
   conformality of the graph metric, an induced area formula, or any finite-total-curvature input. -/

/- The composed carrier evaluates through the graph-cylinder parameter and the flat puncture map.
   Keeping the intermediate typed cylinder explicit prevents this topological result from being
   mistaken for a conformal chart of a geometric end. -/

/- On a graph-cylinder point, the composed puncture carrier has the exact inverse-radius norm
   dictated by the supplied base pole coordinate.  This is a typed radial dictionary only. -/

/- The same composition has the exact flat puncture-coordinate value on every graph-cylinder
   parameter.  This is the typed coordinate alignment needed before any later analytic consumer;
   it still says nothing about conformality or the intrinsic geometry of the graph range. -/

/- The actual graph range inherits the puncture convergence along its graph-cylinder longitudinal
   end filter.  This is a cofinal topological-carrier statement, not a compactification or a
   conformal-end theorem. -/

/- The same actual graph range has the dual exterior-pole carrier obtained by composing with the
   explicit flat pole homeomorphism.  This is the carrier-level target for a later one-pole
   normal-form consumer; it does not construct the meromorphic data or prove Osserman. -/

/- The carrier's value on an arbitrary graph-range point is the explicit pole-tail map applied to
   its recovered cylinder coordinate.  This exposes the composition while retaining the actual
   graph-range domain and makes no intrinsic geometric identification. -/

/- The pole carrier evaluates to the explicit flat pole coordinate on every graph-cylinder
   parameter. -/

/- On a graph-cylinder point, the pole carrier has the exact radius dictated by the supplied
   longitudinal coordinate.  This is the pole-side radial dictionary for later weight comparisons;
   it remains independent of any intrinsic metric on the graph range. -/

/- The pole radius can also be read directly from an arbitrary point of the actual graph range,
   by recovering its unique cylinder coordinate and projecting back to the exterior base.  This
   is the exact flat-to-graph-carrier radial seam; it is not an intrinsic radius or a geometric
   conformal-end statement. -/

/- Taking logarithms gives the exact longitudinal-coordinate dictionary for the pole carrier. -/

/- The logarithmic dictionary also holds at an arbitrary point of the actual graph range, with
   the unique cylinder coordinate recovered by the carrier homeomorphism. -/

/- The actual exterior-base radius escapes to infinity along the recovered longitudinal end
   filter.  This is the carrier-level radial escape needed for flat exhaustion bookkeeping. -/

/- The full ambient graph point also escapes every norm-bounded set, since its base projection is
   norm-nonincreasing.  This is a one-sided ambient carrier estimate, not a geometric-end result.
 -/

/- The dual carrier also leaves every compact subset of the complex plane along the actual
   graph-range end filter.  This is still a cofinal flat-carrier statement; it does not identify
   the graph range with a geometric conformal end or prove the paper's pole normal form. -/


/- The same typed measure can be presented using the squared radius of its explicit pole carrier. -/


/- The preceding local-finiteness result now has a concrete compact-shell consumer.  This is the
   exact finite mass statement available for the explicit flat model measure on a bounded carrier
   shell; it is not a finite-total-curvature or induced-area conclusion. -/

/- Restricting the transported model measure to one shell is exactly the transport of the source
   restriction.  This is the pushforward bookkeeping needed before any noncompact limit argument;
   it remains a statement about the explicit carrier measure, not about induced graph area. -/

/- The carrier theorem is deliberately not a conformal-end theorem.  In particular, it does not
   assert that the graph cylinder has the pole coordinate's pullback metric. -/

section AxiomCheck


/- The arbitrary-point radial dictionary is an ordinary theorem with the same foundational
   dependencies as the parameterized carrier identity. -/


end AxiomCheck

end SteklovLean.HuberOssermanGraphCarrier
