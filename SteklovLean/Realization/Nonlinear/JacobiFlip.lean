module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Nonlinear.PatchCurvature

@[expose] public section

/-! **The conjugated Jacobi operator does not depend on the orientation of the chart.** `conjJacobi_comp` treats changes of coordinates with positive determinant. The reflection of the first coordinate changes the sign of the unit normal, hence of
the second fundamental form, which enters by `|A|²` only. Together they give the invariance for all changes of coordinates; it is used at the end `σ = -S` of a neck. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ

/-- The signs of the derivatives under `(σ, φ) ↦ (-σ, φ)`. -/
def flipSign : Fin 6 → ℝ := ![1, -1, 1, 1, -1, 1]


/-- The reflection of the first coordinate. -/
def flip : Pl →L[ℝ] Pl := (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem flip_apply (p : Pl) : flip p = (-p.1, p.2) := rfl
theorem flip_flip (p : Pl) : flip (flip p) = p := by simp [flip_apply]

theorem vjet_flip {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] {f : Pl → C} {p : Pl} (hf : ContDiffAt ℝ 2 f (flip p)) (m : Fin 6) : vjet (fun q => f (flip q)) p m = flipSign m • vjet f (flip p) m := by
  have c : ContinuousAt (fun q => flip q) p := flip.continuous.continuousAt
  have e1 : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun q => f (flip q)) q = (fderiv ℝ f (flip q)).comp flip := by
    filter_upwards [c.eventually (eventually_hasFDerivAt hf)] with q hq using (hq.comp q flip.hasFDerivAt).fderiv
  have e2 : fderiv ℝ (fderiv ℝ fun q => f (flip q)) p = ((ContinuousLinearMap.compL ℝ Pl Pl C).flip flip).comp ((fderiv ℝ (fderiv ℝ f) (flip p)).comp flip) := by
    rw [Filter.EventuallyEq.fderiv_eq e1]
    exact (((ContinuousLinearMap.compL ℝ Pl Pl C).flip flip).hasFDerivAt.comp p ((second_hasFDerivAt hf).comp p flip.hasFDerivAt)).fderiv
  have f1 : flip (1, 0) = -((1 : ℝ), (0 : ℝ)) := by simp [flip_apply]
  have f2 : flip (0, 1) = ((0 : ℝ), (1 : ℝ)) := by simp [flip_apply]
  have k (v w : Pl) : fderiv ℝ (fderiv ℝ fun q => f (flip q)) p v w = fderiv ℝ (fderiv ℝ f) (flip p) (flip v) (flip w) := by rw [e2]; rfl
  have k1 (v : Pl) : fderiv ℝ (fun q => f (flip q)) p v = fderiv ℝ f (flip p) (flip v) := by rw [e1.self_of_nhds]; rfl
  fin_cases m
  · simp [vjet, flipSign]
  · change fderiv ℝ (fun q => f (flip q)) p (1, 0) = (-1 : ℝ) • fderiv ℝ f (flip p) (1, 0)
    rw [k1, f1, map_neg, neg_one_smul]
  · change fderiv ℝ (fun q => f (flip q)) p (0, 1) = (1 : ℝ) • fderiv ℝ f (flip p) (0, 1)
    rw [k1, f2, one_smul]
  · change fderiv ℝ (fderiv ℝ fun q => f (flip q)) p (1, 0) (1, 0) = (1 : ℝ) • fderiv ℝ (fderiv ℝ f) (flip p) (1, 0) (1, 0)
    rw [k, f1, map_neg, map_neg, neg_apply, neg_neg, one_smul]
  · change fderiv ℝ (fderiv ℝ fun q => f (flip q)) p (0, 1) (1, 0) = (-1 : ℝ) • fderiv ℝ (fderiv ℝ f) (flip p) (0, 1) (1, 0)
    rw [k, f1, f2, map_neg, neg_one_smul]
  · change fderiv ℝ (fderiv ℝ fun q => f (flip q)) p (0, 1) (0, 1) = (1 : ℝ) • fderiv ℝ (fderiv ℝ f) (flip p) (0, 1) (0, 1)
    rw [k, f2, one_smul]


end Steklov.Realization.Nonlinear
