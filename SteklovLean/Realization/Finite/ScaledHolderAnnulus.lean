module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.ScaledHolderConvex

@[expose] public section

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal closed chart annulus, with BOTH circular boundaries. -/
def closedAnnulus (ρ R : ℝ) : Set E := {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ R}

/-- Every annulus point belongs to a positive-radius ball contained in the
ACTUAL annulus. The ball is tangent to its two radial boundaries. -/
theorem closedAnnulus_radial_ball {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {x : E} (hx : x ∈ closedAnnulus ρ R) :
    x ∈ Metric.closedBall (((R+ρ)/2/‖x‖) • x) ((R-ρ)/2) ∧
      Metric.closedBall (((R+ρ)/2/‖x‖) • x) ((R-ρ)/2) ⊆ closedAnnulus ρ R := by
  let m := (R+ρ)/2
  let δ := (R-ρ)/2
  let c := (m/‖x‖) • x
  have hn : 0 < ‖x‖ := hρ.trans_le hx.1
  have hm : 0 < m := by dsimp [m]; linarith
  have hc : ‖c‖ = m := by
    dsimp [c]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hm hn),div_mul_cancel₀ _ hn.ne']
  have hxc : dist x c = |‖x‖-m| := by
    rw [dist_eq_norm]
    have he : x-c = ((‖x‖-m)/‖x‖) • x := by
      dsimp [c]
      rw [sub_div,div_self hn.ne',sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hn,div_mul_cancel₀ _ hn.ne']
  constructor
  · rw [Metric.mem_closedBall,hxc,abs_le]
    change ρ ≤ ‖x‖ ∧ ‖x‖ ≤ R at hx
    dsimp [m,δ]
    constructor <;> linarith [hx.1,hx.2]
  · intro y hy
    have hd : ‖y-c‖ ≤ δ := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    have hlow := norm_sub_norm_le c y
    rw [norm_sub_rev,hc] at hlow
    have hhigh := norm_add_le (y-c) c
    rw [sub_add_cancel,hc] at hhigh
    change ρ ≤ ‖y‖ ∧ ‖y‖ ≤ R
    dsimp [δ,m] at *
    constructor <;> linarith

/-- A positive-radius genuine ball witnesses the annulus geometry at every point. -/
theorem closedAnnulus_inscribed_ball {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {x : E} (hx : x ∈ closedAnnulus ρ R) :
    ∃ c : E, ∃ δ : ℝ, 0 < δ ∧ x ∈ Metric.closedBall c δ ∧
      Metric.closedBall c δ ⊆ closedAnnulus ρ R := by
  exact ⟨((R+ρ)/2/‖x‖) • x,(R-ρ)/2,by linarith,
    closedAnnulus_radial_ball hρ hR hx⟩

/-- Unique within-domain derivatives at BOTH circular boundaries are
proved using actual inscribed balls; no ambient extension is assumed. -/
theorem closedAnnulus_uniqueDiffOn {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) :
    UniqueDiffOn ℝ (closedAnnulus (E := E) ρ R) := by
  intro x hx
  obtain ⟨c,δ,hδ,hxδ,hsub⟩ := closedAnnulus_inscribed_ball hρ hR hx
  exact (closedBall_uniqueDiffOn c hδ x hxδ).mono hsub

theorem closedAnnulus_dist_le {ρ R : ℝ} {x y : E}
    (hx : x ∈ closedAnnulus ρ R) (hy : y ∈ closedAnnulus ρ R) : dist x y ≤ 2*R := by
  apply closedBall_dist_le_twice_radius (0 : E)
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hy.2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Literal half-annulus, including the two straight radial edges. -/
def closedHalfAnnulus (ρ R : ℝ) : Set Plane := closedAnnulus ρ R ∩ {x | 0 ≤ x 0}

/-- Shifted half-balls have nonempty interior even when their centre lies
on the straight edge. This is actual Euclidean geometry. -/
theorem shiftedHalfBall_uniqueDiffOn (c : Plane) {δ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c 0) :
    UniqueDiffOn ℝ (Metric.closedBall c δ ∩ {x : Plane | 0 ≤ x 0}) := by
  apply uniqueDiffOn_convex ((convex_closedBall c δ).inter
    ((convex_Ici (0 : ℝ)).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).toLinearMap))
  let q : Plane := c + (δ/2) • EuclideanSpace.single 0 1
  have hdist : dist q c = δ/2 := by
    simp [q,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hcoord : q 0 = c 0 + δ/2 := by simp [q]
  have hopen : IsOpen {x : Plane | 0 < x 0} :=
    isOpen_lt continuous_const (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).continuous
  have hsub : Metric.ball c δ ∩ {x : Plane | 0 < x 0} ⊆
      Metric.closedBall c δ ∩ {x : Plane | 0 ≤ x 0} := by
    intro x hx
    exact ⟨Metric.ball_subset_closedBall hx.1,(show 0 < x 0 from hx.2).le⟩
  refine ⟨q,interior_maximal hsub (Metric.isOpen_ball.inter hopen) ?_⟩
  constructor
  · rw [Metric.mem_ball,hdist]; linarith
  · change 0 < q 0
    rw [hcoord]; linarith

/-- Half-annulus within-domain uniqueness includes all four corners,
both circular edges and BOTH straight edges, with no prescribed jets. -/
theorem closedHalfAnnulus_uniqueDiffOn {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) :
    UniqueDiffOn ℝ (closedHalfAnnulus ρ R) := by
  intro x hx
  let m := (R+ρ)/2
  let δ := (R-ρ)/2
  let c := (m/‖x‖) • x
  have hn : 0 < ‖x‖ := hρ.trans_le hx.1.1
  have hm : 0 < m := by dsimp [m]; linarith
  have hc : 0 ≤ c 0 := by
    change 0 ≤ (m/‖x‖)*x 0
    exact mul_nonneg (div_pos hm hn).le hx.2
  have hrad : x ∈ Metric.closedBall c δ ∧ Metric.closedBall c δ ⊆ closedAnnulus ρ R :=
    closedAnnulus_radial_ball hρ hR hx.1
  apply (shiftedHalfBall_uniqueDiffOn c (by dsimp [δ]; linarith) hc x ⟨hrad.1,hx.2⟩).mono
  intro y hy
  exact ⟨hrad.2 hy.1,hy.2⟩

theorem closedHalfAnnulus_dist_le {ρ R : ℝ} {x y : Plane}
    (hx : x ∈ closedHalfAnnulus ρ R) (hy : y ∈ closedHalfAnnulus ρ R) :
    dist x y ≤ 2*R := closedAnnulus_dist_le hx.1 hy.1

/-- Positive physical dilation gives exactly the same original annulus,
with both radii scaled; no boundary points are lost. -/
theorem closedAnnulus_dilation_preimage (ρ R : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun x : E => r • x) ⁻¹' closedAnnulus (r*ρ) (r*R) = closedAnnulus ρ R := by
  ext x
  simp only [mem_preimage,closedAnnulus,mem_ofPred_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact and_congr (mul_le_mul_iff_right₀ hr) (mul_le_mul_iff_right₀ hr)


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]


end SteklovLean.Realization.Finite.ScaledHolder


