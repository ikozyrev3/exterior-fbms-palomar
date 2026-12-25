module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.ClosedJets

@[expose] public section

/-! **`C^{1,α}` functions up to the end points.** A function with a `C^{1,α}` bound on an open interval, `α > 0`, extends to the closed interval with the same bound. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Steklov.Realization.Analytic.Jets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem HB.exists_limit {s : Set ℝ} {α B p : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (h : HB s (hd α) B f) (hp : p ∈ _root_.closure s) : ∃ l, Tendsto f (𝓝[s] p) (𝓝 l) := by
  have nb : (𝓝[s] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨nb.map f, fun ε hε => ?_⟩)
  have t : Tendsto (fun r : ℝ => |B| * (2 * r) ^ α) (𝓝 0) (𝓝 0) := by
    have c : Continuous fun r : ℝ => |B| * (2 * r) ^ α := continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => .inr hα.le)
    simpa [Real.zero_rpow hα.ne'] using c.tendsto 0
  obtain ⟨r, r1, r0⟩ := ((t.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have r0 : 0 < r := r0
  refine ⟨f '' (s ∩ ball p r), image_mem_map (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p r0))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Real.dist_eq]
  refine ((h.incr x hx.1 y hy.1).trans ?_).trans_lt r1
  have d : dist x y ≤ 2 * r := (dist_triangle_right x y p).trans (by linarith [mem_ball.mp hx.2, mem_ball.mp hy.2])
  exact mul_le_mul (le_abs_self B) (Real.rpow_le_rpow dist_nonneg d hα.le) (Real.rpow_nonneg dist_nonneg _) (abs_nonneg _)

theorem HB.exists_extension {a b α B : ℝ} {f : ℝ → ℝ} (hab : a < b) (hα : 0 < α) (h : HB (Ioo a b) (hd α) B f) :
    ∃ F : ℝ → ℝ, Continuous F ∧ HB (Icc a b) (hd α) B F ∧ EqOn f F (Ioo a b) := by
  have cl := closure_Ioo hab.ne
  have co : ContinuousOn f (Ioo a b) := fun x hx => by
    obtain ⟨l, hl⟩ := h.exists_limit hα (subset_closure hx)
    have e : l = f x := by
      have := hl.mono_left (pure_le_nhdsWithin hx)
      exact (tendsto_nhds_unique this (tendsto_pure_nhds f x))
    rw [e] at hl
    exact hl
  obtain ⟨la, ha⟩ := h.exists_limit hα (cl ▸ left_mem_Icc.mpr hab.le)
  obtain ⟨lb, hb⟩ := h.exists_limit hα (cl ▸ right_mem_Icc.mpr hab.le)
  rw [nhdsWithin_Ioo_eq_nhdsGT hab] at ha
  rw [nhdsWithin_Ioo_eq_nhdsLT hab] at hb
  have c := (continuousOn_Icc_extendFrom_Ioo co ha hb).domRestrict.Icc_extend' (h := hab.le)
  have e : EqOn f (IccExtend hab.le ((Icc a b).domRestrict (extendFrom (Ioo a b) f))) (Ioo a b) := fun x hx => by
    rw [IccExtend_of_mem hab.le _ (Ioo_subset_Icc_self hx)]
    exact (extendFrom_extends co x hx).symm
  have cb := HB.closure hα.le c (h.congr fun x hx => (e hx).symm)
  rw [cl] at cb
  exact ⟨_, c, cb, e⟩

/-- **The closed interval.** -/
theorem HB1.exists_closed {a b α B : ℝ} {f : ℝ → ℝ} (hab : a < b) (hα : 0 < α) (h : HB1 (Ioo a b) α B f) :
    ∃ F F' : ℝ → ℝ, Continuous F ∧ Continuous F' ∧ (∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t) ∧ HB (Icc a b) (hd α) B F ∧ HB (Icc a b) (hd α) B F' ∧
      EqOn f F (Ioo a b) ∧ EqOn (deriv f) F' (Ioo a b) := by
  obtain ⟨h1, f', h2, h3⟩ := h
  obtain ⟨F, c, b1, e⟩ := h1.exists_extension hab hα
  obtain ⟨F', c', b2, e'⟩ := h3.exists_extension hab hα
  have d (t) (ht : t ∈ Ioo a b) : HasDerivAt f (F' t) t := e' ht ▸ (h2 t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have dF (t) (ht : t ∈ Ioo a b) : HasDerivAt F (F' t) t := (d t ht).congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (e hs).symm)
  have dd : DifferentiableOn ℝ F (Ioo a b) := fun t ht => (dF t ht).differentiableAt.differentiableWithinAt
  refine ⟨F, F', c, c', fun t ht => ?_, b1, b2, e, fun t ht => (d t ht).deriv⟩
  rcases ht.1.eq_or_lt with rfl | h1
  · refine (hasDerivWithinAt_Ici_of_tendsto_deriv dd c.continuousWithinAt (Ioo_mem_nhdsGT hab) ?_).mono Icc_subset_Ici_self
    refine ((c'.tendsto a).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs using (dF s hs).deriv.symm
  · rcases ht.2.eq_or_lt with rfl | h2
    · refine (hasDerivWithinAt_Iic_of_tendsto_deriv dd c.continuousWithinAt (Ioo_mem_nhdsLT hab) ?_).mono Icc_subset_Iic_self
      refine ((c'.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with s hs using (dF s hs).deriv.symm
    · exact (dF t ⟨h1, h2⟩).hasDerivWithinAt


end Steklov.Realization.Analytic.Jets
