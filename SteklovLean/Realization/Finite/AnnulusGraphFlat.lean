module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientGeodesicFlow

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.RegularField
end SteklovLean.Realization.Finite.RegularField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "spray" => articleSectionTwoAuxiliaryAmbientGeodesicSpray

def phase (p v : E) (s : ℝ) := (p + s • v,v)

theorem flat_segment {p v : E} (hp : 4 ≤ ‖p‖) (hv : ‖v‖ ≤ 1/2)
    {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 2) :
    3 < ‖(phase p v s).1‖ ∧ HasDerivAt (phase p v) (spray (phase p v s)) s := by
  have h : 3 < ‖p+s • v‖ := by
    have hl := norm_sub_le (p+s • v) (s • v)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hl
    have ha := mul_le_mul_of_nonneg_left hv (abs_nonneg s)
    linarith [abs_lt.mpr hs]
  refine ⟨h,?_⟩
  rw [show phase p v s = (p+s • v,v) from rfl,
    articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_flat_of_three_lt _ _ h]
  have hd : HasDerivAt (fun r : ℝ => p+r • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  exact hd.prodMk (hasDerivAt_const s v)

theorem flat_unique {p v : E} (hp : 4 ≤ ‖p‖) (hv : ‖v‖ ≤ 1/2)
    {g : ℝ → E × E} (hg : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt g (spray (g t)) t)
    (h0 : g 0 = (p,v)) : EqOn g (phase p v) (Ioo (-2 : ℝ) 2) := by
  have hb (t : ℝ) : t ∈ Metric.ball (0 : ℝ) 2 ↔ t ∈ Ioo (-2 : ℝ) 2 := by
    simp [Metric.mem_ball,dist_zero_right,abs_lt]
  have he := articleSectionTwoAuxiliaryAmbientGeodesicSpray_solution_eq_on_interval
    2 (by norm_num) (p,v) (f := phase p v) (g := g)
    (fun t ht => norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3).trans
      (flat_segment hp hv ((hb t).mp ht)).1))
    (fun t ht => (flat_segment hp hv ((hb t).mp ht)).2)
    (fun t ht => hg t ((hb t).mp ht)) (by simp [phase]) h0
  exact fun t ht => (he t ((hb t).mpr ht)).symm

/-- The initial velocity for auxiliary height Ω h and auxiliary unit
normal Ω⁻¹ N. -/
def velocity (p N : E) (h : ℝ) :=
  (articleSectionTwoAuxiliaryAmbientOmega p * h) •
    ((articleSectionTwoAuxiliaryAmbientOmega p)⁻¹ • N)

theorem velocity_eq (p N : E) (h : ℝ) : velocity p N h = h • N := by
  unfold velocity
  rw [smul_smul,mul_comm _ h,mul_assoc,mul_inv_cancel₀
    (articleSectionTwoAuxiliaryAmbientOmega_pos p).ne',mul_one]

def ExpEndpoint (p N : E) (h : ℝ) (q : E) : Prop :=
  let v := velocity p N h
  ∃ g : ℝ → E × E, g 0 = (p,v) ∧
    (∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt g (spray (g t)) t) ∧ (g 1).1 = q

theorem flat_exp {p N q : E} {h : ℝ} (hp : 4 ≤ ‖p‖) (hn : ‖N‖ = 1) (hh : |h| ≤ 1/2) :
    ExpEndpoint p N h q ↔ p+h • N = q := by
  have hv : ‖velocity p N h‖ ≤ 1/2 := by simpa [velocity_eq,norm_smul,hn] using hh
  constructor
  · rintro ⟨g,hg,hd,rfl⟩
    rw [flat_unique hp hv hd hg (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by constructor <;> norm_num)]
    simp [phase,velocity_eq]
  · rintro rfl
    exact ⟨phase p (velocity p N h),by simp [phase],
      fun _ hs => (flat_segment hp hv hs).2,by simp [phase,velocity_eq]⟩


open ForceBallField RegularField


