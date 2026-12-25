module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.AnnulusGraphScaled
public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientMetric

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open MazetMendesParametrization (Ambient)
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem exterior_weight {X : Ambient} (hx : 1 ≤ ‖X‖) :
    |articleSectionTwoAuxiliaryAmbientOmega X| ≤ 1 := by
  rw [abs_of_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _),
    articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior hx,
    articleSectionTwoAuxiliaryOmegaProfile,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (Real.log_nonneg hx))

theorem physical_loss {X : Ambient} {L r H M a : ℝ} (hx : 1 ≤ ‖X‖) (hl : 0 < L)
    (hr : 0 < r)
    (hb : |H| ≤ 100*a^2*((L*M/r)^2+M*(L^2*M/r^2)+
      |a| *(L*M/r)^2*(L^2*M/r^2)/L)/L^3) :
    |articleSectionTwoAuxiliaryAmbientOmega X * r^2 * H| ≤
      100*a^2*(2*M^2/L+|a| *M^3/r^2) := by
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) (exterior_weight hx)) hb
    (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

variable {c t θ p q : ℝ} {f : ℝ → ℝ → ℝ}

def source (c : ℝ) (f : ℝ → ℝ → ℝ) (t θ p q a r : ℝ) :=
  articleSectionTwoAuxiliaryAmbientOmega (graph c (fun x y => a*f x y) t θ) *
    r^2 * trace c f t θ p q a

/-- At the base point physical unit vectors are the coordinate vectors
divided by λ. Second derivatives use the affine chart frozen there. -/
def jetBounds (c : ℝ) (f : ℝ → ℝ → ℝ) (t θ p q r M : ℝ) : Prop :=
  let L := annulusRadius c t
  |f t θ| ≤ M ∧ r*|p| ≤ L*M ∧ r*|q| ≤ L*M ∧
  r^2*‖deriv (deriv (fun x => graph c f x θ)) t - radial c t θ‖ ≤ L^2*M ∧
  r^2*‖deriv (deriv (graph c f t)) θ + radial c t θ‖ ≤ L^2*M ∧
  r^2*‖deriv (fun x => deriv (graph c f x) θ) t -
    deriv (fun x => annulusAngleVector c x θ) t‖ ≤ L^2*M

theorem physical_source (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun u => f u θ) p t) (hq : HasDerivAt (f t) q θ)
    (ht : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (fun u => f u θ) x)
    (ha : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ (f t) x)
    (haθ : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ (f x) θ)
    (hm : DifferentiableAt ℝ (fun x => deriv (f x) θ) t)
    (htt : DifferentiableAt ℝ (deriv (fun u => f u θ)) t)
    (haa : DifferentiableAt ℝ (deriv (f t)) θ)
    (hj : deriv (deriv (fun u => f u θ)) t + deriv (deriv (f t)) θ +
      2 * f t θ * (Real.cosh t)⁻¹ ^ 2 = 0)
    {r M a : ℝ} (hr : 0 < r) (hrL : r ≤ annulusRadius c t)
    (hx : 1 ≤ ‖graph c (fun x y => a*f x y) t θ‖)
    (hb : jetBounds c f t θ p q r M) (hs : |a| *M ≤ annulusRadius c t / 2) :
    |source c f t θ p q a r| ≤
      100*a^2*(2*M^2/annulusRadius c t+|a| *M^3/r^2) := by
  have hl := annulusRadius_pos hc hc1 t
  obtain ⟨hf,hp',hq',hu,hv,hz⟩ := hb
  have hm' := (abs_nonneg _).trans hf
  have hk : annulusRadius c t * |curvature c t| ≤ 1 := by
    have h := neckScale_pos hc hc1
    rw [curvature,abs_of_pos (by positivity : 0 < neckScale c / annulusRadius c t ^ 2)]
    field_simp
    exact le_mul_of_one_le_right h.le (Real.one_le_cosh _)
  apply physical_loss hx hl hr
  apply separated_trace hc hc1 hp hq ht ha haθ hm htt haa hj hf _ _ _ _ _ _ _ hs
  · rw [le_div_iff₀ hr,mul_comm M]
    gcongr
  · rw [abs_mul,mul_left_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans hf
  · rw [le_div_iff₀ hr,mul_comm]; exact hp'
  · rw [le_div_iff₀ hr,mul_comm]; exact hq'
  · rw [le_div_iff₀ (by positivity : 0 < r^2),mul_comm]; exact hu
  · rw [le_div_iff₀ (by positivity : 0 < r^2),mul_comm]; exact hv
  · rw [le_div_iff₀ (by positivity : 0 < r^2),mul_comm]; exact hz

theorem outer_loss {H L r M a : ℝ} (hl : 1/2 ≤ L) (hm : 0 ≤ M)
    (hr : 0 < r) (ha : |a| ≤ r^2)
    (hb : |H| ≤ 100*a^2*(2*M^2/L+|a| *M^3/r^2)) :
    |H| ≤ 100*a^2*(4*M^2+M^3) := by
  refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · rw [div_le_iff₀ (by linarith : 0 < L)]
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg M)]
  · rw [div_le_iff₀ (by positivity : 0 < r^2),mul_comm (M^3)]
    gcongr


