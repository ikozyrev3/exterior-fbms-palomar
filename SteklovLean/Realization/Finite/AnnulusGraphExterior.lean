module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.AnnulusGraphMetric
public import SteklovLean.Realization.Finite.AnnulusPhysicalGraph
public import SteklovLean.Realization.Finite.ArticleAuxiliaryOmegaAngularDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.AnnulusGraph
open Set
set_option backward.isDefEq.respectTransparency false
variable {c t v : ℝ}

theorem outward (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c ≤ t) (θ : ℝ) :
    0 ≤ inner ℝ (annulusPosition c t θ) (annulusTimeVector c t θ) := by
  have h := annulus_time_derivative c t θ
  have h1 := (h.inner ℝ h).deriv
  have h2 := (((annulusRadius_derivative c t).pow 2).add
    ((annulusHeight_derivative c t).pow 2)).deriv
  have he : (fun x => inner ℝ (annulusPosition c x θ) (annulusPosition c x θ)) =
      fun x => annulusRadius c x ^ 2 + annulusHeight c x ^ 2 := by
    funext x
    rw [real_inner_self_eq_norm_sq,annulusPosition_norm_sq c hc hc1]
  rw [he,show (fun x => annulusRadius c x ^ 2 + annulusHeight c x ^ 2) = annulusRadius c ^ 2 + annulusHeight c ^ 2 from rfl,h2,real_inner_comm (annulusPosition c t θ)] at h1
  have hn := neckScale_pos hc hc1
  have hr := annulusRadius_pos hc hc1 t
  have hs := Real.sinh_nonneg_iff.mpr ((Real.artanh_nonneg hc.le).trans ht)
  have hh : 0 ≤ annulusHeight c t :=
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hn.le (sub_nonneg.mpr ht))
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at h1
  have hpos : 0 ≤ 2 * annulusRadius c t * (neckScale c * Real.sinh t) +
      2 * annulusHeight c t * neckScale c := by positivity
  linarith

theorem offset_exterior (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c ≤ t)
    (hv : |v| ≤ c) (θ : ℝ) :
    1 + v^2 ≤ ‖annulusPosition c t θ + v • annulusNormal t θ‖^2 := by
  let Y := fun x => annulusPosition c x θ + v • annulusNormal x θ
  let g := fun x => inner ℝ (Y x) (Y x)
  have hy (x : ℝ) : HasDerivAt Y ((1+v*curvature c x) • annulusTimeVector c x θ) x := by
    convert (annulus_time_derivative c x θ).add ((normal_time hc hc1 x θ).const_smul v) using 1
    · module
  have hg (x : ℝ) := (hy x).inner ℝ (hy x)
  have hm : MonotoneOn g (Ici (Real.artanh c)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : Real.artanh c ≤ x := interior_subset hx
    have hr := annulusRadius_ge_boundary_radius hc hc1 hx'
    have hn := neckScale_pos hc hc1
    have hl := annulusRadius_pos hc hc1 x
    have hnL : neckScale c ≤ annulusRadius c x :=
      le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
    have hk : 0 ≤ 1+v*curvature c x := by
      unfold curvature
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp hv).1 hn.le,
        mul_le_mul hr hnL hn.le hl.le]
    rw [(hg x).deriv,real_inner_comm (Y x),real_inner_smul_right]
    simp only [Y,inner_add_left,real_inner_smul_left,annulusNormal_inner_time hc hc1,
      mul_zero,add_zero]
    exact add_nonneg (mul_nonneg hk (outward hc hc1 hx' θ)) (mul_nonneg hk (outward hc hc1 hx' θ))
  have hb : inner ℝ (annulusNormal (Real.artanh c) θ) (annulusPosition c (Real.artanh c) θ) = 0 := by
    have he := annulus_boundary_conormal hc hc1 θ
    rw [neg_smul,neg_inj] at he
    rw [← he,real_inner_smul_right,annulusNormal_inner_time hc hc1,mul_zero]
  have h0 : g (Real.artanh c) = 1+v^2 := by
    simp only [g,Y,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      annulus_boundary_norm_sq hc hc1,hb,(real_inner_comm _ _).trans hb,annulusNormal_unit]
    ring
  rw [← h0,← real_inner_self_eq_norm_sq]
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht


