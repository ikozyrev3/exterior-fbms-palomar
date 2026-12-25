module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-! Closed rims with separated windows, for any number of stacked sheets.

`a i j` are the attaching angles at interface `i`. On the lower sheet `i`
(flag `false`) and the upper sheet `i+1` (flag `true`) an open angular window
around `a i j` is removed. This file has the angular bookkeeping and the
position of a hole in a closed arc. -/
noncomputable section
open Set Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

/-- Windows with offsets at most `η` around `d`-separated attaching angles, and
the sets `R k` of retained angles of the sheets `1,…,ell`. -/
structure stackRimWindows (ell : ℕ) (n : ℕ → ℕ) (a : (i : ℕ) → Fin (n i) → Real.Angle)
    (R : ℕ → Set Real.Angle) (σ δ : Bool → (i : ℕ) → Fin (n i) → ℝ) (η d : ℝ) : Prop where
  small : 4*η < d ∧ d ≤ 1
  window : ∀ c i, 0 < i → i < ell → ∀ j, σ c i j ∈ Ico (-η) 0 ∧ δ c i j ∈ Ioc 0 η
  ret : ∀ k ∈ Finset.Icc 1 ell, ∀ φ, φ ∈ R k ↔ ∀ i, 0 < i → i < ell → ∀ j,
    (i = k → (φ - a i j).toReal ∉ Ioo (σ false i j) (δ false i j)) ∧
    (i+1 = k → (φ - a i j).toReal ∉ Ioo (σ true i j) (δ true i j))
  same : ∀ i, 0 < i → i < ell → ∀ j j', j ≠ j' → d < dist (a i j) (a i j')
  next : ∀ i, 0 < i → i+1 < ell → ∀ j j', d < dist (a (i+1) j) (a i j')

/-- A point close to one angle is off the windows of a distant angle. -/
theorem angle_off_window {θ θ' : Real.Angle} {η d x s t : ℝ} (hd : d < dist θ θ')
    (h : 2*η ≤ d) (hx : |x| ≤ η) (hs : -η ≤ s) (ht : t ≤ η) :
    (θ + (x : Real.Angle) - θ').toReal ∉ Ioo s t := by
  rintro ⟨h1,h2⟩
  let y := (θ + (x : Real.Angle) - θ').toReal
  have e : θ - θ' = ((y - x : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal]
    abel
  have b : ‖((y - x : ℝ) : Real.Angle)‖ ≤ |y - x| := QuotientAddGroup.norm_mk_le_norm
  rw [← e,← dist_eq_norm] at b
  have h3 : |y| ≤ η := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [abs_sub y x]

theorem angle_small_toReal {x : ℝ} (h : |x| ≤ 1) : (x : Real.Angle).toReal = x := by
  have := abs_le.mp h
  exact Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [Real.pi_gt_three])

/-- An endpoint of a window of `θ` is off that window. -/
theorem angle_window_end {θ : Real.Angle} {s t x : ℝ} (hx : |x| ≤ 1) (h : x ≤ s ∨ t ≤ x) :
    (θ + (x : Real.Angle) - θ).toReal ∉ Ioo s t := by
  rw [add_sub_cancel_left,angle_small_toReal hx]
  rintro ⟨h1,h2⟩
  rcases h with h|h <;> linarith

namespace stackRimWindows
variable {ell : ℕ} {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
  {R : ℕ → Set Real.Angle} {σ δ : Bool → (i : ℕ) → Fin (n i) → ℝ} {η d : ℝ}
  (h : stackRimWindows ell n a R σ δ η d)
include h

theorem pos {i : ℕ} (hi : 0 < i) (hi' : i < ell) (j : Fin (n i)) : 0 < η :=
  lt_of_lt_of_le (h.window false i hi hi' j).2.1 (h.window false i hi hi' j).2.2

theorem abs_offset (c side : Bool) {i : ℕ} (hi : 0 < i) (hi' : i < ell) (j : Fin (n i)) :
    |if side then δ c i j else σ c i j| ≤ η := by
  have hη := h.pos hi hi' j
  obtain ⟨h1,h2⟩ := h.window c i hi hi' j
  cases side
  · change |σ c i j| ≤ η
    exact abs_le.mpr ⟨h1.1,by linarith [h1.2]⟩
  · change |δ c i j| ≤ η
    exact abs_le.mpr ⟨by linarith [h2.1],h2.2⟩

/-- The window exits are retained. -/
theorem exit_mem (side : Bool) {i : ℕ} (hi : 0 < i) (hi' : i < ell) (j : Fin (n i)) :
    a i j + ((if side then δ false i j else σ false i j : ℝ) : Real.Angle) ∈ R i ∧
      a i j + ((if side then δ true i j else σ true i j : ℝ) : Real.Angle) ∈ R (i+1) := by
  have hη := h.pos hi hi' j
  obtain ⟨hs1,hs2⟩ := h.small
  have own (c : Bool) (j') : (a i j + ((if side then δ c i j else σ c i j : ℝ) : Real.Angle) -
      a i j').toReal ∉ Ioo (σ c i j') (δ c i j') := by
    have hw := h.window c i hi hi' j'
    by_cases e : j = j'
    · subst e
      apply angle_window_end ((h.abs_offset c side hi hi' j).trans (by linarith))
      cases side
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
    · exact angle_off_window (h.same i hi hi' j j' e) (by linarith)
        (h.abs_offset c side hi hi' j) hw.1.1 hw.2.2
  constructor
  · apply (h.ret i (Finset.mem_Icc.mpr ⟨hi,hi'.le⟩) _).mpr
    intro i' p p' j'
    refine ⟨?_,?_⟩
    · rintro rfl
      exact own false j'
    · rintro rfl
      have hw := h.window true i' p p' j'
      exact angle_off_window (h.next i' p hi' j j') (by linarith)
        (h.abs_offset false side hi hi' j) hw.1.1 hw.2.2
  · apply (h.ret (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) _).mpr
    intro i' p p' j'
    refine ⟨?_,?_⟩
    · rintro rfl
      have hw := h.window false (i+1) p p' j'
      exact angle_off_window (by rw [dist_comm]; exact h.next i hi p' j' j) (by linarith)
        (h.abs_offset true side hi hi' j) hw.1.1 hw.2.2
    · intro e
      obtain rfl : i' = i := by omega
      exact own true j'

end stackRimWindows

/-- A turn of an interior point of an interval of length at most `2π` back into
the interval is trivial. -/
theorem no_turn {lo hi x y : ℝ} (hper : hi - lo ≤ 2*Real.pi) (hx : x ∈ Ioo lo hi)
    (hy : y ∈ Icc lo hi) (e : (x : Real.Angle) = (y : Real.Angle)) : x = y := by
  obtain ⟨m,hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp e
  have hp := Real.pi_pos
  have h1 : (m : ℝ) < 1 := by
    by_contra! h
    nlinarith [hx.2,hy.1,mul_le_mul_of_nonneg_left h hp.le]
  have h2 : (-1 : ℝ) < m := by
    by_contra! h
    nlinarith [hx.1,hy.2,mul_le_mul_of_nonneg_left h hp.le]
  have : m = 0 := by
    have a1 : m < 1 := by exact_mod_cast h1
    have a2 : -1 < m := by exact_mod_cast h2
    omega
  rw [this] at hm
  simp only [Int.cast_zero,mul_zero] at hm
  linarith

section Hole
variable {θ : Real.Angle} {lo hi s t η : ℝ}
  (hper : hi - lo ≤ 2*Real.pi) (hs : s ∈ Ico (-η) 0) (ht : t ∈ Ioc 0 η)
  (hlo : ∀ x : ℝ, (x : Real.Angle) = θ → η < |x - lo|)
  (hhi : ∀ x : ℝ, (x : Real.Angle) = θ → η < |x - hi|)

/-- Angles of `[lo,hi]` off the window of `θ`. -/
def holedArc (θ : Real.Angle) (lo hi s t : ℝ) : Set Real.Angle :=
  {φ | φ ∈ (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi ∧ (φ - θ).toReal ∉ Ioo s t}

include hs ht hlo hhi in
theorem holedArc_away (hθ : θ ∉ (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi) :
    holedArc θ lo hi s t = (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi := by
  refine Subset.antisymm (fun φ h => h.1) ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨⟨y,hy,rfl⟩,fun hw => ?_⟩
  let r := ((y : Real.Angle) - θ).toReal
  have e : ((y - r : ℝ) : Real.Angle) = θ := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal]
    abel
  have h1 : s < r := hw.1
  have h2 : r < t := hw.2
  have n : y - r ∉ Icc lo hi := fun h => hθ ⟨_,h,e⟩
  have a1 := hlo _ e
  have a2 := hhi _ e
  by_cases h3 : lo ≤ y - r
  · have h4 : hi < y - r := lt_of_not_ge fun h => n ⟨h3,h⟩
    rw [abs_of_pos (by linarith)] at a2
    linarith [hy.2,hs.1]
  · rw [abs_of_neg (by linarith)] at a1
    linarith [hy.1,ht.2]

include hper hs ht hlo hhi

theorem hole_position (hθ : θ ∈ (fun x : ℝ => (x : Real.Angle)) '' Icc lo hi) :
    ∃ x : ℝ, (x : Real.Angle) = θ ∧ lo + η < x ∧ x + η < hi ∧
      holedArc θ lo hi s t = (fun x : ℝ => (x : Real.Angle)) '' (Icc lo (x+s) ∪ Icc (x+t) hi) := by
  obtain ⟨x,hx,ex⟩ := hθ
  have ex' : (x : Real.Angle) = θ := ex
  have a1 := hlo x ex'
  have a2 := hhi x ex'
  rw [abs_of_nonneg (by linarith [hx.1])] at a1
  rw [abs_of_nonpos (by linarith [hx.2])] at a2
  refine ⟨x,ex',by linarith,by linarith,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨y,hy,rfl⟩,hw⟩
    refine ⟨y,?_,rfl⟩
    by_contra hn
    simp only [mem_union,mem_Icc,not_or,not_and,not_le] at hn
    have h1 := hn.1 hy.1
    have h2 : y < x + t := lt_of_not_ge fun h => absurd hy.2 (not_le.mpr (hn.2 h))
    apply hw
    have e : ((y : Real.Angle) - θ) = ((y - x : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub,ex']
    by_cases hη : η ≤ 1
    · change ((y : Real.Angle) - θ).toReal ∈ _
      rw [e,angle_small_toReal (abs_le.mpr ⟨by linarith [hs.1],by linarith [ht.2]⟩)]
      exact ⟨by linarith,by linarith⟩
    · -- for large windows use that the interval has length at most `2π`
      have hp := Real.pi_pos
      have h3 : ((y - x : ℝ) : Real.Angle).toReal = y - x :=
        Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [hs.1,ht.2,hy.1,hy.2])
      change ((y : Real.Angle) - θ).toReal ∈ _
      rw [e,h3]
      exact ⟨by linarith,by linarith⟩
  · rintro _ ⟨y,hy,rfl⟩
    have hy' : y ∈ Icc lo hi := by
      rcases hy with hy|hy
      · exact ⟨hy.1,by linarith [hy.2,hs.2,hx.2]⟩
      · exact ⟨by linarith [hy.1,ht.1,hx.1],hy.2⟩
    refine ⟨⟨y,hy',rfl⟩,fun hw => ?_⟩
    let r := ((y : Real.Angle) - θ).toReal
    have h1 : s < r := hw.1
    have h2 : r < t := hw.2
    have e : ((x + r : ℝ) : Real.Angle) = (y : Real.Angle) := by
      rw [Real.Angle.coe_add,Real.Angle.coe_toReal,ex']
      abel
    have := no_turn hper ⟨by linarith [hs.1],by linarith [ht.2]⟩ hy' e
    rcases hy with hy|hy
    · linarith [hy.2]
    · linarith [hy.1]

end Hole

end SteklovLean.Realization.Finite
