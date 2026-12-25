module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.RegularPolygonDoublingData

@[expose] public section

/-! Consecutive sectors on the original circle, including the one-pole polygon. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {b : ℕ} [NeZero b]
abbrev polygonStep (b : ℕ) := 2 * Real.pi / (b : ℝ)

theorem polygonStep_pos (b : ℕ) [NeZero b] : 0 < polygonStep b := by
  unfold polygonStep
  exact div_pos Real.two_pi_pos (Nat.cast_pos.mpr (NeZero.pos b))

abbrev polygonRay (j : ZMod b) (x : ℝ) : Real.Angle :=
  regularPolygonCircleHom b j + (x : AddCircle (2*Real.pi))

theorem polygon_step_one (b : ℕ) [NeZero b] :
    regularPolygonCircleHom b 1 = (polygonStep b : AddCircle (2*Real.pi)) := by
  rw [← regularPolygonPhase_coe]
  by_cases h : b = 1
  · subst b
    simp [regularPolygonPhase,polygonStep, ZMod.val_one_eq_one_mod,AddCircle.coe_period]
  have hb := NeZero.pos b
  simp [regularPolygonPhase,polygonStep,ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by omega : 1 < b)]

theorem polygonRay_next (j : ZMod b) (x : ℝ) :
    polygonRay (j+1) x = polygonRay j (polygonStep b + x) := by
  unfold polygonRay
  rw [map_add,polygon_step_one,AddCircle.coe_add,add_assoc]

theorem polygonRay_cover (b : ℕ) [NeZero b] (θ : Real.Angle) :
    ∃ j : ZMod b, ∃ x ∈ Ico 0 (polygonStep b), polygonRay j x = θ := by
  let a := polygonStep b
  let n := ⌊θ.toReal / a⌋
  have ha := polygonStep_pos b
  have h₁ : (n : ℝ) * a ≤ θ.toReal := (le_div_iff₀ ha).mp (Int.floor_le _)
  have h₂ : θ.toReal < (n + 1 : ℝ) * a := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one _)
  refine ⟨n,θ.toReal - n*a,⟨sub_nonneg.mpr h₁,by change _ < a; linarith⟩,?_⟩
  have he : regularPolygonCircleHom b n = ((n*a : ℝ) : AddCircle (2*Real.pi)) := by
    rw [← zsmul_eq_mul,AddCircle.coe_zsmul,show (a : AddCircle (2*Real.pi)) =
      regularPolygonCircleHom b 1 from (polygon_step_one b).symm,← map_zsmul]
    simp
  unfold polygonRay
  rw [he,← AddCircle.coe_add,add_sub_cancel]
  exact Real.Angle.coe_toReal θ

theorem polygonRay_spacing {j k : ZMod b} {x y : ℝ} (h : polygonRay j x = polygonRay k y) :
    ∃ n : ℤ, x - y = n * polygonStep b := by
  have hz (i : ZMod b) : b • regularPolygonCircleHom b i = 0 := by
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  have e : (↑(b • (x-y)) : AddCircle (2*Real.pi)) = 0 := by
    unfold polygonRay at h
    have H := congrArg (fun z : AddCircle (2*Real.pi) => b • z) h
    simp only [smul_add,hz,zero_add] at H
    rw [AddCircle.coe_nsmul,AddCircle.coe_sub,smul_sub,H,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp e
  refine ⟨n,?_⟩
  rw [nsmul_eq_mul,zsmul_eq_mul] at hn
  unfold polygonStep
  rw [← mul_div_assoc,eq_div_iff (by exact_mod_cast NeZero.ne b : (b:ℝ) ≠ 0),mul_comm]
  exact hn.symm

theorem polygonRay_unique {j k : ZMod b} {x y : ℝ} (h : polygonRay j x = polygonRay k y)
    (hl : -polygonStep b < x-y) (hr : x-y < polygonStep b) : j = k ∧ x = y := by
  obtain ⟨n,hn⟩ := polygonRay_spacing h
  have hp := polygonStep_pos b
  have hu : (n:ℝ) < 1 := (mul_lt_mul_iff_left₀ hp).mp (by linarith)
  have hd : (-1:ℝ) < n := (mul_lt_mul_iff_left₀ hp).mp (by linarith)
  have hn' : n = 0 := by
    have : n < 1 := by exact_mod_cast hu
    have : -1 < n := by exact_mod_cast hd
    omega
  rw [hn',Int.cast_zero,zero_mul] at hn
  obtain rfl := sub_eq_zero.mp hn
  exact ⟨regularPolygonCircleHom_injective b (add_right_cancel h),rfl⟩

def polygonGap (s t : ZMod b → ℝ) (j : ZMod b) : Set Real.Angle :=
  polygonRay j '' Icc (t j) (polygonStep b + s (j+1))

def smallPolygonCuts (s t : ZMod b → ℝ) :=
  ∀ j, -(polygonStep b / 2) < s j ∧ s j < 0 ∧ 0 < t j ∧ t j < polygonStep b / 2

variable {s t : ZMod b → ℝ}

theorem smallPolygonCuts.geometry (h : smallPolygonCuts s t) :
    (∀ j, IsCompact (polygonGap s t j) ∧ IsPathConnected (polygonGap s t j)) ∧
    Pairwise fun j k => Disjoint (polygonGap s t j) (polygonGap s t k) := by
  constructor
  · intro j
    have hc : Continuous (polygonRay j) := by unfold polygonRay; fun_prop
    exact ⟨isCompact_Icc.image hc,((convex_Icc _ _).isPathConnected
      (nonempty_Icc.mpr (by linarith [(h j).2.2.2,(h (j+1)).1]))).image hc⟩
  intro j k hjk
  apply disjoint_left.mpr
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ ⟨y,⟨hy,hy'⟩,he⟩
  exact hjk (polygonRay_unique he
    (by linarith [(h k).2.2.1,(h (j+1)).2.1])
    (by linarith [(h j).2.2.1,(h (k+1)).2.1])).1.symm

theorem smallPolygonCuts.cover (h : smallPolygonCuts s t) (θ : Real.Angle) :
    θ ∈ ⋃ j, polygonGap s t j ↔ ∀ k, θ ∉ polygonRay k '' Ioo (s k) (t k) := by
  constructor
  · intro hθ k hk
    obtain ⟨j,x,⟨hx,hx'⟩,rfl⟩ := mem_iUnion.mp hθ
    obtain ⟨y,⟨hy,hy'⟩,he⟩ := hk
    have hxl := (h j).2.2.1.trans_le hx
    have hxr : x < polygonStep b := by linarith [(h (j+1)).2.1]
    rcases le_or_gt 0 y with hp|hp
    · obtain ⟨rfl,rfl⟩ := polygonRay_unique he (by linarith)
        (by linarith [(h k).2.2.2])
      exact hy'.not_ge hx
    · have e : polygonRay k y = polygonRay (j+1) (x - polygonStep b) := by
        rw [polygonRay_next,add_sub_cancel,he]
      obtain ⟨rfl,rfl⟩ := polygonRay_unique e (by linarith [(h k).1]) (by linarith)
      linarith
  · intro hθ
    obtain ⟨j,x,⟨hx,hx'⟩,rfl⟩ := polygonRay_cover b θ
    refine mem_iUnion.mpr ⟨j,x,⟨?_,?_⟩,rfl⟩
    · exact le_of_not_gt fun he => hθ j ⟨x,⟨(h j).2.1.trans_le hx,he⟩,rfl⟩
    · by_contra! he
      exact hθ (j+1) ⟨x-polygonStep b,⟨by linarith,by linarith [(h (j+1)).2.2.1]⟩,
        by rw [polygonRay_next,add_sub_cancel]⟩

end SteklovLean.Realization.Finite.BridgeScale
