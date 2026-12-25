module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.Realization.Finite.ArticleBridgeEdgePositivity
public import SteklovLean.Realization.Finite.SmoothGermScaledHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Scaled cubic remainder of the recentered half-centre middle graph. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open scoped ContDiff
open Metric

theorem stack_cubic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hs : ContDiffAt ℝ ∞ F 0) (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0)
    (h2 : fderiv ℝ (fderiv ℝ F) 0 = 0) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      ScaledHolder.MemScaledHolder (ball 0 r) 4 α r F ∧
      ScaledHolder.scaledHolderNorm (ball 0 r) 4 α r F ≤ C*r^3 := by
  have hd := hs.fderiv_right (m := ∞) (by simp)
  obtain ⟨ε,C,he,hC,bound⟩ := smoothGerm_scaledHolder_vanishing _
    (hd.fderiv_right (m := ∞) (by simp)) h2 2 ha ha1
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    (((hs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)).and
      ((hd.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)))
  refine ⟨min ε δ,9*C,by positivity,by positivity,?_⟩
  intro r hr hr'
  obtain ⟨re,rd⟩ := lt_min_iff.mp hr'
  have diam : ∀ x ∈ ball (0:E) r, ∀ y ∈ ball (0:E) r, dist x y ≤ 2*r := by
    intro x hx y hy
    have h := dist_triangle x (0:E) y
    rw [dist_comm (0:E) y] at h
    linarith [mem_ball.mp hx,mem_ball.mp hy]
  obtain ⟨mem,bd⟩ := bound r hr re
  have hsub := (ball_subset_ball rd.le).trans sub
  obtain ⟨hm,hn⟩ := centeredAffineRemainder_scaled_bound (k := 1)
    isOpen_ball (convex_ball _ _) (mem_ball_self hr) ha ha1 hr (by positivity : 0 ≤ C*r)
    diam F (fun x hx => (hsub hx).1.differentiableAt_one.differentiableWithinAt)
    (fun x hx => (hsub hx).2.differentiableAt_one.differentiableWithinAt) mem bd
  have e : centeredAffineRemainder F = F := by funext x; simp [centeredAffineRemainder,h0,h1]
  rw [e] at hm hn
  exact ⟨hm,hn.trans_eq (by ring)⟩

theorem stack_second_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hs : ContDiffAt ℝ ∞ F 0) (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0)
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    let A := fderiv ℝ (fderiv ℝ F) 0
    let R := fun x => F x - (1/2:ℝ) * A x x
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      ScaledHolder.MemScaledHolder (ball 0 r) 4 α r R ∧
      ScaledHolder.scaledHolderNorm (ball 0 r) 4 α r R ≤ C*r^3 := by
  intro A R
  let Q := fun x => (1/2:ℝ) * A x x
  have hq (x) : HasFDerivAt Q (A x) x := by
    have h := (A.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_mul (1/2:ℝ)
    apply h.congr_fderiv
    ext v
    simp only [smul_apply,add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,
      smul_eq_mul,id_eq]
    rw [show A v x = A x v from hs.isSymmSndFDerivAt (by simp) v x]
    ring
  have hQ : ContDiffAt ℝ ∞ Q 0 := by unfold Q; fun_prop
  have der : fderiv ℝ R =ᶠ[𝓝 0] fun x => fderiv ℝ F x - A x := by
    filter_upwards [(hs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)] with x hx
    exact (hx.differentiableAt_one.hasFDerivAt.sub (hq x)).fderiv
  have d : HasFDerivAt (fderiv ℝ F) A 0 :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  apply stack_cubic R (hs.sub hQ) (by simp [R,h0]) _ _ ha ha1
  · simp only [der.self_of_nhds,h1,map_zero,sub_zero]
  · exact ((d.sub A.hasFDerivAt).congr_of_eventuallyEq der).fderiv.trans (sub_self _)

def stackTrace (F : ℝ × ℝ → ℝ) :=
  let A := fderiv ℝ (fderiv ℝ F) 0
  A (1,0) (1,0) + A (0,1) (0,1)

def stackQuadratic (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry F)
  1/2 * k * (x.1^2-x.2^2) + 1/4 * stackTrace F * (x.1^2+x.2^2)

theorem stack_middle_taylor (F : ℝ × ℝ → ℝ) (hs : ContDiffAt ℝ ∞ F 0)
    (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0)
    (hn : ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => F (x,y)) 0 0)
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    let A := fderiv ℝ (fderiv ℝ F) 0
    A (1,0) (0,1) = 0 ∧ A (0,1) (1,0) = 0 ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      ScaledHolder.MemScaledHolder (ball 0 r) 4 α r (F - stackQuadratic F) ∧
      ScaledHolder.scaledHolderNorm (ball 0 r) 4 α r (F - stackQuadratic F) ≤ C*r^3 := by
  intro A
  have line : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have zero : (fun y : ℝ => fderiv ℝ F (0,y) (1,0)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hn,line.eventually
      ((hs.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))] with y hy dy
    have dx : HasDerivAt (fun x : ℝ => (x,y)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact (dy.differentiableAt_one.hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ => (x,y)) 0 dx).unique hy
  have d : HasFDerivAt (fderiv ℝ F) A 0 :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have eval : HasFDerivAt (fun x => fderiv ℝ F x (1,0)) (A.flip (1,0)) 0 := by
    simpa using d.clm_apply (hasFDerivAt_const ((1,0) : ℝ × ℝ) 0)
  have dy : HasDerivAt (fun y : ℝ => ((0,y) : ℝ × ℝ)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have ey : A (0,1) (1,0) = 0 :=
    (eval.comp_hasDerivAt 0 dy).unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq zero)
  have ex : A (1,0) (0,1) = 0 :=
    ((hs.isSymmSndFDerivAt (by simp)) (1,0) (0,1)).trans ey
  have eq : F - stackQuadratic F = fun x => F x - 1/2 * A x x := by
    funext x
    have e : x = x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
    have de : A x x = A (x.1 • (1,0) + x.2 • (0,1)) (x.1 • (1,0) + x.2 • (0,1)) :=
      congrArg₂ (fun v w => A v w) e e
    rw [Pi.sub_apply,de]
    change F x - (1/2 * ((A (1,0) (1,0) - A (0,1) (0,1))/2) * (x.1^2-x.2^2) +
      1/4 * (A (1,0) (1,0) + A (0,1) (0,1)) * (x.1^2+x.2^2)) = _
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,ex,ey]
    ring
  refine ⟨ex,ey,?_⟩
  rw [eq]
  exact stack_second_remainder F hs h0 h1 ha ha1


end SteklovLean.Realization.Finite.BridgeScale
