module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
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
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.ScaledHolderFromJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 1200000

theorem linearPullback_iteratedFDeriv_norm_bound_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F)
    {f : F → G} (n : ℕ) (x : E) (hf : ContDiffAt ℝ n f (L x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖*‖L‖^n := by
  obtain ⟨V,hV,hfV⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
  have hp := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hfV.mono hUV) hU.uniqueDiffOn hp.uniqueDiffOn hxU
    (le_rfl : (n : ℕ∞ω) ≤ n)
  rw [iteratedFDerivWithin_of_isOpen n hp hxU,
    iteratedFDerivWithin_of_isOpen n hU hxU] at he
  change iteratedFDeriv ℝ n (fun y => f (L y)) x = _ at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)
theorem affineLinearPullback_iteratedFDeriv_norm_bound_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F) (a : F)
    {f : F → G} (n : ℕ) (x : E) (hf : ContDiffAt ℝ n f (a+L x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (a+L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (a+L x)‖*‖L‖^n := by
  have hs : ContDiffAt ℝ n (fun z : F => f (a+z)) (L x) :=
    hf.comp (L x) (contDiffAt_const.add contDiffAt_id)
  have hh := linearPullback_iteratedFDeriv_norm_bound_at L n x hs
  have he := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) n a (L x)
  rwa [he] at hh
theorem finite_slice_norm_le {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P × E → F}
    (p : P) (x : E) (n : ℕ) (hf : ContDiffAt ℝ n f (p,x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (p,y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (p,x)‖ := by
  let L := ContinuousLinearMap.inr ℝ P E
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P E
  have hfp : ContDiffAt ℝ n f ((p,0)+L x) := by simpa [L] using hf
  have hh := affineLinearPullback_iteratedFDeriv_norm_bound_at L (p,0) n x hfp
  have he : ‖iteratedFDeriv ℝ n (fun y => f (p,y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (p,x)‖*‖L‖^n := by simpa [L] using hh
  exact he.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL))

/-- Uniform quadratic scaled estimate for flat slices of a finite-order
family. Flatness is required only for the slice under consideration. -/
theorem flat_slices {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P × (ℝ × ℝ) → ℝ) (p₀ : P) (k : ℕ) (hk : 1 ≤ k)
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hf : ContDiffAt ℝ (k+1) f (p₀,0)) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ p ∈ Metric.ball p₀ η, ∀ r : ℝ, 0 < r → r < η →
        let F := fun w => f (p,w)
        F 0 = 0 → fderiv ℝ F 0 = 0 →
        ScaledHolder.MemScaledHolder (Metric.ball 0 r) k α r F ∧
        ScaledHolder.scaledHolderNorm (Metric.ball 0 r) k α r F ≤ C*r^2 := by
  let J := fun x => ∑ j ∈ Finset.range (k+2), ‖iteratedFDeriv ℝ j f x‖
  have hJ : ContinuousAt J (p₀,0) := by
    unfold J ContinuousAt
    apply tendsto_finsetSum
    intro i hi
    exact (hf.continuousAt_iteratedFDeriv (by
      exact_mod_cast (show i ≤ k+1 from Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).norm
  let H := |J (p₀,0)| + 1
  have hH : 0 < H := by unfold H; positivity
  have hb : ∀ᶠ x in 𝓝 (p₀,0), J x < H :=
    hJ.eventually_lt_const (by unfold H; linarith [le_abs_self (J (p₀,0))])
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((hf.eventually (by simp)).and hb)
  let C := (((k:ℝ)+1) + (2:ℝ)^(1-α)) * 2 * H
  refine ⟨min δ 1,C,lt_min hδ one_pos,by unfold C; positivity,?_⟩
  intro p hp r hr hre F hF0 hFd0
  have hr1 := (lt_min_iff.mp hre).2.le
  have loc (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      ContDiffAt ℝ (k+1) f (p,x) ∧ J (p,x) < H := by
    apply hd
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(lt_min_iff.mp (Metric.mem_ball.mp hp)).1,
      (Metric.mem_ball.mp hx).trans (lt_min_iff.mp hre).1⟩
  have hFcd (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      ContDiffAt ℝ (k+1) F x :=
    (loc x hx).1.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hFcdOn : ContDiffOn ℝ (k+1) F (Metric.ball (0 : ℝ × ℝ) r) :=
    fun x hx => (hFcd x hx).contDiffWithinAt
  have hSliceJet (j : ℕ) (hj : j ≤ k+1) (x : ℝ × ℝ)
      (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) : ‖iteratedFDeriv ℝ j F x‖ ≤ H := by
    apply (finite_slice_norm_le (f := f) p x j
      ((loc x hx).1.of_le (by exact_mod_cast hj))).trans
    apply le_trans _ (loc x hx).2.le
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f (p,x)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  have hsecond (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      DifferentiableAt ℝ (fderiv ℝ F) x := by
    have hF2 : ContDiffAt ℝ 2 F x :=
      (hFcd x hx).of_le (by exact_mod_cast (show 2 ≤ k+1 by omega))
    exact (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hessian (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ H := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hSliceJet 2 (by omega) x hx
  have hgradAt (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ 2*H*r := by
    have hh := (convex_ball (0 : ℝ × ℝ) r).norm_image_sub_le_of_norm_fderiv_le
      hsecond hessian (Metric.mem_ball_self hr) hx
    have hdist : dist x 0 ≤ 2*r := by
      have hx' : dist x 0 < r := Metric.mem_ball.mp hx
      linarith
    rw [dist_eq_norm] at hdist
    nlinarith [hh, mul_le_mul_of_nonneg_left hdist hH.le]
  have hgradBound (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      ‖fderiv ℝ F x‖ ≤ 2*H*r := by simpa [hFd0] using hgradAt x hx
  have hval (x : ℝ × ℝ) (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      ‖F x‖ ≤ 2*H*r^2 := by
    have hdiff (y : ℝ × ℝ) (hy : y ∈ Metric.ball (0 : ℝ × ℝ) r) :
        DifferentiableAt ℝ F y := (hFcd y hy).differentiableAt (by norm_num)
    have hh := (convex_ball (0 : ℝ × ℝ) r).norm_image_sub_le_of_norm_fderiv_le
      hdiff hgradBound (Metric.mem_ball_self hr) hx
    have hx' : dist x 0 ≤ r := (Metric.mem_ball.mp hx).le
    have hxnorm : ‖x‖ ≤ r := by simpa [dist_eq_norm] using hx'
    rw [hF0, sub_zero] at hh
    have hh' : ‖F x‖ ≤ 2*H*r*‖x‖ := by simpa using hh
    nlinarith [hh', mul_le_mul_of_nonneg_left hxnorm (by positivity : 0 ≤ 2*H*r)]
  have hjets (j : ℕ) (hj : j ≤ k+1) (x : ℝ × ℝ)
      (hx : x ∈ Metric.ball (0 : ℝ × ℝ) r) :
      r^j * ‖iteratedFDerivWithin ℝ j F (Metric.ball (0 : ℝ × ℝ) r) x‖ ≤ 2*H*r^2 := by
    rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hx]
    cases j with
    | zero =>
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hval x hx
    | succ j =>
      cases j with
      | zero =>
          rw [pow_one, norm_iteratedFDeriv_one]
          have hh := mul_le_mul_of_nonneg_left (hgradBound x hx) hr.le
          nlinarith
      | succ j =>
          have hp : r^(j+2) ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 (by omega)
          have hh := mul_le_mul hp (hSliceJet (j+2) (by omega) x hx)
            (norm_nonneg _) (sq_nonneg r)
          nlinarith [mul_nonneg hH.le (sq_nonneg r)]
  have hdiam : ∀ x ∈ Metric.ball (0 : ℝ × ℝ) r,
      ∀ y ∈ Metric.ball (0 : ℝ × ℝ) r, dist x y ≤ 2*r := by
    intro x hx y hy
    have hxy := dist_triangle x (0 : ℝ × ℝ) y
    have hx' : dist x 0 < r := Metric.mem_ball.mp hx
    have hy' : dist y 0 < r := Metric.mem_ball.mp hy
    rw [dist_comm (0 : ℝ × ℝ) y] at hxy
    linarith
  obtain ⟨hm,hnorm⟩ := ScaledHolder.scaled_holder_from_jets_uniform
    (convex_ball (0 : ℝ × ℝ) r) Metric.isOpen_ball ha ha1 hr
    (by positivity : 0 ≤ 2*H*r^2) hdiam hFcdOn hjets
  refine ⟨hm,?_⟩
  calc
    ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) r) k α r F ≤
        (((k:ℝ)+1)+(2:ℝ)^(1-α))*(2*H*r^2) := hnorm
    _ = C*r^2 := by dsimp [C]; ring
end SteklovLean.Realization.Finite.BridgeScale


