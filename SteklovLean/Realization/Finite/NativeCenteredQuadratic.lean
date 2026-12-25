module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.Analysis.Normed.Module.Connected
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
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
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
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- A closed native half-disk has its genuine within derivatives even at
its straight edge and its circular boundary. -/
theorem nativeClosedHalfDisk_uniqueDiffOn {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (Metric.closedBall (0:ℝ × ℝ) r ∩ {q | 0 ≤ q.1}) := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  have hconv : Convex ℝ H := (convex_Ici (0:ℝ)).linear_preimage (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap
  apply uniqueDiffOn_convex ((convex_closedBall 0 r).inter hconv)
  let p : ℝ × ℝ := (r/2,0)
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hsub : Metric.ball (0:ℝ × ℝ) r ∩ {q | 0 < q.1} ⊆ Metric.closedBall 0 r ∩ H := by
    intro q hq
    exact ⟨Metric.ball_subset_closedBall hq.1,(show 0 < q.1 from hq.2).le⟩
  have hp : p ∈ Metric.ball (0:ℝ × ℝ) r ∩ {q | 0 < q.1} := by
    constructor
    · rw [Metric.mem_ball,dist_zero_right]
      simp only [p,Prod.norm_def,Real.norm_eq_abs,abs_of_pos (half_pos hr),norm_zero]
      rw [max_eq_left (show 0 ≤ r/2 by positivity)]
      linarith
    · change 0 < r/2
      positivity
  exact ⟨p,interior_maximal hsub (Metric.isOpen_ball.inter hopen) hp⟩

/-- A closed-side C² germ with vanishing value and true first derivative
has the quantitative quadratic value and linear gradient bounds. -/
theorem nativeHalfPlane_centered_C2_low_jets {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {q | 0 ≤ q.1}) (hf0 : f 0 = 0)
    (hd0 : fderivWithin ℝ f {q | 0 ≤ q.1} 0 = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 → 0 ≤ q.1 →
      ‖f q‖ ≤ M*‖q‖^2 ∧
      ‖fderivWithin ℝ f {q | 0 ≤ q.1} q‖ ≤ M*‖q‖ ∧
      ‖iteratedFDerivWithin ℝ 2 f {q | 0 ≤ q.1} q‖ ≤ M := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let T : Set (ℝ × ℝ) := Metric.closedBall 0 1 ∩ H
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hHconv : Convex ℝ H := (convex_Ici (0:ℝ)).linear_preimage (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap
  have hTconv : Convex ℝ T := (convex_closedBall 0 1).inter hHconv
  have hTU : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn (by norm_num)
  have hTcompact : IsCompact T := by
    apply (isCompact_closedBall (0:ℝ × ℝ) 1).of_isClosed_subset
    · exact isClosed_closedBall.inter (isClosed_le continuous_const continuous_fst)
    · exact inter_subset_left
  have hsub : T ⊆ H := inter_subset_right
  have hfT : ContDiffOn ℝ 2 f T := hf.mono hsub
  have h0T : (0:ℝ × ℝ) ∈ T := by simp [T,H]
  have hdT : fderivWithin ℝ f T 0 = 0 := by
    rw [fderivWithin_subset hsub (hTU 0 h0T) ((hf 0 (by simp [H])).differentiableWithinAt (by norm_num))]
    exact hd0
  have hcont : ContinuousOn (fun q => ‖iteratedFDerivWithin ℝ 2 f T q‖) T :=
    (hfT.continuousOn_iteratedFDerivWithin (by norm_num) hTU).norm
  obtain ⟨B,hB⟩ := hTcompact.bddAbove_image hcont
  let M := max B 0+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hess : ∀ q ∈ T, ‖iteratedFDerivWithin ℝ 2 f T q‖ ≤ M := by
    intro q hq
    exact (hB (mem_image_of_mem _ hq)).trans (by dsimp [M]; linarith [le_max_left B 0])
  have hgrad : ∀ q ∈ T, ‖fderivWithin ℝ f T q‖ ≤ M*‖q‖ := by
    intro q hq
    have hdiff : DifferentiableOn ℝ (fderivWithin ℝ f T) T :=
      (hfT.fderivWithin hTU (m := 1) (by norm_num)).differentiableOn (by norm_num)
    have hbound (x : ℝ × ℝ) (hx : x ∈ T) :
        ‖fderivWithin ℝ (fderivWithin ℝ f T) T x‖ ≤ M := by
      rw [← norm_iteratedFDerivWithin_one (fderivWithin ℝ f T) (hTU x hx),
        norm_iteratedFDerivWithin_fderivWithin hTU hx]
      exact hess x hx
    have hh := hTconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound h0T hq
    simpa [hdT] using hh
  refine ⟨M,hM,?_⟩
  intro q hq1 hqside
  have hqT : q ∈ T := ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hq1,hqside⟩
  have hgradq := hgrad q hqT
  have hvalue : ‖f q‖ ≤ M*‖q‖^2 := by
    by_cases hq0 : q = 0
    · simp [hq0,hf0]
    have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    let V : Set (ℝ × ℝ) := Metric.closedBall 0 ‖q‖ ∩ H
    have hVconv : Convex ℝ V := (convex_closedBall 0 ‖q‖).inter hHconv
    have hVU : UniqueDiffOn ℝ V := nativeClosedHalfDisk_uniqueDiffOn hqpos
    have hVsub : V ⊆ T := by
      intro x hx
      refine ⟨?_,hx.2⟩
      have hxq : ‖x‖ ≤ ‖q‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
      simpa [Metric.mem_closedBall,dist_zero_right] using hxq.trans hq1
    have hV0 : (0:ℝ × ℝ) ∈ V := by simp [V,H,hqpos.le]
    have hVq : q ∈ V := by simp [V,H,hqside]
    have hfV : ContDiffOn ℝ 2 f V := hfT.mono hVsub
    have hbound (x : ℝ × ℝ) (hx : x ∈ V) : ‖fderivWithin ℝ f V x‖ ≤ M*‖q‖ := by
      have he := fderivWithin_subset hVsub (hVU x hx)
        ((hfT x (hVsub hx)).differentiableWithinAt (by norm_num))
      rw [he]
      have hxq : ‖x‖ ≤ ‖q‖ := by simpa [V,Metric.mem_closedBall,dist_zero_right] using hx.1
      exact (hgrad x (hVsub hx)).trans (mul_le_mul_of_nonneg_left hxq hM.le)
    have hh := hVconv.norm_image_sub_le_of_norm_fderivWithin_le
      (hfV.differentiableOn (by norm_num)) hbound hV0 hVq
    simpa [hf0,pow_two,mul_assoc] using hh
  have hgrad_eq : fderivWithin ℝ f T q = fderivWithin ℝ f H q :=
    fderivWithin_subset hsub (hTU q hqT) ((hf q hqside).differentiableWithinAt (by norm_num))
  have hess_eq : iteratedFDerivWithin ℝ 2 f T q = iteratedFDerivWithin ℝ 2 f H q :=
    iteratedFDerivWithin_subset hsub hTU hH hf hqT
  exact ⟨hvalue,by simpa [hgrad_eq] using hgradq,by simpa [hess_eq] using hess q hqT⟩

/-- Subtract the actual value and within-gradient at the native pole. -/
def nativeCenteredAffine (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  f q - (f 0 + fderivWithin ℝ f {x | 0 ≤ x.1} 0 q)

/-- Centering any genuine closed-side C² germ yields the bounds required
for its zeroth, first and second scaled jets. -/
theorem nativeCenteredAffine_C2_low_jets {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f {q | 0 ≤ q.1}) :
    ∃ M : ℝ, 0 < M ∧ ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 → 0 ≤ q.1 →
      ‖nativeCenteredAffine f q‖ ≤ M*‖q‖^2 ∧
      ‖fderivWithin ℝ (nativeCenteredAffine f) {q | 0 ≤ q.1} q‖ ≤ M*‖q‖ ∧
      ‖iteratedFDerivWithin ℝ 2 (nativeCenteredAffine f) {q | 0 ≤ q.1} q‖ ≤ M := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let L : (ℝ × ℝ) →L[ℝ] ℝ := fderivWithin ℝ f H 0
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hE : ContDiffOn ℝ 2 (nativeCenteredAffine f) H := by
    have hh : ContDiffOn ℝ 2 (fun q => f q - (f 0+L q)) H :=
      hf.sub (contDiffOn_const.add L.contDiff.contDiffOn)
    exact hh
  have hE0 : nativeCenteredAffine f 0 = 0 := by simp [nativeCenteredAffine]
  have hfder : HasFDerivWithinAt f L H 0 :=
    ((hf 0 (by simp [H])).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hder : HasFDerivWithinAt (nativeCenteredAffine f) (0 : (ℝ × ℝ) →L[ℝ] ℝ) H 0 := by
    have hh := hfder.sub ((hasFDerivWithinAt_const (𝕜 := ℝ) (f 0) 0 H).add L.hasFDerivAt.hasFDerivWithinAt)
    convert hh using 1
    · funext x
      rfl
    · simp
  have hd0 : fderivWithin ℝ (nativeCenteredAffine f) H 0 = 0 := hder.fderivWithin (hH 0 (by simp [H]))
  exact nativeHalfPlane_centered_C2_low_jets hE hE0 hd0

/-- Centering does not alter the genuine within-jets of order at least two. -/
theorem nativeCenteredAffine_within_higher_jet {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {j : ℕ}
    (hside : 0 ≤ q.1) (hj : 2 ≤ j)
    (hf : ContDiffWithinAt ℝ j f {p | 0 ≤ p.1} q) :
    iteratedFDerivWithin ℝ j (nativeCenteredAffine f) {p | 0 ≤ p.1} q =
      iteratedFDerivWithin ℝ j f {p | 0 ≤ p.1} q := by
  let H : Set (ℝ × ℝ) := {p | 0 ≤ p.1}
  let L : (ℝ × ℝ) →L[ℝ] ℝ := fderivWithin ℝ f H 0
  let Q : ℝ × ℝ → ℝ := fun p => f 0 + L p
  have hH : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext p
      change (0 ≤ p.1) ↔ (0 ≤ p.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hQ : ContDiffAt ℝ ∞ Q q := contDiffAt_const.add L.contDiff.contDiffAt
  have hzero : iteratedFDerivWithin ℝ j Q H q = 0 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hH (hQ.of_le (by simp)) hside]
    apply norm_eq_zero.mp
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
    have hjk : j = (k+1)+1 := by omega
    rw [hjk, ← norm_iteratedFDeriv_fderiv]
    have hder : fderiv ℝ Q = fun _ => L := by
      funext p
      simpa [Q] using ((hasFDerivAt_const (𝕜 := ℝ) (f 0) p).add L.hasFDerivAt).fderiv
    rw [hder,iteratedFDeriv_succ_const]
    simp
  have hEq : nativeCenteredAffine f = f-Q := by
    funext p
    rfl
  rw [hEq,iteratedFDerivWithin_sub_apply hf (hQ.contDiffWithinAt.of_le (by simp)) hH hside,hzero,sub_zero]


end SteklovLean.Realization.Finite
