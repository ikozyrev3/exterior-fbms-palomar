module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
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
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OperatorNorm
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
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-! **Extension across an edge.** A function of class `C³` on a closed half space `{b ≤ ℓ x}` near a point is the restriction of a function of class `C³` near this point. The extension is the reflection of higher order
`Σ_k a_k f (x + (c_k - 1) (ℓ x - b) e)` with `ℓ e = 1`, `c_k = -k` and `Σ a_k c_k^j = 1` for `j ≤ 3`. It is used for the charts of the half necks at the edges `φ = ±π/2`. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic
set_option autoImplicit false

section
variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Gluing of Taylor series** along a hyperplane. -/
theorem glue_taylor {ℓ : X →L[ℝ] ℝ} {U : Set X} {n : ℕ} {f g : X → G} {p q : X → FormalMultilinearSeries ℝ X G} (hf : HasFTaylorSeriesUpToOn n f p (U ∩ {x | 0 ≤ ℓ x})) (hg : HasFTaylorSeriesUpToOn n g q (U ∩ {x | ℓ x ≤ 0}))
    (e : ∀ x ∈ U, ℓ x = 0 → ∀ m : ℕ, m ≤ n → p x m = q x m) :
    HasFTaylorSeriesUpToOn n (fun x => if 0 ≤ ℓ x then f x else g x) (fun x => if 0 ≤ ℓ x then p x else q x) U := by
  classical
  have cl1 : IsClosed {x | 0 ≤ ℓ x} := isClosed_le continuous_const ℓ.continuous
  have cl2 : IsClosed {x | ℓ x ≤ 0} := isClosed_le ℓ.continuous continuous_const
  have un : U = (U ∩ {x | 0 ≤ ℓ x}) ∪ (U ∩ {x | ℓ x ≤ 0}) := by
    rw [← inter_union_distrib_left]; exact (inter_eq_left.mpr fun x _ => le_total 0 (ℓ x)).symm
  have r1 (m : ℕ) (x) (hx : 0 ≤ ℓ x) : (if 0 ≤ ℓ x then p x else q x) m = p x m := by simp only [hx, ite_true]
  have r2 (m : ℕ) (hm : m ≤ n) (x) (hU : x ∈ U) (hx : ℓ x ≤ 0) : (if 0 ≤ ℓ x then p x else q x) m = q x m := by
    by_cases h : 0 ≤ ℓ x
    · simp only [h, ite_true]; exact e x hU (le_antisymm hx h) m hm
    · simp only [h, ite_false]
  constructor
  · intro x hx
    by_cases h : 0 ≤ ℓ x
    · simp only [h, ite_true]; exact hf.zero_eq x ⟨hx, h⟩
    · simp only [h, ite_false]; exact hg.zero_eq x ⟨hx, (not_le.mp h).le⟩
  · intro m hm x hx
    have hm' : m < n := by exact_mod_cast hm
    rw [un]
    refine HasFDerivWithinAt.union ?_ ?_
    · by_cases h : 0 ≤ ℓ x
      · rw [r1 _ x h]
        exact (hf.fderivWithin m hm x ⟨hx, h⟩).congr (fun y hy => r1 m y hy.2) (r1 m x h)
      · exact HasFDerivWithinAt.of_notMem_closure fun hc => h (closure_minimal inter_subset_right cl1 hc)
    · by_cases h : ℓ x ≤ 0
      · rw [r2 _ hm' x hx h]
        exact (hg.fderivWithin m hm x ⟨hx, h⟩).congr (fun y hy => r2 m hm'.le y hy.1 hy.2) (r2 m hm'.le x hx h)
      · exact HasFDerivWithinAt.of_notMem_closure fun hc => h (closure_minimal inter_subset_right cl2 hc)
  · intro m hm
    have hm' : m ≤ n := by exact_mod_cast hm
    intro x hx
    rw [un]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : 0 ≤ ℓ x
      · exact (hf.cont m hm x ⟨hx, h⟩).congr (fun y hy => r1 m y hy.2) (r1 m x h)
      · exact continuousWithinAt_of_notMem_closure fun hc => h (closure_minimal inter_subset_right cl1 hc)
    · by_cases h : ℓ x ≤ 0
      · exact (hg.cont m hm x ⟨hx, h⟩).congr (fun y hy => r2 m hm' y hy.1 hy.2) (r2 m hm' x hx h)
      · exact continuousWithinAt_of_notMem_closure fun hc => h (closure_minimal inter_subset_right cl2 hc)

/-- The dilation by `c` in the direction `e`. -/
def edgeDilation (ℓ : X →L[ℝ] ℝ) (e : X) (c : ℝ) : X →L[ℝ] X := ContinuousLinearMap.id ℝ X + (c - 1) • ℓ.smulRight e

theorem edgeDilation_apply (ℓ : X →L[ℝ] ℝ) (e : X) (c : ℝ) (x : X) : edgeDilation ℓ e c x = x + ((c - 1) * ℓ x) • e := by
  simp [edgeDilation, smul_smul]

/-- The nodes `-1, -2, -3, -4` and the weights of the reflection. -/
def edgeNode (k : Fin 4) : ℝ := -((k : ℕ) + 1 : ℝ)
def edgeWeight : Fin 4 → ℝ := ![10, -20, 15, -4]

theorem edgeWeight_moment {j : ℕ} (hj : j ≤ 3) : ∑ k, edgeWeight k * edgeNode k ^ j = 1 := by
  interval_cases j <;> simp [Fin.sum_univ_four, edgeWeight, edgeNode] <;> norm_num

/-- The weights reproduce every multilinear map of degree at most three. -/
theorem edge_reproduce {ℓ : X →L[ℝ] ℝ} {e : X} {m : ℕ} (hm : m ≤ 3) (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => X) G) :
    ∑ k, edgeWeight k • T.compContinuousLinearMap (fun _ => edgeDilation ℓ e (edgeNode k)) = T := by
  classical
  ext v
  have key (c : ℝ) : T (fun i => edgeDilation ℓ e c (v i)) = ∑ s : Finset (Fin m), c ^ s.card • T (s.piecewise (fun i => ℓ (v i) • e) fun i => v i - ℓ (v i) • e) := by
    have h : (fun i => edgeDilation ℓ e c (v i)) = (fun i => c • (ℓ (v i) • e)) + fun i => v i - ℓ (v i) • e := by
      funext i
      rw [edgeDilation_apply, Pi.add_apply, smul_smul, sub_mul, one_mul, sub_smul]
      abel
    rw [h]
    refine (T.toMultilinearMap.map_add_univ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    have h2 := T.toMultilinearMap.map_piecewise_smul (fun _ => c) (s.piecewise (fun i => ℓ (v i) • e) fun i => v i - ℓ (v i) • e) s
    rw [Finset.prod_const] at h2
    refine Eq.trans (congrArg _ ?_) h2
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  have k1 := key 1
  have i1 : (fun i => edgeDilation ℓ e 1 (v i)) = v := by funext i; simp [edgeDilation_apply]
  rw [i1] at k1
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [key, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, k1]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_smul, edgeWeight_moment ((Finset.card_le_univ s).trans (by simpa using hm)), one_pow]

theorem taylor_sum {ι : Type*} {s : Set X} {n : ℕ} (I : Finset ι) {f : ι → X → G} {p : ι → X → FormalMultilinearSeries ℝ X G} (w : ι → ℝ) (h : ∀ i ∈ I, HasFTaylorSeriesUpToOn n (f i) (p i) s) :
    HasFTaylorSeriesUpToOn n (fun x => ∑ i ∈ I, w i • f i x) (fun x m => ∑ i ∈ I, w i • p i x m) s := by
  constructor
  · intro x hx
    change (∑ i ∈ I, w i • p i x 0) _ = _
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun i hi => congrArg (w i • ·) ((h i hi).zero_eq x hx)
  · intro m hm x hx
    have := HasFDerivWithinAt.fun_sum fun i hi => ((h i hi).fderivWithin m hm x hx).const_smul (w i)
    refine this.congr_fderiv ?_
    ext v y
    simp
  · intro m hm
    exact continuousOn_finsetSum _ fun i hi => ((h i hi).cont m hm).const_smul (w i)

/-- The extension at a point of the edge through the origin. -/
theorem exists_edge_extension_zero {ℓ : X →L[ℝ] ℝ} {e : X} (he : ℓ e = 1) {f : X → G} {x₀ : X} (h0 : ℓ x₀ = 0) (h : ContDiffWithinAt ℝ 3 f {x | 0 ≤ ℓ x} x₀) :
    ∃ g : X → G, ContDiffAt ℝ 3 g x₀ ∧ ∀ x, 0 ≤ ℓ x → g x = f x := by
  obtain ⟨u, hu, p, hp⟩ := (contDiffWithinAt_nat (n := 3)).mp h
  rw [insert_eq_of_mem (show x₀ ∈ {x | 0 ≤ ℓ x} from h0.ge)] at hu
  obtain ⟨V, hV, x₀V, hVu⟩ := mem_nhdsWithin.mp hu
  have A0 (k) : edgeDilation ℓ e (edgeNode k) x₀ = x₀ := by simp [edgeDilation_apply, h0]
  let U : Set X := V ∩ ⋂ k, edgeDilation ℓ e (edgeNode k) ⁻¹' V
  have oU : IsOpen U := hV.inter (isOpen_iInter_of_finite fun k => hV.preimage (edgeDilation ℓ e (edgeNode k)).continuous)
  have xU : x₀ ∈ U := ⟨x₀V, mem_iInter.mpr fun k => by rw [mem_preimage, A0]; exact x₀V⟩
  have t1 : HasFTaylorSeriesUpToOn (3 : ℕ) f p (U ∩ {x | 0 ≤ ℓ x}) := hp.mono fun x hx => hVu ⟨hx.1.1, hx.2⟩
  have t2 (k) : HasFTaylorSeriesUpToOn (3 : ℕ) (f ∘ edgeDilation ℓ e (edgeNode k)) (fun x m => (p (edgeDilation ℓ e (edgeNode k) x) m).compContinuousLinearMap fun _ => edgeDilation ℓ e (edgeNode k)) (U ∩ {x | ℓ x ≤ 0}) := by
    refine (hp.compContinuousLinearMap (edgeDilation ℓ e (edgeNode k))).mono fun x hx => hVu ⟨mem_iInter.mp hx.1.2 k, ?_⟩
    have l : ℓ (edgeDilation ℓ e (edgeNode k) x) = edgeNode k * ℓ x := by rw [edgeDilation_apply, map_add, map_smul, he, smul_eq_mul]; ring
    change 0 ≤ ℓ (edgeDilation ℓ e (edgeNode k) x)
    rw [l]
    exact mul_nonneg_of_nonpos_of_nonpos (by unfold edgeNode; linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]) hx.2
  have t3 := taylor_sum Finset.univ edgeWeight fun k _ => t2 k
  have gl := glue_taylor t1 t3 fun x _ hx m hm => by
    have Ax (k) : edgeDilation ℓ e (edgeNode k) x = x := by simp [edgeDilation_apply, hx]
    simp only [Ax]
    exact (edge_reproduce hm (p x m)).symm
  refine ⟨_, (gl.contDiffOn x₀ xU).contDiffAt (oU.mem_nhds xU), fun x hx => ?_⟩
  simp only [hx, ite_true]

/-- **Extension across an edge.** -/
theorem exists_edge_extension {ℓ : X →L[ℝ] ℝ} {e : X} (he : ℓ e = 1) {b : ℝ} {f : X → G} {x₀ : X} (h0 : b ≤ ℓ x₀) (h : ContDiffWithinAt ℝ 3 f {x | b ≤ ℓ x} x₀) :
    ∃ g : X → G, ContDiffAt ℝ 3 g x₀ ∧ ∀ x, b ≤ ℓ x → g x = f x := by
  rcases h0.lt_or_eq with h1 | h1
  · exact ⟨f, h.contDiffAt (mem_of_superset ((isOpen_lt continuous_const ℓ.continuous).mem_nhds h1) fun x (hx : b < ℓ x) => hx.le), fun _ _ => rfl⟩
  have l (x : X) (t : ℝ) : ℓ (x + t • e) = ℓ x + t := by rw [map_add, map_smul, he, smul_eq_mul, mul_one]
  have h' : ContDiffWithinAt ℝ 3 (fun x => f (x + b • e)) {x | 0 ≤ ℓ x} (x₀ + (-b) • e) := by
    refine ContDiffWithinAt.comp (x₀ + (-b) • e) (g := f) (t := {x | b ≤ ℓ x}) ?_ (by fun_prop) fun x hx => ?_
    · have : x₀ + (-b) • e + b • e = x₀ := by rw [neg_smul]; abel
      rw [this]; exact h
    · change b ≤ ℓ (x + b • e)
      rw [l]
      linarith [show 0 ≤ ℓ x from hx]
  obtain ⟨g, g1, g2⟩ := exists_edge_extension_zero he (by rw [l]; linarith) h'
  refine ⟨fun x => g (x + (-b) • e), ContDiffAt.comp x₀ (g := g) g1 (by fun_prop), fun x hx => ?_⟩
  refine (g2 _ (by rw [l]; linarith)).trans ?_
  congr 1
  rw [neg_smul]; abel
end


end Steklov.Realization.Analytic
