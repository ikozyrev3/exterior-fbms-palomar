module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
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
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Finite-order quantitative bounds for a genuine local inverse. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Composition estimate on finite differentiability germs. -/
theorem norm_iteratedFDeriv_comp_finite_germs
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (n : ℕ)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (C D : ℝ)
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨u,hu,hfu⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨v,hv,hgv⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t,htv,ht,hxt⟩ := mem_nhds_iff.mp hv
  obtain ⟨s,hsu,hs,hxs⟩ := mem_nhds_iff.mp (inter_mem hu (hf.continuousAt.preimage_mem_nhds (ht.mem_nhds hxt)))
  have hfs : ContDiffOn ℝ (n : ℕ∞ω) f s := hfu.mono (fun y hy => (hsu hy).1)
  have hgt : ContDiffOn ℝ (n : ℕ∞ω) g t := hgv.mono htv
  have hmap : MapsTo f s t := fun y hy => (hsu hy).2
  have hb := norm_iteratedFDerivWithin_comp_le hgt hfs (le_refl (n : ℕ∞ω))
    ht.uniqueDiffOn hs.uniqueDiffOn hmap hxs
    (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ht hxt]; exact hC i hi)
    (fun i hi hin => by rw [iteratedFDerivWithin_of_isOpen i hs hxs]; exact hD i hi hin)
  rwa [iteratedFDerivWithin_of_isOpen n hs hxs] at hb


/-- A recursive bound depending only on the input bounds and the order. -/
def inverseJetBound (A B D : ℝ) : ℕ → ℝ
  | 0 => D
  | n+1 => max (inverseJetBound A B D n)
      ((n.factorial : ℝ) * B * ((n.factorial : ℝ) * A * (inverseJetBound A B D n)^n)^n)

theorem one_le_inverseJetBound {A B D : ℝ} (hD : 1 ≤ D) (n : ℕ) :
    1 ≤ inverseJetBound A B D n := by
  induction n with
  | zero => exact hD
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- Explicit uniform version of the finite inverse jet induction. -/
theorem inverse_jets_explicit_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set F) (hU : IsOpen U) (f : E → F) (g : F → E)
    (n : ℕ) {A B D : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hs : ∀ q ∈ U, ContDiffAt ℝ (n+1) g q ∧ ContDiffAt ℝ (n+1) f (g q) ∧
      ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
        (fderiv ℝ f (g q)) ∧
      fderiv ℝ g q = ContinuousLinearMap.inverse (fderiv ℝ f (g q)))
    (hz : ∀ q ∈ U, ‖g q‖ ≤ D)
    (hf : ∀ i ≤ n+1, ∀ q ∈ U, ‖iteratedFDeriv ℝ i f (g q)‖ ≤ A)
    (hi : ∀ i ≤ n, ∀ q ∈ U, ‖iteratedFDeriv ℝ i
      (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
      (fderiv ℝ f (g q))‖ ≤ B) :
    ∀ i ≤ n+1, ∀ q ∈ U, ‖iteratedFDeriv ℝ i g q‖ ≤ inverseJetBound A B D (n+1) := by
  suffices hh : ∀ m ≤ n+1, ∀ i ≤ m, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ i g q‖ ≤ inverseJetBound A B D m by
    exact hh (n+1) le_rfl
  intro m
  induction m with
  | zero =>
    intro _ i hi q hq
    have : i = 0 := by omega
    subst i
    simpa only [norm_iteratedFDeriv_zero, inverseJetBound] using hz q hq
  | succ m ih =>
    intro hm i hi' q hq
    let C := inverseJetBound A B D m
    have hC : 1 ≤ C := one_le_inverseJetBound hD m
    have hc := ih (by omega)
    let V : ℝ := (m.factorial : ℝ) * A * C^m
    have hV : 1 ≤ V := by
      dsimp [V]
      have : (1:ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le this hA) (one_le_pow₀ hC)
    change ‖iteratedFDeriv ℝ i g q‖ ≤
      max C ((m.factorial : ℝ) * B * V^m)
    by_cases hit : i ≤ m
    · exact (hc i hit q hq).trans (le_max_left _ _)
    have he : i = m+1 := by omega
    subst i
    obtain ⟨hgs,hfs,his,heq⟩ := hs q hq
    let H := (fderiv ℝ f) ∘ g
    have hgs' : ContDiffAt ℝ m g q := hgs.of_le (by exact_mod_cast (show m ≤ n+1 by omega))
    have hfs' : ContDiffAt ℝ (m+1) f (g q) :=
      hfs.of_le (by exact_mod_cast (show m+1 ≤ n+1 by omega))
    have hDfs : ContDiffAt ℝ m (fderiv ℝ f) (g q) := hfs'.fderiv_right (by simp)
    have hHs : ContDiffAt ℝ m H q := hDfs.comp q hgs'
    have hHb : ∀ j ≤ m, ‖iteratedFDeriv ℝ j H q‖ ≤ V := by
      intro j hj
      have hh := norm_iteratedFDeriv_comp_finite_germs j
        (hgs'.of_le (by exact_mod_cast hj)) (hDfs.of_le (by exact_mod_cast hj)) A C
        (fun k hk => by rw [norm_iteratedFDeriv_fderiv]; exact hf (k+1) (by omega) q hq)
        (fun k hk hkj => (hc k (hkj.trans hj) q hq).trans (le_self_pow₀ hC (by omega)))
      apply hh.trans
      dsimp [V]
      gcongr
    have hcomp := norm_iteratedFDeriv_comp_finite_germs m hHs (his.of_le (by simp)) B V
      (fun j hj => hi j (by omega) q hq)
      (fun j hj hjm => (hHb j hjm).trans (le_self_pow₀ hV (by omega)))
    have hevent : fderiv ℝ g =ᶠ[𝓝 q]
        (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)) ∘ H := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact (hs y hy).2.2.2
    have hjetq := (hevent.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds
    rw [← norm_iteratedFDeriv_fderiv, hjetq]
    exact hcomp.trans (le_max_right _ _)

end SteklovLean.Realization.Finite


