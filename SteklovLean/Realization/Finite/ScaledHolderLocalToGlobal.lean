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
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import SteklovLean.Realization.Finite.ScaledHolderConvex

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Set Metric
open scoped ENNReal BigOperators
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform local scaled Hölder estimates on balls of radius 1/4 control
all pairs on a uniquely differentiable set at unit scale. -/
theorem scaledHolder_unit_local_to_global {s : Set E} (hs : UniqueDiffOn ℝ s)
    {u : E → F} {k : ℕ} {a B : ℝ} (ha : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B)
    (hloc : ∀ x ∈ s, MemScaledHolder (ball x (1/4)) k a 1 u ∧
      scaledHolderNorm (ball x (1/4)) k a 1 u ≤ B) :
    MemScaledHolder s k a 1 u ∧
      scaledHolderNorm s k a 1 u ≤ ((k:ℝ)+9)*B := by
  have hxball (x : E) : x ∈ ball x (1/4:ℝ) := Metric.mem_ball_self (by norm_num)
  have hcontAt (x : E) (hx : x ∈ s) : ContDiffAt ℝ k u x :=
    (hloc x hx).1.2.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hxball x))
  have hcont : ContDiffOn ℝ k u s := by
    intro x hx
    exact (hcontAt x hx).contDiffWithinAt
  have hjetEq (j : ℕ) (hj : j ≤ k) (x : E) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ j u s x = iteratedFDeriv ℝ j u x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hs ((hcontAt x hx).of_le (by exact_mod_cast hj)) hx
  have hlocal (x : E) (hx : x ∈ s) :
      eScaledHolderNorm (ball x (1/4)) k a 1 u ≤ ENNReal.ofReal B := by
    have hf := (hloc x hx).1.2.2.2.2
    have hn := ENNReal.ofReal_le_ofReal (hloc x hx).2
    rw [show ENNReal.ofReal (scaledHolderNorm (ball x (1/4)) k a 1 u) =
      eScaledHolderNorm (ball x (1/4)) k a 1 u from ENNReal.ofReal_toReal hf.ne] at hn
    exact hn
  have hjet (j : ℕ) (hj : j ≤ k) (x : E) (hx : x ∈ s) :
      ‖iteratedFDeriv ℝ j u x‖ ≤ B := by
    have hp := ofReal_norm_le_eSupNormOn (ball x (1/4))
      (iteratedFDerivWithin ℝ j u (ball x (1/4))) x (hxball x)
    have hw := weighted_jet_sup_le_eScaledHolderNorm (ball x (1/4)) k j a 1 u hj
    simp only [one_pow,ENNReal.ofReal_one,one_mul] at hw
    have hh := (hp.trans hw).trans (hlocal x hx)
    rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (hxball x)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hh
  have hsup (j : ℕ) (hj : j ≤ k) :
      eSupNormOn s (iteratedFDerivWithin ℝ j u s) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro x
    rw [hjetEq j hj x x.property]
    exact ENNReal.ofReal_le_ofReal (hjet j hj x x.property)
  have hnear (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ ball x (1/4)) :
      ‖iteratedFDeriv ℝ k u x-iteratedFDeriv ℝ k u y‖ / dist x y ^ a ≤ B := by
    have he : eHolderSeminormOn (ball x (1/4)) a
        (iteratedFDerivWithin ℝ k u (ball x (1/4))) ≤ ENNReal.ofReal B := by
      have hh : eHolderSeminormOn (ball x (1/4)) a
          (iteratedFDerivWithin ℝ k u (ball x (1/4))) ≤
            eScaledHolderNorm (ball x (1/4)) k a 1 u := by
        simpa [eScaledHolderNorm] using
          (le_add_self : eHolderSeminormOn (ball x (1/4)) a
            (iteratedFDerivWithin ℝ k u (ball x (1/4))) ≤ _)
      exact hh.trans (hlocal x hx)
    have hp : ENNReal.ofReal (‖iteratedFDerivWithin ℝ k u (ball x (1/4)) x-
        iteratedFDerivWithin ℝ k u (ball x (1/4)) y‖ / dist x y ^ a) ≤
        eHolderSeminormOn (ball x (1/4)) a (iteratedFDerivWithin ℝ k u (ball x (1/4))) := by
      unfold eHolderSeminormOn
      exact le_iSup_of_le (⟨x,hxball x⟩ : ball x (1/4))
        (le_iSup (fun z : ball x (1/4) => ENNReal.ofReal
          (‖iteratedFDerivWithin ℝ k u (ball x (1/4)) x-
            iteratedFDerivWithin ℝ k u (ball x (1/4)) z‖ / dist x z ^ a)) ⟨y,hy⟩)
    rw [iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (hxball x),
      iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hy] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp (hp.trans he)
  have hholder : eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) ≤ ENNReal.ofReal (8*B) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    rw [hjetEq k le_rfl x x.property,hjetEq k le_rfl y y.property]
    apply ENNReal.ofReal_le_ofReal
    by_cases hxy : dist (x:E) y < 1/4
    · have hy : (y:E) ∈ ball (x:E) (1/4) := by simpa [Metric.mem_ball,dist_comm] using hxy
      exact (hnear x x.property y hy).trans (by linarith)
    · have hd : (1/4:ℝ) ≤ dist (x:E) y := le_of_not_gt hxy
      have hp : (1/4:ℝ) ≤ dist (x:E) y ^ a := by
        have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/4) hd ha.le
        have ht : (1/4:ℝ) ≤ (1/4:ℝ)^a := by
          exact Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) ha1.le
        linarith
      apply (div_le_iff₀ (by linarith : 0 < dist (x:E) y ^ a)).2
      have hn := norm_sub_le (iteratedFDeriv ℝ k u x) (iteratedFDeriv ℝ k u y)
      have hx := hjet k le_rfl x x.property
      have hy := hjet k le_rfl y y.property
      nlinarith [mul_nonneg hB (sub_nonneg.mpr hp)]
  have hsum : (∑ j ∈ Finset.range (k+1), ENNReal.ofReal (1^j) *
      eSupNormOn s (iteratedFDerivWithin ℝ j u s)) ≤ ENNReal.ofReal (((k:ℝ)+1)*B) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (k+1), ENNReal.ofReal B := by
        apply Finset.sum_le_sum
        intro j hj
        simpa using hsup j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl
  have hbound : eScaledHolderNorm s k a 1 u ≤ ENNReal.ofReal (((k:ℝ)+9)*B) := by
    unfold eScaledHolderNorm
    simp only [Real.one_rpow,ENNReal.ofReal_one,one_mul]
    have h := add_le_add hsum hholder
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    convert h using 1 <;> congr 1 <;> ring
  have hm : MemScaledHolder s k a 1 u :=
    ⟨ha,ha1,by norm_num,hcont,hbound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm,?_⟩
  unfold scaledHolderNorm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Scale-invariant local-to-global estimate, with the true within-domain
jets and Hölder quotient on the entire uniquely differentiable set. -/
theorem scaledHolder_local_to_global {s : Set E} (hs : UniqueDiffOn ℝ s)
    {u : E → F} {k : ℕ} {a r B : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hB : 0 ≤ B)
    (hloc : ∀ x ∈ s, MemScaledHolder (ball x (r/4)) k a r u ∧
      scaledHolderNorm (ball x (r/4)) k a r u ≤ B) :
    MemScaledHolder s k a r u ∧
      scaledHolderNorm s k a r u ≤ ((k:ℝ)+9)*B := by
  let t : Set E := (fun x : E => r • x) ⁻¹' s
  let v : E → F := fun x => u (r • x)
  have ht : UniqueDiffOn ℝ t := (dilation (E := E) r hr.ne').uniqueDiffOn_preimage_iff.2 hs
  have hl : ∀ x ∈ t, MemScaledHolder (ball x (1/4)) k a 1 v ∧
      scaledHolderNorm (ball x (1/4)) k a 1 v ≤ B := by
    intro x hx
    have hh := hloc (r • x) hx
    have he : (fun y : E => r • y) ⁻¹' ball (r • x) (r/4) = ball x (1/4) := by
      ext y
      change dist (r • y) (r • x) < r/4 ↔ dist y x < 1/4
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
      have he' : r/4 = r*(1/4) := by ring
      rw [he',mul_lt_mul_iff_right₀ hr]
    have hm := (memScaledHolder_dilation_iff (ball (r • x) (r/4))
      Metric.isOpen_ball.uniqueDiffOn u hr k a).2 hh.1
    have hn := scaledHolderNorm_dilation (ball (r • x) (r/4))
      Metric.isOpen_ball.uniqueDiffOn u hr k a hh.1
    rw [he] at hm hn
    exact ⟨hm,hn.trans_le hh.2⟩
  have hh := scaledHolder_unit_local_to_global ht ha ha1 hB hl
  have hm := (memScaledHolder_dilation_iff s hs u hr k a).1 hh.1
  have hn := scaledHolderNorm_dilation s hs u hr k a hm
  exact ⟨hm,hn.symm.trans_le hh.2⟩
end SteklovLean.Realization.Finite.ScaledHolder


