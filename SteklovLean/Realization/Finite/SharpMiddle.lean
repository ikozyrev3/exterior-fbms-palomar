module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.NativeSharpSum
public import SteklovLean.Realization.Finite.UniformGeometryActualFieldJets
public import SteklovLean.Realization.Finite.UniformGeometryBackgroundChartJets

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.SharpMiddle
open ForceBallField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {I J : Type*} [Fintype I] [Fintype J]

def gap {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (x : ℝ × ℝ) (i : I) :=
  articlePoleNativeChordSeparation (finitePoleTargetSourceCoordinates
    (realizationCriticalHeight d+x.1) ((A.fullPole i).1.1 : ℝ) x.2 (A.fullPole i).1.2)

theorem bound (n : ℕ) :
    ∃ U B D : ℝ, 0 < U ∧ 0 < B ∧ 0 < D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ (x : ℝ × ℝ) (r : ℝ), |x.1| ≤ 3 → |x.2| ≤ Real.pi → 0 < r → r ≤ 1 →
      (∀ i, r ≤ gap A x i) →
      let u := finiteDoublingNormalizedFieldChartLift d A
      ContDiffAt ℝ ∞ u x ∧ ‖iteratedFDeriv ℝ n u x‖ ≤
        |A.background|/d*U + B/d*(∑ j, |A.boundaryWeight j|) +
          (∑ i, |A.fullWeight i|)*(D*(1+|Real.log r|)/r^n) := by
  let K := Icc (-3:ℝ) 3 ×ˢ Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨U,hU,hu⟩ := eventually_finiteDoublingBackgroundField_chart_iteratedFDeriv_bound_outer
    n (K := K) (fun _ hx => abs_le.mpr hx.1)
  obtain ⟨B,hB,hb⟩ := eventually_finiteDoublingBoundaryPoleSumLift_iteratedFDeriv_bound (J := J) n hK
  obtain ⟨D,hD,hi⟩ := native_sum_sharp (I := I) n 3 one_pos
  refine ⟨U,B,D,hU,hB,hD,?_⟩
  filter_upwards [hu,hb,hi,self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hbgD hbdyD hintD hd hl
  intro A hsrc x r hx1 hx2 hr hr1 hg u
  have hx : x ∈ K := ⟨abs_le.mp hx1,abs_le.mp hx2⟩
  have ht : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+x.1 := by
    unfold realizationCriticalHeight
    rw [one_div,Real.log_inv]
    linarith [(abs_le.mp hx1).1]
  let sourceOffset := fun i => ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
  let sourceAngle := fun i => (A.fullPole i).1.2
  obtain ⟨hintSmooth,hintBound⟩ := hintD sourceOffset sourceAngle A.fullWeight x r hx1
    (fun i => (hsrc i).trans (by norm_num)) hr hr1 (fun i => by
      simpa [sourceOffset,sourceAngle,gap] using hg i)
  let bgfun : ℝ × ℝ → ℝ := fun y => A.background / d *
    upsilon (realizationCriticalParameter d) (realizationCriticalHeight d + y.1)
  let bdyfun : ℝ × ℝ → ℝ := finiteDoublingBoundaryPoleSumLift d
    A.boundaryAngle A.boundaryWeight
  let intfun : ℝ × ℝ → ℝ := finiteInteriorCylinderPolePullbackSumLift d
    (sourceOffset) (sourceAngle) A.fullWeight
  let sumfun : ℝ × ℝ → ℝ := fun y => bgfun y + bdyfun y + intfun y
  have hbgSmooth : ContDiffAt ℝ ∞ bgfun x := by
    dsimp [bgfun]
    fun_prop
  have hbdySmooth : ContDiffAt ℝ ∞ bdyfun x := by
    apply finiteBoundaryPoleSumLift_contDiffAt_far d _ _ x hd hbgD.1
    exact ht
  have hlocal : finiteDoublingNormalizedFieldChartLift d A =ᶠ[𝓝 x] sumfun := by
    have far : ∀ᶠ y : ℝ × ℝ in 𝓝 x,
        Real.artanh (realizationCriticalParameter d) + 1 < realizationCriticalHeight d + y.1 :=
      (continuous_const.add continuous_fst).continuousAt (Ioi_mem_nhds (ht))
    have gaps : ∀ᶠ y : ℝ × ℝ in 𝓝 x, ∀ i, 0 < articlePoleNativeChordSeparation
        (finitePoleTargetSourceCoordinates (realizationCriticalHeight d + y.1)
          (A.fullPole i).1.1 y.2 (A.fullPole i).1.2) := by
      apply Filter.eventually_all.mpr
      intro i
      have cont : Continuous (fun y : ℝ × ℝ =>
          |(realizationCriticalHeight d + y.1) - (A.fullPole i).1.1| +
            angleChord (((y.2 - Real.Angle.toReal (finitePoleCircleAngle
              (A.fullPole i).1.2)) : ℝ) : Real.Angle)) :=
        ((continuous_const.add continuous_fst).sub continuous_const).abs.add
          (angleChord_continuous.comp (Real.Angle.continuous_coe.comp
            (continuous_snd.sub continuous_const)))
      apply cont.continuousAt
      apply Ioi_mem_nhds
      have h := hr.trans_le (hg i)
      unfold gap at h

      exact h
    filter_upwards [far,gaps] with y hy hg
    have heq := finiteDoublingNormalizedFieldChartLift_eq_components A y hy hg
    simpa [sumfun, bgfun, bdyfun, intfun, sourceOffset, sourceAngle] using heq
  have hjetLocal := (hlocal.iteratedFDeriv ℝ n).eq_of_nhds
  have hjetSum : iteratedFDeriv ℝ n sumfun x =
      iteratedFDeriv ℝ n bgfun x + iteratedFDeriv ℝ n bdyfun x +
        iteratedFDeriv ℝ n intfun x := by
    dsimp [sumfun]
    rw [fun_iteratedFDeriv_add_apply (f := fun y => bgfun y + bdyfun y)
        (g := intfun) ((hbgSmooth.add hbdySmooth).of_le (by simp))
        (hintSmooth.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (f := bgfun) (g := bdyfun)
        (hbgSmooth.of_le (by simp)) (hbdySmooth.of_le (by simp))]
  have hjet : iteratedFDeriv ℝ n (finiteDoublingNormalizedFieldChartLift d A) x =
      iteratedFDeriv ℝ n bgfun x + iteratedFDeriv ℝ n bdyfun x +
        iteratedFDeriv ℝ n intfun x := hjetLocal.trans hjetSum
  refine ⟨((hbgSmooth.add hbdySmooth).add hintSmooth).congr_of_eventuallyEq hlocal,?_⟩
  unfold u
  rw [hjet]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hbgD.2 A.background x hx) (hbdyD.2 A.boundaryAngle A.boundaryWeight x hx)))
    hintBound)


open ScaledHolder


