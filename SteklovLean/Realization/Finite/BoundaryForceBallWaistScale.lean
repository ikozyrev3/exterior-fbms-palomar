module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BridgeForceBallBounds
public import SteklovLean.Realization.Finite.ForceBallBranch

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- A uniformly comparable positive boundary weight shifts the actual
absolute logarithmic waist scale by at most log 8. -/
theorem boundaryWaist_log_scale_bound {τ w : ℝ}
    (hτ : 0 < τ) (hwlo : (1/4:ℝ) ≤ w) (hwhi : w ≤ 2) :
    |Real.log (2/(τ*w))| ≤ |Real.log τ|+Real.log 8 := by
  have hw : 0 < w := by linarith
  have hratio : 1 ≤ 2/w := by
    apply (le_div_iff₀ hw).mpr
    linarith
  have hratio8 : 2/w ≤ 8 := by
    apply (div_le_iff₀ hw).mpr
    linarith
  have hlower : 0 ≤ Real.log (2/w) := Real.log_nonneg hratio
  have hupper : Real.log (2/w) ≤ Real.log 8 :=
    Real.log_le_log (by positivity) hratio8
  have he : 2/(τ*w) = (2/w)/τ := by ring
  rw [he,Real.log_div (by positivity : (2:ℝ)/w ≠ 0) hτ.ne']
  have hh := abs_sub (Real.log (2/w)) (Real.log τ)
  rw [abs_of_nonneg hlower] at hh
  linarith

/-- On the genuine local force-ball family, every boundary waist ratio is
uniformly bounded above and below, and its actual physical waist has the
same absolute logarithmic scale as the original paper parameter, up to log 8. -/
theorem forceBall_boundaryWaist_log_scale (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r L : ℝ, 0 < r ∧ r = ForceBallField.branchRadius γ b ∧ 0 < L ∧ ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.1 = ForceBallField.input γ b r d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        (doublingSourceGamma γ b/2 ≤ d*ForceBallField.scale γ b r d F ∧
          d*ForceBallField.scale γ b r d F ≤ 2*doublingSourceGamma γ b) ∧
        ‖z.1-regularPolygonDoublingCoordinates γ b‖ ≤ e d ∧
        let A := criticalFiniteDoublingData d z.1 z.2.2.2
        let τ := ForceBallField.waist γ b r d F
        (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) ∧
        |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧
        (∑ i, |A.fullWeight i|) ≤ L ∧ Function.Injective A.boundaryAngle ∧
        (∀ j, finiteDoublingBoundaryHeightResidual (d*Real.log τ) d A j = 0) ∧ ∀ j : ZMod b, (1/4:ℝ) ≤ A.boundaryWeight j ∧ A.boundaryWeight j ≤ 2 ∧
          |Real.log (2/(τ*A.boundaryWeight j))| ≤ ForceBallField.scale γ b r d F+Real.log 8 ∧
          |finiteDoublingBoundaryForce d A j| ≤ d^2 ∧
          |A.boundaryWeight j|+|A.boundaryWeight j*finiteDoublingBoundaryForce d A j|+
            (∑ k ∈ Finset.univ.erase j, |A.boundaryWeight k|)+
            (∑ i, |A.fullWeight i| * Real.exp (-(((A.fullPole i).1.1 : ℝ)-
              Real.artanh (realizationCriticalParameter d)))) ≤ 4+2*L := by
  let r := ForceBallField.branchRadius γ b
  have hchosen : r = ForceBallField.branchRadius γ b := rfl
  obtain ⟨L,hr,hL,e,he,hdata⟩ := Classical.choose_spec (ForceBallField.estimates γ b)
  generalize hx : Classical.choose (ForceBallField.estimates γ b) = x at hdata hr
  have hxr : x = r := hx.symm
  rw [hxr] at hdata hr
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨r,L,hr,hchosen,hL,e,he,?_⟩
  have hΓ := doublingSourceGamma_pos γ b
  filter_upwards [hdata,he.eventually_lt_const (half_pos hΓ),
    he.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    hgeometry 1 (by norm_num), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hΓsmall heps hfar hdpos hd1 F hF
  obtain ⟨hscale,hclose,z,hz,hres,hpos,hbg,hbd,hfull⟩ := hd F hF
  have hscale' : doublingSourceGamma γ b/2 ≤ d*ForceBallField.scale γ b r d F ∧
      d*ForceBallField.scale γ b r d F ≤ 2*doublingSourceGamma γ b := by
    constructor <;> linarith [(abs_le.mp hscale).1,(abs_le.mp hscale).2]
  have hclose' : ‖z.1-regularPolygonDoublingCoordinates γ b‖ ≤ e d := by rw [hz]; exact hclose
  have hc0 : (1/2:ℝ) ≤ realizationCriticalParameter 0 :=
    realizationCriticalParameter_ge_half (by norm_num : (0:ℝ) ≤ 1/2)
  have hc1 : realizationCriticalParameter 0 ≤ 1 := by
    unfold realizationCriticalParameter
    apply Real.sqrt_le_one.mpr
    norm_num
  refine ⟨z,hz,hres,hscale',hclose',?_⟩
  intro A τ
  have hfar' (i : ZMod γ) : Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ) := by
    have hh := hfar (((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d) (hpos i)
    linarith [hh.1]
  have hτid : τ = finiteDoublingWaistScale (doublingVarsigma z.1) d := by
    dsimp [τ,ForceBallField.waist]
    exact congrArg (fun y => finiteDoublingWaistScale (doublingVarsigma y) d) hz.symm
  have hlogτ : d*Real.log τ = doublingVarsigma z.1 := by
    rw [hτid]
    exact finiteDoublingWaistScale_scaled_log _ z.2.1.1.ne'
  have hheight : ∀ j, finiteDoublingBoundaryHeightResidual (d*Real.log τ) d A j = 0 := by
    rw [hlogτ]
    exact (criticalDoublingResidualMap_force_target_heights_zero d z F hres).2
  have hinj : Function.Injective A.boundaryAngle := z.2.2.1.2.2.2.2
  refine ⟨hpos,hfar',hbg,hbd,hfull,hinj,hheight,?_⟩
  intro j
  have hh := (doublingCoordinateDifference_abs_le z.1 (regularPolygonDoublingCoordinates γ b)).2.2.2.1 j
  have hh' : |A.boundaryWeight j-realizationCriticalParameter 0| ≤ e d := by
    change |doublingBoundaryWeight z.1 j-realizationCriticalParameter 0| ≤ e d
    have hcoord : |doublingBoundaryWeight z.1 j-realizationCriticalParameter 0| ≤
        ‖z.1-regularPolygonDoublingCoordinates γ b‖ := by
      simpa [regularPolygonDoublingCoordinates,doublingBoundaryWeight] using hh
    exact hcoord.trans hclose'
  have hwlo : (1/4:ℝ) ≤ A.boundaryWeight j := by linarith [(abs_le.mp hh').1]
  have hwhi : A.boundaryWeight j ≤ 2 := by linarith [(abs_le.mp hh').2]
  have hτ : 0 < τ := Real.exp_pos _
  have href := criticalFiniteDoublingData_reflected d z.1 z.2.2.2 z.2.2.1.2.2.1
  have heq : independentFiniteDoublingForces d A = F := congrArg (fun v => v.2.2) hres
  have hforce := (BridgeScale.reflected_full_forces_le_independent_norm A href F heq (d^2) hF).2.2 j
  refine ⟨hwlo,hwhi,?_,hforce,?_⟩
  have h := boundaryWaist_log_scale_bound hτ hwlo hwhi
  · change |Real.log (2/(τ*A.boundaryWeight j))| ≤ |Real.log τ|+Real.log 8
    exact h
  · have hd2 : d^2 ≤ 1 := pow_le_one₀ (le_of_lt hdpos) hd1.le
    have hq : |A.boundaryWeight j*finiteDoublingBoundaryForce d A j| ≤ 2 := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ A.boundaryWeight j)]
      have hh := mul_le_mul hwhi (hforce.trans hd2) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      nlinarith only [hh]
    have herase : (∑ k ∈ Finset.univ.erase j, |A.boundaryWeight k|) ≤ L := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)).trans hbd
    have hinterior : (∑ i, |A.fullWeight i| * Real.exp (-(((A.fullPole i).1.1 : ℝ)-
        Real.artanh (realizationCriticalParameter d)))) ≤ L := by
      apply (Finset.sum_le_sum (fun i _ => ?_)).trans hfull
      have he : Real.exp (-(((A.fullPole i).1.1 : ℝ)-Real.artanh (realizationCriticalParameter d))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hfar' i])
      exact mul_le_of_le_one_right (abs_nonneg _) he
    rw [abs_of_nonneg (by linarith : 0 ≤ A.boundaryWeight j)]
    linarith only [hwhi,hq,herase,hinterior]


end SteklovLean.Realization.Finite
