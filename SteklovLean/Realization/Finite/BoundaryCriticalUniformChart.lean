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
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BoundaryChartVerticalError
public import SteklovLean.Realization.Finite.SelfForceFarHeight
public import SteklovLean.Realization.Finite.UniformHorizontalImages

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- A compact set of marked boundary charts covering the complete critical
branch segment and all canonical representatives of its boundary angles. -/
def criticalBoundaryMarks : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (fun p : ℝ × ℝ => (p,(Real.artanh p.1,p.2))) ''
    (Icc (1/2:ℝ) (3/4) ×ˢ Icc (-Real.pi) Real.pi)

theorem criticalBoundaryMarks_compact : IsCompact criticalBoundaryMarks := by
  let S : Set (ℝ × ℝ) := Icc (1/2:ℝ) (3/4) ×ˢ Icc (-Real.pi) Real.pi
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℝ × ℝ => (p,(Real.artanh p.1,p.2))) S := by
    intro p hp
    have hfrac : ContinuousAt (fun x : ℝ => (1+x)/(1-x)) p.1 := by
      apply ContinuousAt.div <;> try fun_prop
      linarith [hp.1.2]
    have hpos : 0 < (1+p.1)/(1-p.1) := div_pos (by linarith [hp.1.1]) (by linarith [hp.1.2])
    have hart : ContinuousAt Real.artanh p.1 := by
      unfold Real.artanh
      exact hfrac.sqrt.log (Real.sqrt_pos.mpr hpos).ne'
    exact (continuousAt_id.prodMk ((hart.comp continuous_fst.continuousAt).prodMk
      continuous_snd.continuousAt)).continuousWithinAt
  exact hS.image_of_continuousOn hcont

theorem criticalBoundaryMarks_valid {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (hz : z ∈ criticalBoundaryMarks) :
    0 < z.1.1 ∧ z.1.1 < 1 ∧ z.2 = (Real.artanh z.1.1,z.1.2) ∧
      (1/2:ℝ) ≤ z.1.1 := by
  obtain ⟨p,hp,rfl⟩ := hz
  exact ⟨by linarith [hp.1.1],by linarith [hp.1.2],rfl,hp.1.1⟩

/-- One radius and inverse-image size work for all actual boundary marks on
the critical branch, including all angle representatives in [-π,π]. -/
theorem criticalBoundaryMarks_uniform_image :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ z ∈ criticalBoundaryMarks,
      Set.InjOn (fun x => articleJointHorizontalProjection (z.1,x)) (Metric.ball z.2 ε) ∧
      Metric.closedBall (0 : ℝ × ℝ) η ⊆
        (fun x => articleJointHorizontalProjection (z.1,x)) '' Metric.ball z.2 ε := by
  obtain ⟨ε,η,hε,hη,h⟩ := articleHorizontalProjection_compact_image
    criticalBoundaryMarks_compact (fun z hz => by
      obtain ⟨h1,h2,h3,_⟩ := criticalBoundaryMarks_valid hz
      exact ⟨h1,h2,h3⟩) (m := (1/2:ℝ)) (by norm_num)
      (fun z hz => (criticalBoundaryMarks_valid hz).2.2.2)
  refine ⟨ε,η,hε,hη,?_⟩
  intro z hz
  have hm := criticalBoundaryMarks_valid hz
  have hcenter : articleJointHorizontalProjection z = 0 := by
    rcases z with ⟨⟨c,θ⟩,q⟩
    dsimp at hm
    rw [hm.2.2.1]
    exact articleJointHorizontalProjection_center hm.1 hm.2.1
  simpa [hcenter] using h z hz

/-- The actual marked charts along d ∈ (0,1/2] share an injectivity
neighborhood and contain one common closed physical ball. -/
theorem criticalBranch_nativeBoundary_uniform_image :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
        let c := realizationCriticalParameter d
        let θ := φ.toReal
        Set.InjOn (nativeBoundaryHorizontal c θ) (Metric.ball 0 ε) ∧
        Metric.closedBall (0 : ℝ × ℝ) η ⊆
          nativeBoundaryHorizontal c θ '' Metric.ball 0 ε := by
  obtain ⟨ε,η,hε,hη,himage⟩ := criticalBoundaryMarks_uniform_image
  refine ⟨ε,η,hε,hη,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  have hz : z ∈ criticalBoundaryMarks := by
    refine ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,?_⟩
    rfl
  obtain ⟨hinj,hcover⟩ := himage z hz
  have hshift (w : ℝ × ℝ) : q+w ∈ Metric.ball q ε ↔ w ∈ Metric.ball 0 ε := by
    simp only [Metric.mem_ball,dist_eq_norm]
    have he : q+w-q = w := by abel
    simp only [he,sub_zero]
  have hmap (w : ℝ × ℝ) :
      articleJointHorizontalProjection (z.1,q+w) = nativeBoundaryHorizontal c θ w := by
    cases w
    rfl
  constructor
  · intro x hx y hy he
    have he' : articleJointHorizontalProjection (z.1,q+x) =
        articleJointHorizontalProjection (z.1,q+y) := by simpa [hmap] using he
    have hh := hinj ((hshift x).2 hx) ((hshift y).2 hy) he'
    exact add_left_cancel hh
  · intro x hx
    obtain ⟨y,hy,he⟩ := hcover hx
    refine ⟨y-q,?_,?_⟩
    · apply (hshift (y-q)).1
      simpa only [add_sub_cancel] using hy
    · rw [← hmap]
      simpa only [add_sub_cancel] using he

/-- The native-to-physical radius comparison is uniform for the actual
critical branch and every boundary angle. -/
theorem criticalBranch_nativeBoundary_uniform_radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0 : ℝ × ℝ) ε,
        (1/4:ℝ)*‖w‖ ≤ ‖nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w‖ ∧
        ‖nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w‖ ≤ ‖w‖ := by
  obtain ⟨ε,hε,hbound⟩ := articleHorizontalProjection_compact_radius
    criticalBoundaryMarks_compact (fun z hz => by
      obtain ⟨h1,h2,h3,_⟩ := criticalBoundaryMarks_valid hz
      exact ⟨h1,h2,h3⟩) (m := (1/2:ℝ)) (by norm_num)
      (fun z hz => (criticalBoundaryMarks_valid hz).2.2.2)
  refine ⟨ε,hε,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  have hz : z ∈ criticalBoundaryMarks := by
    refine ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,?_⟩
    rfl
  have hq : q+w ∈ Metric.ball q ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : q+w-q = w := by abel
    rw [he]
    simpa [Metric.mem_ball,dist_zero_right] using hw
  have hh := hbound z hz (q+w) hq
  have hmap : articleJointHorizontalProjection (z.1,q+w) = nativeBoundaryHorizontal c θ w := by
    cases w
    rfl
  have he : q+w-q = w := by abel
  change (1/2:ℝ)/2*‖q+w-q‖ ≤ ‖articleJointHorizontalProjection (z.1,q+w)‖ ∧
    ‖articleJointHorizontalProjection (z.1,q+w)‖ ≤ (c+(1/2:ℝ)/2)*‖q+w-q‖ at hh
  rw [he,hmap] at hh
  constructor
  · norm_num at hh ⊢
    exact hh.1
  · exact hh.2.trans (by
      have hh' := mul_le_mul_of_nonneg_right (show c+(1/2:ℝ)/2 ≤ 1 by linarith) (norm_nonneg w)
      simpa using hh')


end SteklovLean.Realization.Finite
