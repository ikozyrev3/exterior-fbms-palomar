module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import SteklovLean.Realization.Finite.BridgePhysicalGradient
public import SteklovLean.Realization.Finite.BridgeProjectionUniformJets

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The actual normalized orthogonal projection is uniformly bilipschitz
on one common closed displacement ball for every source height. -/
theorem physicalRadiusNormalizedCoordinates_uniform_bilipschitz :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ,
      (∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) δ,
        ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) δ,
          (1/2 : ℝ)*‖x-y‖ ≤ ‖physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y‖ ∧
          ‖physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y‖ ≤ (3/2 : ℝ)*‖x-y‖) ∧
      InjOn (physicalRadiusNormalizedCoordinates t) (Metric.closedBall 0 δ) := by
  obtain ⟨B,hB,hfirst⟩ := physicalRadiusNormalizedError_uniform_first_jet
  obtain ⟨_,_,hjets⟩ := physicalRadiusNormalizedError_uniform_jets 1
  let δ := min 1 (1/(2*(B+1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδB : B*δ ≤ 1/2 := by
    have hh := min_le_right (1:ℝ) (1/(2*(B+1)))
    have hp : 0 < 2*(B+1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ B)
    have he : B*(1/(2*(B+1))) ≤ 1/2 := by
      rw [← mul_div_assoc,mul_one]
      apply (div_le_iff₀ hp).2
      nlinarith
    exact hmul.trans he
  refine ⟨δ,hδ,hδ1,?_⟩
  intro t
  let e : ℝ × ℝ → ℝ × ℝ := fun x => physicalRadiusNormalizedCoordinates t x-x
  let S : Set (ℝ × ℝ) := Metric.closedBall 0 δ
  have hS : Convex ℝ S := convex_closedBall _ _
  have hnorm (x : ℝ × ℝ) (hx : x ∈ S) : ‖x‖ ≤ δ := by
    simpa [S,Metric.mem_closedBall,dist_zero_right] using hx
  have hediff (x : ℝ × ℝ) (hx : x ∈ S) : DifferentiableAt ℝ e x :=
    ((hjets t x ((hnorm x hx).trans hδ1)).1).differentiableAt (by simp)
  have hebound (x : ℝ × ℝ) (hx : x ∈ S) : ‖fderiv ℝ e x‖ ≤ 1/2 :=
    (hfirst t x ((hnorm x hx).trans hδ1)).trans
      ((mul_le_mul_of_nonneg_left (hnorm x hx) (by linarith)).trans hδB)
  have heLip (x : ℝ × ℝ) (hx : x ∈ S) (y : ℝ × ℝ) (hy : y ∈ S) :
      ‖e x-e y‖ ≤ (1/2)*‖x-y‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le hediff hebound hy hx
  have hboth (x : ℝ × ℝ) (hx : x ∈ S) (y : ℝ × ℝ) (hy : y ∈ S) :
      (1/2 : ℝ)*‖x-y‖ ≤ ‖physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y‖ ∧
      ‖physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y‖ ≤ (3/2 : ℝ)*‖x-y‖ := by
    have heq : physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y-(x-y) = e x-e y := by
      dsimp [e]
      abel
    have hdiffnorm : ‖(x-y)-(physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y)‖ = ‖e x-e y‖ := by
      rw [norm_sub_rev,heq]
    have hL := norm_le_norm_sub_add (x-y) (physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y)
    rw [hdiffnorm] at hL
    have hR := norm_le_norm_sub_add (physicalRadiusNormalizedCoordinates t x-physicalRadiusNormalizedCoordinates t y) (x-y)
    rw [heq] at hR
    constructor <;> linarith [heLip x hx y hy]
  refine ⟨hboth,?_⟩
  intro x hx y hy heq
  have hh := (hboth x hx y hy).1
  rw [heq,sub_self,norm_zero] at hh
  have hn : ‖x-y‖ = 0 := by linarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The physical tangent coordinates have uniform two-sided distance bounds
on the original cylinder, with the actual pole radius as scale. -/
theorem physicalProjectedCoordinates_uniform_bilipschitz :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ (p q q' : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)),
      ‖cylinderPoleCoordinates p q‖ ≤ δ → ‖cylinderPoleCoordinates p q'‖ ≤ δ →
      (annulusRadius c p.1 / 2)*‖cylinderPoleCoordinates p q-cylinderPoleCoordinates p q'‖ ≤
        ‖physicalProjectedCoordinates p q-physicalProjectedCoordinates p q'‖ ∧
      ‖physicalProjectedCoordinates p q-physicalProjectedCoordinates p q'‖ ≤
        (3*annulusRadius c p.1 / 2)*‖cylinderPoleCoordinates p q-cylinderPoleCoordinates p q'‖ := by
  obtain ⟨δ,hδ,_,h⟩ := physicalRadiusNormalizedCoordinates_uniform_bilipschitz
  refine ⟨δ,hδ,?_⟩
  intro c hc hc1 p q q' hq hq'
  have ha : 0 < annulusRadius c p.1 := annulusRadius_pos hc hc1 p.1
  have hqmem : cylinderPoleCoordinates p q ∈ Metric.closedBall (0 : ℝ × ℝ) δ := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hq
  have hq'mem : cylinderPoleCoordinates p q' ∈ Metric.closedBall (0 : ℝ × ℝ) δ := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hq'
  obtain ⟨hl,hu⟩ := (h p.1).1 _ hqmem _ hq'mem
  have hl' := mul_le_mul_of_nonneg_left hl (le_of_lt ha)
  have hu' := mul_le_mul_of_nonneg_left hu (le_of_lt ha)
  have he : ‖physicalProjectedCoordinates p q-physicalProjectedCoordinates p q'‖ =
      annulusRadius c p.1 * ‖physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)-
        physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q')‖ := by
    rw [physicalProjectedCoordinates,physicalProjectedCoordinates,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  rw [he]
  constructor <;> nlinarith

/-- The actual orthogonal projection separates points of the original cylinder
in one uniform neighborhood of every pole. -/
theorem physicalProjectedCoordinates_uniform_injective :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ (p : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)),
      InjOn (physicalProjectedCoordinates p)
        {q | ‖cylinderPoleCoordinates p q‖ ≤ δ} := by
  obtain ⟨δ,hδ,h⟩ := physicalProjectedCoordinates_uniform_bilipschitz
  refine ⟨δ,hδ,?_⟩
  intro c hc hc1 p q hq q' hq' he
  have hl := (h hc hc1 p q q' hq hq').1
  rw [he,sub_self,norm_zero] at hl
  have ha : 0 < annulusRadius c p.1 / 2 := by
    have := annulusRadius_pos hc hc1 p.1
    positivity
  have hn : ‖cylinderPoleCoordinates p q-cylinderPoleCoordinates p q'‖ = 0 := by
    have := norm_nonneg (cylinderPoleCoordinates p q-cylinderPoleCoordinates p q')
    nlinarith
  have heq := sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hfirst := congrArg Prod.fst heq
  have hsecond := congrArg Prod.snd heq
  dsimp [cylinderPoleCoordinates] at hfirst hsecond
  have hr : q.1 = q'.1 := Subtype.ext (by linarith)
  have ha' : q.2 = q'.2 := by
    have hh := Real.Angle.toReal_injective hsecond
    exact (sub_left_inj).mp hh
  exact Prod.ext hr ha'

end SteklovLean.Realization.Finite.BridgeScale


