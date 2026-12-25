module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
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
public import SteklovLean.Realization.Finite.DoublingCoordinateAsymptotics
public import SteklovLean.Realization.Finite.DoublingResidualNormalization
public import SteklovLean.Realization.Finite.FiniteDoublingHalfBridgeScale
public import SteklovLean.Realization.Finite.PhysicalPoleDiskChordAdapter

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CompactComplementEnds
end SteklovLean.CompactComplementEnds
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

/-! Local physical exclusion on the square-root waist scale. -/
noncomputable section
open Set Topology Filter
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds ForceBallField

theorem waist_chord_physical_closed {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ p q : HalfCylinder (Real.artanh (realizationCriticalParameter d)),
      (p.1 : ℝ) ≤ realizationCriticalHeight d + 2 →
      cylinderPoleChordSeparation p q ≤ τ →
      annulusPhysicalPoleRadiusBetween p q < Real.sqrt τ := by
  obtain ⟨δ,hδ,_,H⟩ := exists_uniform_cylinderPoleChordSeparation_ge_min_of_physical_pole_radius
  let L := Real.exp (Real.artanh (Real.sqrt (1/2)) + 2)
  have hL : 0 < L := Real.exp_pos _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    exp_reciprocal_eventually_le_pow 10 hg (show 0 < 18*L by positivity),
    exp_reciprocal_eventually_le_pow 0 hg (show 0 < 6/δ by positivity)]
    with d hd hd1 hpow hsmall v hv τ p q hp hq
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hs : Real.sqrt τ ≤ Real.exp ((-G/2)/d) := by
    unfold τ finiteDoublingWaistScale
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,← add_div,add_halves]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv hd.le)
  have ht1 : τ < δ/3 := by
    rw [pow_zero] at hsmall
    have hle : τ ≤ Real.exp ((-G/2)/d) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith : v ≤ -G/2) hd.le)
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at hsmall
    linarith
  unfold realizationCriticalHeight at hp
  rw [one_div] at hp
  have hr : annulusRadius (realizationCriticalParameter d) p.1 ≤ L * d⁻¹ ^ 10 :=
    (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl p.1.property hp).2.1
  have hB : Real.sqrt τ * (9 * annulusRadius (realizationCriticalParameter d) p.1) < 1 := by
    calc
      _ ≤ Real.sqrt τ * (9 * (L * d⁻¹ ^ 10)) := by gcongr
      _ = 9*L*Real.sqrt τ / d^10 := by rw [inv_pow,div_eq_mul_inv]; ring
      _ < 1 := by
        apply (div_lt_one (by positivity)).mpr
        linarith [mul_le_mul_of_nonneg_left hs hL.le,show 0 < d^10 by positivity]
  by_contra! h
  obtain ⟨hrp,hmin⟩ := H hc.1 hc.2 p q (Real.sqrt τ) (Real.sqrt_nonneg _) h
  apply hq.not_gt
  refine (lt_min ht1 ?_).trans_le hmin
  rw [lt_div_iff₀ (by positivity)]
  have hmul := mul_lt_mul_of_pos_left hB (Real.sqrt_pos.mpr ht)
  rw [← mul_assoc,Real.mul_self_sqrt ht.le,mul_one] at hmul
  exact hmul

theorem waist_chord_physical {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ p q : HalfCylinder (Real.artanh (realizationCriticalParameter d)),
      (p.1 : ℝ) ≤ realizationCriticalHeight d + 2 →
      cylinderPoleChordSeparation p q < τ →
      annulusPhysicalPoleRadiusBetween p q < Real.sqrt τ := by
  filter_upwards [waist_chord_physical_closed hg] with d h v hv τ p q hp hq
  exact h v hv p q hp hq.le

variable {c : ℝ} {I J : Type}


variable [Fintype I] [Fintype J]


end SteklovLean.Realization.Finite.BridgeScale
