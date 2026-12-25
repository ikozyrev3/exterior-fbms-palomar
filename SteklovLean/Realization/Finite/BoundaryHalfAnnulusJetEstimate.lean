module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ScaledHolderDerivative
public import SteklovLean.Realization.Finite.ScaledHolderIsometry

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- On the actual closed complex half-annulus the next within-domain jet
controls the Hölder seminorm of the current jet. -/
theorem complexHalfAnnulus_lower_jet_holder_bound {ρ R a : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {u : ℂ → ℝ} {k j : ℕ} (hu : ContDiffOn ℝ k u (complexHalfAnnulus ρ R)) (hj : j < k)
    (ha : a ≤ 1)
    (hfinite : eSupNormOn (complexHalfAnnulus ρ R)
      (iteratedFDerivWithin ℝ (j+1) u (complexHalfAnnulus ρ R)) < ⊤) :
    eHolderSeminormOn (complexHalfAnnulus ρ R) a
      (iteratedFDerivWithin ℝ j u (complexHalfAnnulus ρ R)) ≤
      ENNReal.ofReal ((eSupNormOn (complexHalfAnnulus ρ R)
        (iteratedFDerivWithin ℝ (j+1) u (complexHalfAnnulus ρ R))).toReal*
        (1+Real.pi)*(2*R)^(1-a)) := by
  apply complexHalfAnnulus_eHolderSeminormOn_le
    (f := iteratedFDerivWithin ℝ j u (complexHalfAnnulus ρ R)) (a := a) (R := R)
    (M := (eSupNormOn (complexHalfAnnulus ρ R)
      (iteratedFDerivWithin ℝ (j+1) u (complexHalfAnnulus ρ R))).toReal) hρ
    (hu.differentiableOn_iteratedFDerivWithin (mod_cast hj) (complexHalfAnnulus_uniqueDiffOn hρ hR))
    ENNReal.toReal_nonneg (hρ.trans hR) ha
  intro x hx
  rw [norm_fderivWithin_iteratedFDerivWithin]
  have h := ENNReal.toReal_mono hfinite.ne
    (ofReal_norm_le_eSupNormOn _ (iteratedFDerivWithin ℝ (j+1) u (complexHalfAnnulus ρ R)) x hx)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h

/-- Explicit bound for the literal scaled norm on a physical half-annulus
from its actual weighted within-domain jets through the next order. -/
theorem wide_halfAnnulus_scaled_holder_from_jets
    {u : ℂ → ℝ} {k : ℕ} {α R B Λ : ℝ}
    (hΛ : 1 < Λ) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (hB : 0 ≤ B)
    (hu : ContDiffOn ℝ (k+1) u (complexHalfAnnulus R (Λ*R)))
    (hj : ∀ j ≤ k+1, ∀ x ∈ complexHalfAnnulus R (Λ*R),
      R^j*‖iteratedFDerivWithin ℝ j u (complexHalfAnnulus R (Λ*R)) x‖ ≤ B) :
    MemScaledHolder (complexHalfAnnulus R (Λ*R)) k α R u ∧
      scaledHolderNorm (complexHalfAnnulus R (Λ*R)) k α R u ≤
        ((k:ℝ)+1+(1+Real.pi)*(2*Λ)^(1-α))*B := by
  let S : Set ℂ := complexHalfAnnulus R (Λ*R)
  have hRR : R < Λ*R := by nlinarith [mul_pos (sub_pos.mpr hΛ) hR]
  have hj' (j : ℕ) (hj0 : j ≤ k+1) :
      eSupNormOn S (iteratedFDerivWithin ℝ j u S) ≤ ENNReal.ofReal (B/R^j) := by
    apply iSup_le
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (pow_pos hR _)).mpr (by
      simpa only [mul_comm,S] using hj j hj0 x x.property)
  have hfinite (j : ℕ) (hj0 : j ≤ k+1) :
      eSupNormOn S (iteratedFDerivWithin ℝ j u S) < ⊤ :=
    (hj' j hj0).trans_lt ENNReal.ofReal_lt_top
  have htop := complexHalfAnnulus_lower_jet_holder_bound hR hRR hu (Nat.lt_succ_self k)
    hα1.le (hfinite (k+1) le_rfl)
  have htop' : eHolderSeminormOn S α (iteratedFDerivWithin ℝ k u S) ≤
      ENNReal.ofReal ((B/R^(k+1))*(1+Real.pi)*((2*Λ)*R)^(1-α)) := by
    apply htop.trans
    apply ENNReal.ofReal_le_ofReal
    have he := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj' (k+1) le_rfl)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hB (pow_nonneg hR.le _)))
    have hp : 0 ≤ (1+Real.pi)*((2*Λ)*R)^(1-α) := by positivity
    have hh := mul_le_mul_of_nonneg_right he hp
    simpa only [S,mul_assoc] using hh
  have hm : MemScaledHolder S k α R u :=
    (memScaledHolder_iff_components S u k α R).mpr
      ⟨hα,hα1,hR,hu.of_le (by exact_mod_cast Nat.le_succ k),
        fun j hj0 => hfinite j (hj0.trans (Nat.le_succ _)),htop'.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm,?_⟩
  have hsums : (∑ j ∈ Finset.range (k+1), ENNReal.ofReal (R^j)*
      eSupNormOn S (iteratedFDerivWithin ℝ j u S)) ≤ ENNReal.ofReal (((k:ℝ)+1)*B) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), ENNReal.ofReal B := by
        apply Finset.sum_le_sum
        intro j hj0
        calc
          _ ≤ ENNReal.ofReal (R^j)*ENNReal.ofReal (B/R^j) :=
            mul_le_mul' le_rfl (hj' j (by have := Finset.mem_range.mp hj0; omega))
          _ = ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _),mul_div_cancel₀ B (pow_ne_zero _ hR.ne')]
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl
  have hbound : eScaledHolderNorm S k α R u ≤
      ENNReal.ofReal (((k:ℝ)+1)*B+R^((k:ℝ)+α)*((B/R^(k+1))*(1+Real.pi)*((2*Λ)*R)^(1-α))) := by
    unfold eScaledHolderNorm
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    exact add_le_add hsums (mul_le_mul' le_rfl htop')
  unfold scaledHolderNorm
  have ht := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have he : R^((k:ℝ)+α)*((B/R^(k+1))*(1+Real.pi)*((2*Λ)*R)^(1-α)) =
      (1+Real.pi)*(2*Λ)^(1-α)*B := by
    rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2*Λ) hR.le]
    have hp : R^((k:ℝ)+α)*R^(1-α) = R^(k+1) := by
      rw [← Real.rpow_add hR,show (k:ℝ)+α+(1-α) = (↑(k+1):ℝ) by push_cast; ring,Real.rpow_natCast]
    calc
      _ = (R^((k:ℝ)+α)*R^(1-α))/R^(k+1)*((1+Real.pi)*(2*Λ)^(1-α)*B) := by ring
      _ = _ := by rw [hp,div_self (pow_ne_zero _ hR.ne'),one_mul]
  rw [he] at ht
  convert ht using 1; ring


end SteklovLean.Realization.Finite
