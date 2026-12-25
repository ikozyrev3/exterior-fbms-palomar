module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.ScaledHolderDerivative
public import SteklovLean.Realization.Finite.ScaledHolderIsometry

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- On the actual closed Euclidean dyadic annulus, all true jets through
order k+1 give the full scaled C^{k,α} norm. The proof uses the established
radial-and-circular path geometry of the nonconvex domain. -/
theorem dyadic_annulus_scaled_holder_from_jets {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Plane → F} {k : ℕ} {α R B : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (hB : 0 ≤ B)
    (hu : ContDiffOn ℝ (k+1) u (closedAnnulus R (2*R)))
    (hj : ∀ j ≤ k+1, ∀ x ∈ closedAnnulus R (2*R),
      R^j*‖iteratedFDerivWithin ℝ j u (closedAnnulus R (2*R)) x‖ ≤ B) :
    MemScaledHolder (closedAnnulus R (2*R)) k α R u ∧
      scaledHolderNorm (closedAnnulus R (2*R)) k α R u ≤
        ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B := by
  let S : Set Plane := closedAnnulus R (2*R)
  have hRR : R < 2*R := by linarith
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
  have htop := euclideanAnnulus_lower_jet_holder_bound hR hRR hu (Nat.lt_succ_self k)
    hα1.le (hfinite (k+1) le_rfl)
  have htop' : eHolderSeminormOn S α (iteratedFDerivWithin ℝ k u S) ≤
      ENNReal.ofReal ((B/R^(k+1))*(1+Real.pi)*(4*R)^(1-α)) := by
    apply htop.trans
    apply ENNReal.ofReal_le_ofReal
    have he := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj' (k+1) le_rfl)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hB (pow_nonneg hR.le _)))
    have hp : 0 ≤ (1+Real.pi)*(4*R)^(1-α) := by positivity
    have hh := mul_le_mul_of_nonneg_right he hp
    simpa only [S,show 2*(2*R) = 4*R by ring, mul_assoc] using hh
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
      ENNReal.ofReal (((k:ℝ)+1)*B+R^((k:ℝ)+α)*((B/R^(k+1))*(1+Real.pi)*(4*R)^(1-α))) := by
    unfold eScaledHolderNorm
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    exact add_le_add hsums (mul_le_mul' le_rfl htop')
  unfold scaledHolderNorm
  have ht := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have he : R^((k:ℝ)+α)*((B/R^(k+1))*(1+Real.pi)*(4*R)^(1-α)) =
      (1+Real.pi)*(4:ℝ)^(1-α)*B := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR.le]
    have hp : R^((k:ℝ)+α)*R^(1-α) = R^(k+1) := by
      rw [← Real.rpow_add hR,show (k:ℝ)+α+(1-α) = (↑(k+1):ℝ) by push_cast; ring,Real.rpow_natCast]
    calc
      _ = (R^((k:ℝ)+α)*R^(1-α))/R^(k+1)*((1+Real.pi)*(4:ℝ)^(1-α)*B) := by ring
      _ = _ := by rw [hp,div_self (pow_ne_zero _ hR.ne'),one_mul]
  rw [he] at ht
  convert ht using 1 <;> ring

/-- Finite-order version of the original linear pullback jet bound. -/
theorem finite_linear_pullback_jet_bound {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F)
    {f : F → G} (n : ℕ) (x : E) (hf : ContDiffAt ℝ n f (L x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖*‖L‖^n := by
  obtain ⟨V,hV,hfV⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
  have hp := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hfV.mono hUV) hU.uniqueDiffOn hp.uniqueDiffOn hxU
    (le_rfl : (n : ℕ∞ω) ≤ n)
  rw [iteratedFDerivWithin_of_isOpen n hp hxU,iteratedFDerivWithin_of_isOpen n hU hxU] at he
  change iteratedFDeriv ℝ n (fun y => f (L y)) x = _ at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)


end SteklovLean.Realization.Finite.BridgeScale


