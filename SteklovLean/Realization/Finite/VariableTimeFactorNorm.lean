module

public import SteklovLean.Realization.Finite.NormalizedSlopeScaled
public import SteklovLean.Realization.Finite.QuadraticTimeFactor

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite
variable {Q F : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A smooth map evaluated at a variable time has a quadratic remainder
in the full original scaled norm. The coefficient is the actual integral
of its second time derivative. -/
theorem variableTime_scaled_quadratic (k : ℕ) (a M H : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {S : Set E} {D W : Set (Q × ℝ)} {V : Set ℝ}
      {r ε : ℝ} (f : Q × ℝ → F) (p : E → Q × ℝ) (u : E → ℝ),
      Convex ℝ S → IsOpen S → IsOpen W → IsOpen D → IsOpen V →
      Icc (0:ℝ) 1 ⊆ V → (∀ z ∈ D, ∀ s ∈ V, (z.1,s*z.2) ∈ W) →
      ContDiffOn ℝ ∞ f W →
      ScaledHolder.MemScaledHolder D (k+1) a 1 (quadraticTimeCoefficient f) →
      ScaledHolder.scaledHolderNorm D (k+1) a 1 (quadraticTimeCoefficient f) ≤ H →
      ScaledHolder.MemScaledHolder S (k+1) a r p →
      ScaledHolder.scaledHolderNorm S (k+1) a r p ≤ M →
      MapsTo p S D → (∀ x ∈ S, (p x).2 = u x) →
      ScaledHolder.MemScaledHolder S (k+1) a r u →
      ScaledHolder.scaledHolderNorm S (k+1) a r u ≤ ε →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r
        (fun x => f ((p x).1,u x) - f ((p x).1,0) -
          (fderiv ℝ f ((p x).1,0)) (0,u x)) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r
        (fun x => f ((p x).1,u x) - f ((p x).1,0) -
          (fderiv ℝ f ((p x).1,0)) (0,u x)) ≤ C*ε^2 := by
  let A := ScaledHolder.compositionConstant a (k+1) M M
  let C := (ScaledHolder.productConstant (k+1) : ℝ)^2 * A * H
  have hA : 0 ≤ A := zero_le_one.trans (ScaledHolder.compositionConstant_ge_one a (k+1) hM hM)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro E _ _ S D W V r ε f p u hs hso hw hdo hv hiv hm hf hc hcN hp hpN hpD hpU hu huN hd
  have hr := hp.2.2.1
  have he : 0 ≤ ε := (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _).trans huN
  have hcoeff : ScaledHolder.MemScaledHolder S (k+1) a r (quadraticTimeCoefficient f ∘ p) :=
    ScaledHolder.memScaledHolder_comp_positive_order hs hso.uniqueDiffOn hdo.uniqueDiffOn
      (by linarith : 0 < 2*r) hd (by omega) hc hp hpD
  have hz : ScaledHolder.scaledHolderNorm S (k+1) a r p / 1 ≤ M := by
    simpa only [div_one] using hpN
  have hcomp : ScaledHolder.scaledHolderNorm S (k+1) a r (quadraticTimeCoefficient f ∘ p) ≤ A*H := by
    have h := ScaledHolder.scaledHolderNorm_comp_positive_order_le hs hso.uniqueDiffOn
      hdo.uniqueDiffOn (by omega : 1 ≤ k+1) hc hp hpD hd
    have hz0 : 0 ≤ ScaledHolder.scaledHolderNorm S (k+1) a r p / 1 := by
      simpa only [div_one] using ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r p
    exact h.trans (mul_le_mul
      (ScaledHolder.compositionConstant_mono ha.le (k+1) hz0 hz hz0 hz)
      hcN (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _) hA)
  have hsq := hu.smul hs hso.uniqueDiffOn (by linarith : 0 < 2*r) hd hu
  have hsqN : ScaledHolder.scaledHolderNorm S (k+1) a r (fun x => u x • u x) ≤
      (ScaledHolder.productConstant (k+1) : ℝ)*ε^2 := by
    have h := ScaledHolder.scaledHolderNorm_bilinear_le hs hso.uniqueDiffOn (k+1)
      (ContinuousLinearMap.lsmul ℝ ℝ) hu hu hd
    have hn := ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r u
    have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_lsmul_le
    calc
      _ ≤ _ := h
      _ ≤ (ScaledHolder.productConstant (k+1) : ℝ)*1*ε*ε := by gcongr
      _ = _ := by ring
  have hout := hsq.smul hs hso.uniqueDiffOn (by linarith : 0 < 2*r) hd hcoeff
  have houtN := ScaledHolder.scaledHolderNorm_bilinear_le hs hso.uniqueDiffOn (k+1)
    (ContinuousLinearMap.lsmul ℝ (E := F) ℝ) hsq hcoeff hd
  have heq : EqOn (fun x => (u x • u x) • (quadraticTimeCoefficient f ∘ p) x)
      (fun x => f ((p x).1,u x) - f ((p x).1,0) -
          (fderiv ℝ f ((p x).1,0)) (0,u x)) S := by
    intro x hx
    change (u x * u x) • quadraticTimeCoefficient f (p x) =
      f ((p x).1,u x) - f ((p x).1,0) - (fderiv ℝ f ((p x).1,0)) (0,u x)
    have hpath (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : ((p x).1,s*u x) ∈ W := by
      rw [← hpU x hx]
      exact hm _ (hpD hx) s (hiv hs')
    have hh := quadraticTimeCoefficient_eq hw hf (p x).1 (u x) hpath
    have hpx : ((p x).1,u x) = p x := by rw [← hpU x hx, Prod.mk.eta]
    calc
      _ = (u x * u x) • quadraticTimeCoefficient f ((p x).1,u x) :=
        congrArg (fun z => (u x * u x) • quadraticTimeCoefficient f z) hpx.symm
      _ = _ := by simpa only [pow_two] using hh.symm
  refine ⟨hout.congr heq,?_⟩
  have hn := congrArg ENNReal.toReal
    (ScaledHolder.eScaledHolderNorm_congr S (k+1) a r heq.symm)
  change ScaledHolder.scaledHolderNorm S (k+1) a r _ = _ at hn
  rw [hn]
  calc
    _ ≤ _ := houtN
    _ ≤ C*ε^2 := by
      have hB : ‖(ContinuousLinearMap.lsmul ℝ (E := F) ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_lsmul_le
      have hp0 : 0 ≤ (ScaledHolder.productConstant (k+1) : ℝ) := Nat.cast_nonneg _
      have hn1 := ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r (fun x => u x • u x)
      have hn2 := ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r (quadraticTimeCoefficient f ∘ p)
      calc
        _ ≤ (ScaledHolder.productConstant (k+1) : ℝ)*1*
            ((ScaledHolder.productConstant (k+1) : ℝ)*ε^2)*(A*H) := by gcongr
        _ = _ := by dsimp [C]; ring

end SteklovLean.Realization.Finite


