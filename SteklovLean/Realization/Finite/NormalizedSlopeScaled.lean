module

public import SteklovLean.Realization.Finite.NormalizedSlopeJets
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound
public import SteklovLean.Realization.Finite.ScaledHolderSmoothBall

@[expose] public section

/-! Scaled estimates for the actual normalized graph slope. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Metric
open scoped ContDiff
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

namespace ScaledHolder

/-- The composition factor is monotone in both dimensionless bounds. -/
theorem compositionConstant_mono {a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    {z z' L L' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') (hL : 0 ≤ L) (hLL : L ≤ L') :
    compositionConstant a k z L ≤ compositionConstant a k z' L' := by
  induction k generalizing z z' with
  | zero => exact add_le_add le_rfl (Real.rpow_le_rpow hL hLL ha)
  | succ k ih =>
    change 1 + _ ≤ 1 + _
    apply add_le_add le_rfl
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hzz (Nat.cast_nonneg _))
      (ih (by positivity) (by linarith))
      (zero_le_one.trans (compositionConstant_ge_one a k (by positivity) hL))
      (mul_nonneg (Nat.cast_nonneg _) (hz.trans hzz))

end ScaledHolder

/-- The scalar factor in the normalized slope, smooth on the whole plane. -/
def graphSlopeFactor (v : Plane) : ℝ := (1+‖v‖^2)⁻¹

theorem graphSlopeFactor_contDiff : ContDiff ℝ ∞ graphSlopeFactor := by
  unfold graphSlopeFactor
  exact (contDiff_const.add (contDiff_id.norm_sq ℝ)).inv (fun x => by positivity)

/-- The scalar factor composed with a small genuine slope has uniformly
bounded original scaled norm. -/
theorem graphSlopeFactor_scaled_bound
    (k : ℕ) (a K : ℝ) (ha : 0 < a) (ha1 : a < 1) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set Plane} {r : ℝ} {g : Plane → Plane},
      Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r g →
      ScaledHolder.scaledHolderNorm S (k+1) a r g ≤ K*r →
      ScaledHolder.MemScaledHolder S (k+1) a r (graphSlopeFactor ∘ g) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r (graphSlopeFactor ∘ g) ≤ C := by
  let T := ball (0 : Plane) (K+1)
  have hT : 0 < K+1 := by linarith
  have hf : ScaledHolder.MemScaledHolder T (k+1) a 1 graphSlopeFactor :=
    ScaledHolder.memScaledHolder_smooth_ball _ graphSlopeFactor_contDiff _ _ _ hT ha ha1 (by norm_num)
  let N := ScaledHolder.scaledHolderNorm T (k+1) a 1 graphSlopeFactor
  let C := ScaledHolder.compositionConstant a (k+1) K K * N
  have hC : 0 ≤ C := mul_nonneg
    (zero_le_one.trans (ScaledHolder.compositionConstant_ge_one a (k+1) hK hK))
    (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _)
  refine ⟨C,hC,?_⟩
  intro S r g hs ho hr hr1 hd hg hgN
  have hmap : MapsTo g S T := by
    intro x hx
    have hh := (ScaledHolder.ofReal_norm_le_eSupNormOn S g x hx).trans
      (ScaledHolder.eSupNormOn_le_eScaledHolderNorm S (k+1) a r g)
    have hh' := ENNReal.toReal_mono hg.2.2.2.2.ne hh
    have hval : ‖g x‖ ≤ ScaledHolder.scaledHolderNorm S (k+1) a r g := by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ScaledHolder.scaledHolderNorm] using hh'
    change g x ∈ ball 0 (K+1)
    rw [mem_ball, dist_zero_right]
    have := hval.trans hgN
    nlinarith
  have hmem := ScaledHolder.memScaledHolder_comp_positive_order hs ho.uniqueDiffOn
    (isOpen_ball.uniqueDiffOn (𝕜 := ℝ)) (by linarith : 0 < 2*r) hd
    (by omega : 1 ≤ k+1) hf hg hmap
  refine ⟨hmem, ?_⟩
  have h := ScaledHolder.scaledHolderNorm_comp_positive_order_le hs ho.uniqueDiffOn
    (isOpen_ball.uniqueDiffOn (𝕜 := ℝ)) (by omega : 1 ≤ k+1) hf hg hmap hd
  have hz0 : 0 ≤ ScaledHolder.scaledHolderNorm S (k+1) a r g / 1 := by
    exact div_nonneg (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _) (by norm_num)
  have hz : ScaledHolder.scaledHolderNorm S (k+1) a r g / 1 ≤ K := by
    rw [div_one]
    exact hgN.trans (by nlinarith)
  exact h.trans (mul_le_mul_of_nonneg_right
    (ScaledHolder.compositionConstant_mono ha.le (k+1) hz0 hz hz0 hz)
    (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _))

/-- The normalized slope retains the physical radius in its full norm. -/
theorem normalizedGraphSlope_scaled_bound
    (k : ℕ) (a K : ℝ) (ha : 0 < a) (ha1 : a < 1) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set Plane} {r : ℝ} {g : Plane → Plane},
      Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r g →
      ScaledHolder.scaledHolderNorm S (k+1) a r g ≤ K*r →
      ScaledHolder.MemScaledHolder S (k+1) a r (normalizedGraphSlope ∘ g) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r (normalizedGraphSlope ∘ g) ≤ C*r := by
  obtain ⟨A,hA,hbound⟩ := graphSlopeFactor_scaled_bound k a K ha ha1 hK
  let B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  let C := (ScaledHolder.productConstant (k+1) : ℝ)*A*K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro S r g hs ho hr hr1 hd hg hgN
  obtain ⟨hf,hfN⟩ := hbound hs ho hr hr1 hd hg hgN
  have he : normalizedGraphSlope ∘ g = fun x => B ((graphSlopeFactor ∘ g) x) (g x) := rfl
  rw [he]
  have hm : ScaledHolder.MemScaledHolder S (k+1) a r
      (fun x => B ((graphSlopeFactor ∘ g) x) (g x)) :=
    hf.smul hs ho.uniqueDiffOn (by linarith : 0 < 2*r) hd hg
  refine ⟨hm,?_⟩
  have hh := ScaledHolder.scaledHolderNorm_bilinear_le hs ho.uniqueDiffOn (k+1) B hf hg hd
  have hn0 := ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r (graphSlopeFactor ∘ g)
  have hn1 := ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r g
  have hp : 0 ≤ (ScaledHolder.productConstant (k+1) : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ _ := hh
    _ ≤ (ScaledHolder.productConstant (k+1) : ℝ)*1*A*(K*r) := by gcongr
    _ = _ := by dsimp [C]; ring

end SteklovLean.Realization.Finite


