module

public import SteklovLean.Realization.Finite.ArticleGraphChangeReparam
public import SteklovLean.Realization.Finite.NormalizedSlopeScaled
public import SteklovLean.Realization.Finite.ScaledHolderLinear

@[expose] public section

/-! The actual vertical graph residual in arbitrary scaled order. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original scaled norm controls the true horizontal displacement. -/
theorem articleGraphChange_displacement_all_norm
    (k : ℕ) (a K : ℝ) (ha : 0 < a) (ha1 : a < 1) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S : Set Plane} {r ε : ℝ} (g : Plane → Plane) (u : Plane → ℝ),
      Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r g →
      ScaledHolder.scaledHolderNorm S (k+1) a r g ≤ K*r →
      ScaledHolder.MemScaledHolder S (k+1) a r u →
      ScaledHolder.scaledHolderNorm S (k+1) a r u ≤ ε →
      ScaledHolder.MemScaledHolder S (k+1) a r
        (fun x => articleGraphChangeHorizontalShift (g x) (u x)) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r
        (fun x => articleGraphChangeHorizontalShift (g x) (u x)) ≤ D*ε*r := by
  obtain ⟨C,hC,hv⟩ := normalizedGraphSlope_scaled_bound k a K ha ha1 hK
  let B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  let D := (ScaledHolder.productConstant (k+1) : ℝ)*C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro S r ε g u hs ho hr hr1 hd hg hgN hu huN
  obtain ⟨hm,hmN⟩ := hv hs ho hr hr1 hd hg hgN
  have he : (fun x => articleGraphChangeHorizontalShift (g x) (u x)) =
      (fun x => B (((-u) : Plane → ℝ) x) ((normalizedGraphSlope ∘ g) x)) := by
    funext x
    simp only [B, ContinuousLinearMap.lsmul_apply, Pi.neg_apply, Function.comp_apply,
      articleGraphChangeHorizontalShift, normalizedGraphSlope, smul_smul, div_eq_mul_inv, neg_mul]
  rw [he]
  have hun := hu.const_smul ho.uniqueDiffOn (-1)
  have hu' : ScaledHolder.MemScaledHolder S (k+1) a r (-u) := by
    simpa only [neg_one_smul] using hun
  have hu'N : ScaledHolder.scaledHolderNorm S (k+1) a r (-u) ≤ ε := by
    have h := ScaledHolder.scaledHolderNorm_smul S ho.uniqueDiffOn hu (-1)
    simp only [neg_one_smul, norm_neg, norm_one, one_mul] at h
    exact h.le.trans huN
  have hm' := ScaledHolder.memScaledHolder_bilinear hs ho.uniqueDiffOn (by linarith : 0 < 2*r)
    hd (k+1) B hu' hm
  refine ⟨hm',?_⟩
  have hh := ScaledHolder.scaledHolderNorm_bilinear_le hs ho.uniqueDiffOn (k+1) B hu' hm hd
  have hε : 0 ≤ ε := (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _).trans huN
  have hn0 := ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r (-u)
  have hn1 := ScaledHolder.scaledHolderNorm_nonneg S (k+1) a r (normalizedGraphSlope ∘ g)
  have hp : 0 ≤ (ScaledHolder.productConstant (k+1) : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ _ := hh
    _ ≤ (ScaledHolder.productConstant (k+1) : ℝ)*1*ε*(C*r) := by gcongr
    _ = _ := by dsimp [D]; ring


end SteklovLean.Realization.Finite


