module

public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound
public import SteklovLean.Realization.Finite.ScaledHolderLinearPost
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set
open scoped ENNReal
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pairing of two genuine fields in the product norm. The sum bound
suffices for uniform phase parametrizations. -/
theorem scaledHolder_pair {s : Set E} (hs : UniqueDiffOn ℝ s)
    {k : ℕ} {a r : ℝ} {f : E → F} {g : E → G}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => (f x,g x)) ∧
      scaledHolderNorm s k a r (fun x => (f x,g x)) ≤
        scaledHolderNorm s k a r f + scaledHolderNorm s k a r g := by
  let L := ContinuousLinearMap.inl ℝ F G
  let R := ContinuousLinearMap.inr ℝ F G
  have hl := memScaledHolder_linear_post hs L hf
  have hr := memScaledHolder_linear_post hs R hg
  have he : (fun x => L (f x) + R (g x)) = (fun x => (f x,g x)) := by
    funext x
    simp [L,R]
  have hm := hl.add hr hs
  change MemScaledHolder s k a r (fun x => L (f x) + R (g x)) at hm
  rw [he] at hm
  refine ⟨hm,?_⟩
  have hh := scaledHolderNorm_add_le hs hl hr
  change scaledHolderNorm s k a r (fun x => L (f x) + R (g x)) ≤ _ at hh
  rw [he] at hh
  apply hh.trans
  have h1 := scaledHolderNorm_linear_post_le hs L hf
  have h2 := scaledHolderNorm_linear_post_le hs R hg
  exact add_le_add
    (h1.trans (by
      have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ F G
      simpa using mul_le_mul_of_nonneg_right hL (scaledHolderNorm_nonneg _ _ _ _ _)))
    (h2.trans (by
      have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ F G
      simpa using mul_le_mul_of_nonneg_right hR (scaledHolderNorm_nonneg _ _ _ _ _)))

end SteklovLean.Realization.Finite.ScaledHolder


