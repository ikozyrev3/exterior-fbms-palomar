module

public import SteklovLean.Realization.Finite.ShiftNormAdapter

@[expose] public section

/-! Shift estimates using just the original displacement norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set
open scoped NNReal
namespace SteklovLean.Realization.Finite

/-- The all-order shift estimate on bounded convex patches, with the
composition data derived from the original displacement norm. -/
theorem scaled_field_shift_norm
    (k : ℕ) (a I : ℝ) (hI : 0 ≤ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {S T : Set E} (u : E → F) (d : E → E) {r ε η : ℝ},
      Convex ℝ S → IsOpen S → Convex ℝ T → IsOpen T →
      ScaledHolder.MemScaledHolder T (k+1) a r u →
      ScaledHolder.scaledHolderNorm T (k+1) a r u ≤ ε →
      ScaledHolder.MemScaledHolder S (k+1) a r d →
      ScaledHolder.scaledHolderNorm S (k+1) a r d ≤ η*r →
      ScaledHolder.MemScaledHolder S (k+1) a r (id : E → E) →
      ScaledHolder.scaledHolderNorm S (k+1) a r (id : E → E) ≤ I*r →
      0 ≤ ε → 0 ≤ η → η ≤ 1/3 →
      S ⊆ T → (∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T) →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S k a r (fun x => u (x+d x)-u x) ∧
        ScaledHolder.scaledHolderNorm S k a r (fun x => u (x+d x)-u x) ≤ C*ε*η := by
  obtain ⟨C,hC,hbound⟩ := scaled_field_shift_all_orders k a (3*(I+1)) 2 (by positivity)
  refine ⟨3*C,by positivity,?_⟩
  intro E F _ _ _ _ S T u d r ε η hS ho hT ht hu hn hd hdN hi hiN he hη hη1 hb hs hdiam hdiamT
  obtain ⟨hdif,hv,hl,hg,hgl,hdd⟩ := scaled_shift_data hS ho hd hdN hη hI hi hiN hdiam
  have hr := hd.2.2.1
  have hsmall : 3*η ≤ 1 := by linarith
  have hbound' := hbound u d hS ho hT ht hu hn he (by positivity : 0 ≤ 3*η) hsmall hdif
    (fun x hx => (hv x hx).trans (by nlinarith))
    (fun x hx y hy => (hl x hx y hy).trans (by nlinarith [norm_nonneg (x-y)]))
    (fun j hj => ⟨(hg j hj).1,(hg j hj).2.trans (by nlinarith)⟩)
    (show LipschitzOnWith (2 : ℝ≥0) (fun x => x+d x) S from
      hgl.weaken (by exact_mod_cast (show 1+η ≤ (2:ℝ) by linarith)))
    hdd hb hs hdiam hdiamT
  exact ⟨hbound'.1,hbound'.2.trans_eq (by ring)⟩

end SteklovLean.Realization.Finite


