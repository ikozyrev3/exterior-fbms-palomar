module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Finite.ScaledHolderLinear

@[expose] public section

/-! Norm algebra used in the higher shifted-jet induction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem scaledHolderNorm_add_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    {k : ℕ} {a r : ℝ} {f g : E → F}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    scaledHolderNorm s k a r (fun x => f x+g x) ≤
      scaledHolderNorm s k a r f + scaledHolderNorm s k a r g := by
  have h := eScaledHolderNorm_add_le s hs k a r hf.2.2.2.1 hg.2.2.2.1
  simpa only [scaledHolderNorm, ENNReal.toReal_add hf.2.2.2.2.ne hg.2.2.2.2.ne] using
    ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf.2.2.2.2,hg.2.2.2.2⟩).ne h

theorem MemScaledHolder.sub {s : Set E} (hs : UniqueDiffOn ℝ s)
    {k : ℕ} {a r : ℝ} {f g : E → F}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => f x-g x) := by
  have hn := hg.const_smul hs (-1)
  have he : (fun x => f x-g x) = (fun x => f x+ ((-1:ℝ) • g) x) := by
    funext x
    simp only [neg_one_smul, sub_eq_add_neg, Pi.neg_apply]
  rw [he]
  exact hf.add hn hs

theorem scaledHolderNorm_sub_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    {k : ℕ} {a r : ℝ} {f g : E → F}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    scaledHolderNorm s k a r (fun x => f x-g x) ≤
      scaledHolderNorm s k a r f + scaledHolderNorm s k a r g := by
  have hn := hg.const_smul hs (-1)
  have h := scaledHolderNorm_add_le hs hf hn
  rw [scaledHolderNorm_smul s hs hg] at h
  have he : (fun x => f x-g x) = (fun x => f x+ ((-1:ℝ) • g) x) := by
    funext x
    simp only [neg_one_smul, sub_eq_add_neg, Pi.neg_apply]
  rw [he]
  simpa only [norm_neg, norm_one, one_mul] using h

/-- Reassemble a norm using the actual within derivative. -/
theorem scaledHolder_succ_bound {s : Set E} (hs : UniqueDiffOn ℝ s)
    {k : ℕ} {a r A B : ℝ} {f : E → F}
    (_ha : 0 < a) (_ha1 : a < 1) (hr : 0 < r)
    (hf : DifferentiableOn ℝ f s)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hv : ∀ x ∈ s, ‖f x‖ ≤ A)
    (hd : MemScaledHolder s k a r (fderivWithin ℝ f s))
    (hb : r * scaledHolderNorm s k a r (fderivWithin ℝ f s) ≤ B) :
    MemScaledHolder s (k+1) a r f ∧ scaledHolderNorm s (k+1) a r f ≤ A+B := by
  have hsup : eSupNormOn s f ≤ ENNReal.ofReal A := by
    apply iSup_le
    intro x
    exact ENNReal.ofReal_le_ofReal (hv x x.property)
  have hfinite := lt_of_le_of_lt hsup ENNReal.ofReal_lt_top
  have hm : MemScaledHolder s (k+1) a r f :=
    (memScaledHolder_succ_iff s hs f k a hr).mpr ⟨hf,hfinite,hd⟩
  refine ⟨hm,?_⟩
  rw [scaledHolderNorm_succ s hs hm]
  exact add_le_add (by simpa only [ENNReal.toReal_ofReal hA] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup) hb

end SteklovLean.Realization.Finite.ScaledHolder


