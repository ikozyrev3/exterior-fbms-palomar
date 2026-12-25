module

public import SteklovLean.Realization.Finite.BridgeHalfHeight
public import SteklovLean.Realization.Finite.ScaledHolderLinear

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1500000

theorem signed_add {S : Set ℂ} {R α : ℝ} {f g : ℂ → ℝ} {sign : ℝ}
    (hs : UniqueDiffOn ℝ S) (hf : MemScaledHolder S 4 α R f)
    (hg : MemScaledHolder S 4 α R g) (he : |sign| = 1) :
    MemScaledHolder S 4 α R (fun z => f z + sign*g z) ∧
    scaledHolderNorm S 4 α R (fun z => f z + sign*g z) ≤
      scaledHolderNorm S 4 α R f + scaledHolderNorm S 4 α R g := by
  refine ⟨hf.add (hg.const_smul hs sign) hs,?_⟩
  apply (add_estimate hs hf (hg.const_smul hs sign)).trans_eq
  rw [scaledHolderNorm_smul _ hs hg sign,Real.norm_eq_abs,he,one_mul]

def pull (f : ℝ × ℝ → ℝ) (z : ℂ) := f (z.re,z.im)


end SteklovLean.Realization.Finite.BridgeScale


