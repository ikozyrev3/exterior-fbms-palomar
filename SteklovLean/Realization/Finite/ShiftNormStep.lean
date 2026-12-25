module

public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

/-! The recursive norm estimate for a variable shift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


/-- One derivative step for shifted increments. The two outer derivative
fields and the displacement derivative are genuine fields on the source. -/
theorem scaled_field_shift_succ_product_bound
    {S T : Set E} (_hc : Convex ℝ S) (ho : IsOpen S) (ht : IsOpen T)
    (u : E → F) (d : E → E) {k : ℕ} {a r A B C : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    (hu : DifferentiableOn ℝ u T) (hd : DifferentiableOn ℝ d S)
    (hb : S ⊆ T) (hs : ∀ x ∈ S, x+d x ∈ T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hv : ∀ x ∈ S, ‖u (x+d x)-u x‖ ≤ A)
    (hΔ : ScaledHolder.MemScaledHolder S k a r
      (fun x => fderiv ℝ u (x+d x)-fderiv ℝ u x))
    (hΔb : ScaledHolder.scaledHolderNorm S k a r
      (fun x => fderiv ℝ u (x+d x)-fderiv ℝ u x) ≤ B)
    (hW : ScaledHolder.MemScaledHolder S k a r
      (fun x => (fderiv ℝ u (x+d x)).comp (fderiv ℝ d x)))
    (hWb : ScaledHolder.scaledHolderNorm S k a r
      (fun x => (fderiv ℝ u (x+d x)).comp (fderiv ℝ d x)) ≤ C)
    (_hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) :
    ScaledHolder.MemScaledHolder S (k+1) a r (fun x => u (x+d x)-u x) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r (fun x => u (x+d x)-u x) ≤
        A + r*(B + C) := by
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  let Δ := fun x => fderiv ℝ u (x+d x)-fderiv ℝ u x
  let V := fun x => fderiv ℝ u (x+d x)
  let W := fun x => (V x).comp (fderiv ℝ d x)
  have hdiff (x) (hx : x ∈ S) :
      HasFDerivAt (fun z => u (z+d z)-u z) (Δ x + W x) x := by
    have hu' (z) (hz : z ∈ T) := ((hu z hz).differentiableAt (ht.mem_nhds hz)).hasFDerivAt
    have hd' := ((hd x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt
    have h := ((hu' (x+d x) (hs x hx)).comp x ((hasFDerivAt_id x).add hd')).sub
      (hu' x (hb hx))
    have he : (fderiv ℝ u (x+d x)).comp (ContinuousLinearMap.id ℝ E + fderiv ℝ d x) -
        fderiv ℝ u x = Δ x + W x := by
      dsimp [Δ,W,V]
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]
      abel
    rw [← he]
    exact h
  have heq : EqOn (fderivWithin ℝ (fun z => u (z+d z)-u z) S)
      (fun x => Δ x + W x) S := by
    intro x hx
    rw [fderivWithin_of_isOpen ho hx, (hdiff x hx).fderiv]
  have hsum := hΔ.add hW ho.uniqueDiffOn
  have hder := hsum.congr heq.symm
  have hdb : r * ScaledHolder.scaledHolderNorm S k a r
      (fderivWithin ℝ (fun z => u (z+d z)-u z) S) ≤
      r*(B+C) := by
    have heqn := congrArg ENNReal.toReal (ScaledHolder.eScaledHolderNorm_congr S k a r heq)
    change ScaledHolder.scaledHolderNorm S k a r _ = _ at heqn
    rw [heqn]
    exact mul_le_mul_of_nonneg_left
      ((ScaledHolder.scaledHolderNorm_add_le ho.uniqueDiffOn hΔ hW).trans
        (add_le_add hΔb hWb)) hr.le
  exact ScaledHolder.scaledHolder_succ_bound ho.uniqueDiffOn ha ha1 hr
    (fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt) hA
    (by positivity) hv hder hdb

end SteklovLean.Realization.Finite


