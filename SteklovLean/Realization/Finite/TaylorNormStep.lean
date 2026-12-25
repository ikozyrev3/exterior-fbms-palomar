module

public import SteklovLean.Realization.Finite.GraphTaylorVariableJet
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

/-! A scaled norm recursion for the variable Taylor remainder. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of the literal remainder is the remainder of the
first derivative plus a product of the shifted increment and the shift jet. -/
theorem graphTaylorRemainder_derivative_eq
    (f : E → F) (d : E → E) (x : E) (hf : ContDiffAt ℝ 2 f x)
    (hfd : DifferentiableAt ℝ f (x+d x)) (hd : DifferentiableAt ℝ d x) :
    fderiv ℝ (fun z => graphTaylorRemainder f z (d z)) x =
      graphTaylorRemainder (fderiv ℝ f) x (d x) +
        (fderiv ℝ f (x+d x)-fderiv ℝ f x).comp (fderiv ℝ d x) := by
  rw [(graphTaylorRemainder_variable_hasFDerivAt f d x hf hfd hd).fderiv]
  have hs : (fderiv ℝ (fderiv ℝ f) x).flip (d x) =
      (fderiv ℝ (fderiv ℝ f) x) (d x) := by
    ext v
    exact (hf.isSymmSndFDerivAt (by simp)).eq v (d x)
  rw [hs]
  rfl

/-- Reassemble the full norm using the lower-order Taylor remainder and
the two genuine derivative fields. -/
theorem graphTaylorRemainder_norm_succ
    {S T : Set E} (hc : Convex ℝ S) (ho : IsOpen S) (ht : IsOpen T)
    (f : E → F) (d : E → E) {k : ℕ} {a r A B C D : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    (hf : ContDiffOn ℝ 2 f T) (hd : DifferentiableOn ℝ d S)
    (hb : S ⊆ T) (hs : ∀ x ∈ S, x+d x ∈ T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hv : ∀ x ∈ S, ‖graphTaylorRemainder f x (d x)‖ ≤ A)
    (hR : ScaledHolder.MemScaledHolder S k a r
      (fun x => graphTaylorRemainder (fderiv ℝ f) x (d x)))
    (hRN : ScaledHolder.scaledHolderNorm S k a r
      (fun x => graphTaylorRemainder (fderiv ℝ f) x (d x)) ≤ B)
    (hU : ScaledHolder.MemScaledHolder S k a r
      (fun x => fderiv ℝ f (x+d x)-fderiv ℝ f x))
    (hUN : ScaledHolder.scaledHolderNorm S k a r
      (fun x => fderiv ℝ f (x+d x)-fderiv ℝ f x) ≤ C)
    (hV : ScaledHolder.MemScaledHolder S k a r (fderiv ℝ d))
    (hVN : ScaledHolder.scaledHolderNorm S k a r (fderiv ℝ d) ≤ D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) :
    ScaledHolder.MemScaledHolder S (k+1) a r (fun x => graphTaylorRemainder f x (d x)) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r (fun x => graphTaylorRemainder f x (d x)) ≤
        A + r*(B+(ScaledHolder.productConstant k : ℝ)*C*D) := by
  let : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
  let : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  let L := ContinuousLinearMap.compL ℝ E E F
  let W := fun x => (fderiv ℝ f (x+d x)-fderiv ℝ f x).comp (fderiv ℝ d x)
  have hW : ScaledHolder.MemScaledHolder S k a r W :=
    ScaledHolder.memScaledHolder_bilinear hc ho.uniqueDiffOn (by positivity) hdiam k L hU hV
  have hWN : ScaledHolder.scaledHolderNorm S k a r W ≤
      (ScaledHolder.productConstant k : ℝ)*C*D := by
    have hh := ScaledHolder.scaledHolderNorm_bilinear_le hc ho.uniqueDiffOn k L hU hV hdiam
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ E E F
    have hn1 := ScaledHolder.scaledHolderNorm_nonneg S k a r
      (fun x => fderiv ℝ f (x+d x)-fderiv ℝ f x)
    have hn2 := ScaledHolder.scaledHolderNorm_nonneg S k a r (fderiv ℝ d)
    have hp : 0 ≤ (ScaledHolder.productConstant k : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ _ := hh
      _ ≤ (ScaledHolder.productConstant k : ℝ)*1*C*D := by gcongr
      _ = _ := by ring
  have hdiff (x) (hx : x ∈ S) :=
    graphTaylorRemainder_variable_hasFDerivAt f d x (hf.contDiffAt (ht.mem_nhds (hb hx)))
      ((hf.differentiableOn (by norm_num) _ (hs x hx)).differentiableAt (ht.mem_nhds (hs x hx)))
      ((hd x hx).differentiableAt (ho.mem_nhds hx))
  have he : EqOn (fderivWithin ℝ (fun z => graphTaylorRemainder f z (d z)) S)
      (fun x => graphTaylorRemainder (fderiv ℝ f) x (d x) + W x) S := by
    intro x hx
    rw [fderivWithin_of_isOpen ho hx]
    exact graphTaylorRemainder_derivative_eq f d x (hf.contDiffAt (ht.mem_nhds (hb hx)))
      ((hf.differentiableOn (by norm_num) _ (hs x hx)).differentiableAt (ht.mem_nhds (hs x hx)))
      ((hd x hx).differentiableAt (ho.mem_nhds hx))
  have hm := hR.add hW ho.uniqueDiffOn
  have hm' := hm.congr he.symm
  have hn' : r * ScaledHolder.scaledHolderNorm S k a r
      (fderivWithin ℝ (fun z => graphTaylorRemainder f z (d z)) S) ≤
        r*(B+(ScaledHolder.productConstant k : ℝ)*C*D) := by
    have heq := congrArg ENNReal.toReal (ScaledHolder.eScaledHolderNorm_congr S k a r he)
    change ScaledHolder.scaledHolderNorm S k a r _ = _ at heq
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      ((ScaledHolder.scaledHolderNorm_add_le ho.uniqueDiffOn hR hW).trans
        (add_le_add hRN hWN)) hr.le
  exact ScaledHolder.scaledHolder_succ_bound ho.uniqueDiffOn ha ha1 hr
    (fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt)
    hA (by positivity) hv hm' hn'

end SteklovLean.Realization.Finite


