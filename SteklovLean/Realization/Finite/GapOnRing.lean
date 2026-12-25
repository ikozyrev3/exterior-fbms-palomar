module

public import SteklovLean.Realization.Finite.ArticleFullGapLower
public import SteklovLean.Realization.Finite.ArticleHalfGapLower
public import SteklovLean.Realization.Finite.BridgeForceGraph
public import SteklovLean.Realization.Finite.BridgeInterpolation
public import SteklovLean.Realization.Finite.RingGluing

@[expose] public section

/-!
# The half gaps on the matching ring

The expansions of the half gap at the actual centres (`halfGapEstimate`, `fullGapEstimate`) are stated on
the dyadic rings `r ≤ |x| ≤ 2r`, `√t ≤ r ≤ 2√t`. Here they are combined on the ring
`√t ≤ |x| ≤ 4√t`, in the form used by `inner_annulus`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale

/-- Passing from `ℝ × ℝ` with the maximum norm to `ℂ` costs only a factor depending on the order. -/
theorem pull_norm {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {k : ℕ} {a r A : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemScaledHolder S k a r f) (hn : scaledHolderNorm S k a r f ≤ A) :
    MemScaledHolder {z : ℂ | (z.re,z.im) ∈ S} k a r (pull f) ∧
    scaledHolderNorm {z : ℂ | (z.re,z.im) ∈ S} k a r (pull f) ≤ (k+3)*A := by
  let L := Complex.equivRealProdCLM
  let L' : ℂ →L[ℝ] ℝ × ℝ := L
  have e : {z : ℂ | (z.re,z.im) ∈ S} = L ⁻¹' S := rfl
  have ef : pull f = f ∘ L := rfl
  have nL (z : ℂ) : ‖L z‖ ≤ ‖z‖ := by
    change ‖(z.re,z.im)‖ ≤ _
    rw [Prod.norm_def]
    exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  have hL : ‖L'‖ ≤ 1 := L'.opNorm_le_bound zero_le_one fun z => by rw [one_mul]; exact nL z
  have hA : 0 ≤ A := (scaledHolderNorm_nonneg _ _ _ _ _).trans hn
  have jet (j : ℕ) (x : ℂ) (hx : L x ∈ S) : iteratedFDerivWithin ℝ j (f ∘ L) (L ⁻¹' S) x =
      (iteratedFDerivWithin ℝ j f S (L x)).compContinuousLinearMap fun _ => L' :=
    L.iteratedFDerivWithin_comp_right f hS hx j
  have size {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ) :
      ‖T.compContinuousLinearMap fun _ => L'‖ ≤ ‖T‖ := by
    refine (T.norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) hL
  rw [e,ef]
  refine norm_of_pointwise hf.1 hf.2.1 hf.2.2.1 hA
    (hf.2.2.2.1.comp L.contDiff.contDiffOn fun _ h => h) (fun j hj x hx => ?_) fun x hx y hy => ?_
  · rw [jet j x hx]
    exact (mul_le_mul_of_nonneg_left (size _) (pow_nonneg hf.2.2.1.le j)).trans
      ((jet_le hf hj hx).trans hn)
  · rw [jet k x hx,jet k y hy]
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self,norm_zero,zero_div,mul_zero]; positivity
    have d₀ : 0 < dist (L x) (L y) := dist_pos.mpr fun h => hxy (L.injective h)
    have d₁ : dist (L x) (L y) ≤ dist x y := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact nL _
    have s := size (iteratedFDerivWithin ℝ k f S (L x)-iteratedFDerivWithin ℝ k f S (L y))
    have s' : ‖(iteratedFDerivWithin ℝ k f S (L x)).compContinuousLinearMap (fun _ => L')-
        (iteratedFDerivWithin ℝ k f S (L y)).compContinuousLinearMap (fun _ => L')‖ ≤
        ‖iteratedFDerivWithin ℝ k f S (L x)-iteratedFDerivWithin ℝ k f S (L y)‖ := s
    have q := div_le_div₀ (norm_nonneg _) s' (Real.rpow_pos_of_pos d₀ a)
      (Real.rpow_le_rpow d₀.le d₁ hf.1.le)
    refine (mul_le_mul_of_nonneg_left q (Real.rpow_nonneg hf.2.2.1.le _)).trans ?_
    exact ((holder_le hf hx hy).trans hn).trans (by linarith)

/-- **The half gap at a half centre** on the whole matching ring. -/
theorem half_gap_ring {K t a c α : ℝ} {v : ℂ → ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hp : 0 < a)
    (ha : 0 < α) (ha1 : α < 1) (h : halfGapEstimate K t a c α v) :
    let Q := fun x : ℂ => v x-(articleCatenoidLogTail a ‖x‖+sphericalTail true a x+(0*x.re+c*x.im))
    MemScaledHolder (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t) Q ∧
    scaledHolderNorm (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t) Q ≤
      28*K*(a*|Real.log t|^2*t) := by
  intro Q
  have hs := Real.sqrt_pos.mpr ht
  have eQ : Q = fun z => v z-articleHalfGapPrincipal a c z := by
    ext z
    simp only [Q,articleHalfGapPrincipal,sphericalTail,ite_true,articleBridgeHalfTailCorrection]
    ring
  have g := glue_ring true (k := 4) (u := Q) ha ha1 hs
    (show 0 ≤ K*a*|Real.log t|^2*(4*t) by positivity) fun r hr => by
      rw [eQ]
      refine ⟨(h r hr).1,(h r hr).2.trans ?_⟩
      have : r^2 ≤ 4*t := by
        have := pow_le_pow_left₀ (hs.le.trans hr.1) hr.2 2
        rwa [mul_pow,Real.sq_sqrt ht.le,show (2:ℝ)^2 = 4 by norm_num] at this
      exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨g.1,g.2.trans (le_of_eq ?_)⟩
  push_cast; ring

/-- **The half gap at a full centre** on the whole matching ring. -/
theorem full_gap_ring {K t a b c α : ℝ} {v : ℝ × ℝ → ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hp : 0 < a)
    (ha : 0 < α) (ha1 : α < 1) (h : fullGapEstimate K t a b c α v) :
    let Q := fun x : ℂ => pull v x-(articleCatenoidLogTail a ‖x‖+sphericalTail false a x+
      (b*x.re+c*x.im))
    MemScaledHolder (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t) Q ∧
    scaledHolderNorm (matchingRing false (Real.sqrt t)) 4 α (Real.sqrt t) Q ≤
      196*K*(a*|Real.log t|^2*t) := by
  intro Q
  have hs := Real.sqrt_pos.mpr ht
  have rad (z : ℂ) : physicalRadiusFlatDisplacement (z.re,z.im) = ‖z‖ := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp [physicalRadiusFlatDisplacement,sq]
  have eQ : Q = pull fun z => v z-fullGapPrincipal a b c z := by
    ext z
    simp only [Q,pull,fullGapPrincipal,rad,sphericalTail,Bool.false_eq_true,ite_false,add_zero]
  have eS (r : ℝ) : {z : ℂ | (z.re,z.im) ∈ tangentRing r} = dyadicRing false r := by
    ext z
    change r ≤ physicalRadiusFlatDisplacement _ ∧ physicalRadiusFlatDisplacement _ ≤ 2*r ↔ _
    rw [rad,mem_dyadicRing]
    simp
  have g := glue_ring false (k := 4) (u := Q) ha ha1 hs
    (show 0 ≤ (((4:ℕ):ℝ)+3)*(K*a*|Real.log t|^2*(4*t)) by positivity) fun r hr => by
      have hr0 := hs.trans_le hr.1
      have := pull_norm (tangentRing_uniqueDiffOn hr0) (h r hr).1 ((h r hr).2.trans
        (show K*a*|Real.log t|^2*r^2 ≤ K*a*|Real.log t|^2*(4*t) from
          mul_le_mul_of_nonneg_left (by
            have := pow_le_pow_left₀ hr0.le hr.2 2
            rwa [mul_pow,Real.sq_sqrt ht.le,show (2:ℝ)^2 = 4 by norm_num] at this)
            (by positivity)))
      rw [eS,← eQ] at this
      exact this
  refine ⟨g.1,g.2.trans (le_of_eq ?_)⟩
  push_cast; ring

end SteklovLean.Realization.Finite.BridgeTail
