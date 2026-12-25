module

public import SteklovLean.Realization.Finite.GraphCoveredInverseNorm
public import SteklovLean.Realization.Finite.ScaledSmoothCoefficient

@[expose] public section

/-! Residual transfer on a covered target ball. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function
open scoped NNReal
namespace SteklovLean.Realization.Finite

/-- The full scaled norm of the residual after the actual inverse change
is uniform on the covered ball. -/
theorem uniform_covered_residual_pullback
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) {a M : ℝ} {q : ℝ≥0} (ha : 0 < a) (ha1 : a < 1)
    (hM : 0 ≤ M) (hq : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E}, IsOpen S → ∀ (d : E → E) (w : E → G) {R r : ℝ},
      0 < R → R ≤ r → Metric.closedBall 0 R ⊆ S →
      ScaledHolder.MemScaledHolder S (k+2) a r d →
      ScaledHolder.scaledHolderNorm S (k+2) a r d ≤ M*r →
      LipschitzOnWith q d S →
      (∀ x ∈ S, ContDiffAt ℝ (k+2) d x) →
      ScaledHolder.MemScaledHolder S (k+1) a r w →
      let U := Metric.ball (d 0) ((1-(q:ℝ))*R)
      let p := invFunOn (fun x => x+d x) S
      ScaledHolder.MemScaledHolder U (k+1) a r (w ∘ p) ∧
        ScaledHolder.scaledHolderNorm U (k+1) a r (w ∘ p) ≤
          C * ScaledHolder.scaledHolderNorm S (k+1) a r w := by
  obtain ⟨A,hA,hab⟩ := uniform_covered_inverse_norm (E := E) (k+1) ha ha1 hM hq
  let L := max 1 (((((k+1:ℕ):ℝ)+1)+(2:ℝ)^(1-a))*A)
  have hL : 1 ≤ L := le_max_left _ _
  let C := ScaledHolder.compositionConstant a (k+1) L L
  have hC : 0 ≤ C := zero_le_one.trans
    (ScaledHolder.compositionConstant_ge_one a (k+1) (zero_le_one.trans hL) (zero_le_one.trans hL))
  refine ⟨C,hC,?_⟩
  intro S hs d w R r hR hRr hsub hd hdN hl hdiff hw
  let U := Metric.ball (d 0) ((1-(q:ℝ))*R)
  let p := invFunOn (fun x => x+d x) S
  have hr : 0 < r := hR.trans_le hRr
  have hsubU : U ⊆ (fun x => x+d x) '' S := by
    have hh := displacement_target_ball d (0:E) hR hq (hl.mono hsub)
    simpa only [zero_add] using hh.trans (image_mono hsub)
  have hm : MapsTo p U S := fun y hy => invFunOn_mem (hsubU hy)
  obtain ⟨hp,hpN⟩ := hab hs hR hRr hsub hd hdN hl hdiff
  have hpN' : ScaledHolder.scaledHolderNorm U (k+1) a r p ≤ L*r := by
    have hh := mul_le_mul_of_nonneg_right
      (le_max_right 1 (((((k+1:ℕ):ℝ)+1)+(2:ℝ)^(1-a))*A)) hr.le
    change ScaledHolder.scaledHolderNorm U (k+1) a r p ≤ _ at hpN
    exact hpN.trans (by dsimp [L]; nlinarith only [hh])
  have hdU : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2*r := by
    intro x hx y hy
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_ball.mp hy
    have ht := dist_triangle x (d 0) y
    rw [dist_comm (d 0) y] at ht
    have hq0 := q.coe_nonneg
    nlinarith
  have hU : IsOpen U := Metric.isOpen_ball
  have hc : Convex ℝ U := convex_ball _ _
  have hcomp := ScaledHolder.memScaledHolder_comp_positive_order hc hU.uniqueDiffOn
    hs.uniqueDiffOn (by linarith : 0 < 2*r) hdU (by omega : 1 ≤ k+1) hw hp hm
  have hn := ScaledHolder.scaledHolderNorm_comp_positive_order_le hc hU.uniqueDiffOn
    hs.uniqueDiffOn (by omega : 1 ≤ k+1) hw hp hm hdU
  have hz' : 0 ≤ ScaledHolder.scaledHolderNorm U (k+1) a r p / r :=
    div_nonneg (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _) hr.le
  have hl' : ScaledHolder.scaledHolderNorm U (k+1) a r p / r ≤ L :=
    (div_le_iff₀ hr).mpr hpN'
  have hmono := (ScaledHolder.compositionConstant_mono_lipschitz ha.le (k+1) hz' hz' hl').trans
    (compositionConstant_mono_size ha.le (k+1) hz' hl' (zero_le_one.trans hL))
  exact ⟨hcomp,hn.trans (mul_le_mul_of_nonneg_right hmono
    (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _))⟩

end SteklovLean.Realization.Finite


