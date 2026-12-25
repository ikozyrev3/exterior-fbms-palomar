module

public import SteklovLean.Realization.Finite.FlowGraphPhase

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Metric
open scoped ContDiff
namespace SteklovLean.Realization.Finite
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- The time derivative of a smooth flow is the prescribed vector field
at time zero. -/
theorem flow_initial_time_derivative
    {V : Set Q} (hV : IsOpen V) {η : ℝ} (hη : 0 < η)
    (β : Q × ℝ → Q) (A : Q → Q)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball 0 η))
    (hflow : ∀ q ∈ V, HasDerivAt (fun t => β (q,t)) (A q) 0)
    {q : Q} (hq : q ∈ V) :
    (fderiv ℝ β (q,0)) (0,1) = A q := by
  have hd : DifferentiableAt ℝ β (q,0) :=
    (hβ.contDiffAt ((hV.prod isOpen_ball).mem_nhds
      ⟨hq,mem_ball_self hη⟩)).differentiableAt (by simp)
  have hp : HasDerivAt (fun t : ℝ => (q,t)) (0,1) 0 := by
    exact (hasDerivAt_const (x := (0:ℝ)) q).prodMk (hasDerivAt_id 0)
  exact (hd.hasFDerivAt.comp_hasDerivAt 0 hp).unique (hflow q hq)

/-- The exact position component of a flow has quadratic error in the
original scaled norm, after evaluating at a variable height. -/
theorem flow_position_scaled_quadratic
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {V A : Set (Z × Z)} (hV : IsOpen V) (hA : IsOpen A) (hc : Convex ℝ A)
    (hcomp : IsCompact (closure A)) (hAV : closure A ⊆ V)
    {η : ℝ} (hη : 0 < η) (β : (Z × Z) × ℝ → Z × Z)
    (spray : Z × Z → Z × Z)
    (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball 0 η))
    (hzero : ∀ q ∈ V, β (q,0) = q)
    (hflow : ∀ q ∈ V, HasDerivAt (fun t => β (q,t)) (spray q) 0)
    (k : ℕ) {a B : ℝ} (ha : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S T : Set E} {r ε : ℝ} (q : E → Z × Z) (u : E → ℝ),
      IsOpen S → Convex ℝ S → IsOpen T → S ⊆ T →
      0 < r → r ≤ 1 → ε ≤ 1 → ε < η/4 →
      ScaledHolder.MemScaledHolder T (k+1) a 1 q →
      ScaledHolder.scaledHolderNorm T (k+1) a 1 q ≤ B →
      MapsTo q S A →
      ScaledHolder.MemScaledHolder S (k+1) a r u →
      ScaledHolder.scaledHolderNorm S (k+1) a r u ≤ ε →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r
        (fun x => (β (q x,u x)).1 - (q x).1 - u x • (spray (q x)).1) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r
        (fun x => (β (q x,u x)).1 - (q x).1 - u x • (spray (q x)).1) ≤ C*ε^2 := by
  obtain ⟨C,hC,hest⟩ := flow_graphPhase_quadratic (E := E) (Q := Z × Z) (F := Z × Z) hV hA hc hcomp hAV hη hβ k ha ha1 hB
  refine ⟨C,hC,?_⟩
  intro S T r ε q u hs hsc ht hst hr hr1 he1 heη hq hqN hqA hu huN hd
  obtain ⟨hm,hn⟩ := hest q u hs hsc ht hst hr hr1 he1 hq hqN hqA hu huN heη hd
  let L := ContinuousLinearMap.fst ℝ Z Z
  have heq : EqOn
      (L ∘ (fun x => β (q x,u x) - β (q x,0) - (fderiv ℝ β (q x,0)) (0,u x)))
      (fun x => (β (q x,u x)).1 - (q x).1 - u x • (spray (q x)).1) S := by
    intro x hx
    have hqV := hAV (subset_closure (hqA hx))
    have hvel := flow_initial_time_derivative hV hη β spray hβ hflow hqV
    have hlin : (fderiv ℝ β (q x,0)) (0,u x) = u x • spray (q x) := by
      have he : ((0,u x) : (Z × Z) × ℝ) = u x • (0,1) := by simp
      rw [he, map_smul, hvel]
    change (ContinuousLinearMap.fst ℝ Z Z)
      (β (q x,u x) - β (q x,0) - (fderiv ℝ β (q x,0)) (0,u x)) = _
    rw [hzero _ hqV, hlin, map_sub, map_sub, map_smul]
    rfl
  have hpost := ScaledHolder.memScaledHolder_linear_post hs.uniqueDiffOn L hm
  refine ⟨hpost.congr heq,?_⟩
  have hn' := ScaledHolder.scaledHolderNorm_linear_post_le hs.uniqueDiffOn L hm
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ Z Z
  have he' := congrArg ENNReal.toReal
    (ScaledHolder.eScaledHolderNorm_congr S (k+1) a r heq)
  change ScaledHolder.scaledHolderNorm S (k+1) a r _ = _ at he'
  have heqN : ScaledHolder.scaledHolderNorm S (k+1) a r
      (fun x => (β (q x,u x)).1 - (q x).1 - u x • (spray (q x)).1) =
      ScaledHolder.scaledHolderNorm S (k+1) a r
        (L ∘ (fun x => β (q x,u x) - β (q x,0) - (fderiv ℝ β (q x,0)) (0,u x))) := he'.symm
  rw [heqN]
  exact hn'.trans ((mul_le_mul_of_nonneg_right hL
    (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _)).trans (by simpa only [one_mul] using hn))

end SteklovLean.Realization.Finite


