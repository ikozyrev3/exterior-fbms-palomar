module

public import SteklovLean.Realization.Finite.FlowTimeFactorPatch
public import SteklovLean.Realization.Finite.ScaledHolderOpenRestriction
public import SteklovLean.Realization.Finite.ScaledHolderPair

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Metric
open scoped ContDiff ENNReal
namespace SteklovLean.Realization.Finite
variable {E Q F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The actual phase-time parameter map made from a smooth phase field
and a small scalar field has uniformly bounded original scaled norm. -/
theorem flow_graphPhase_scaled
    {S T : Set E} (hs : IsOpen S) (ht : IsOpen T) (hst : S ⊆ T)
    {a r B ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (he1 : ε ≤ 1) {k : ℕ}
    (q : E → Q) (u : E → ℝ)
    (hq : ScaledHolder.MemScaledHolder T k a 1 q)
    (hB : ScaledHolder.scaledHolderNorm T k a 1 q ≤ B)
    (hu : ScaledHolder.MemScaledHolder S k a r u)
    (huN : ScaledHolder.scaledHolderNorm S k a r u ≤ ε) :
    ScaledHolder.MemScaledHolder S k a r (fun x => (q x,u x)) ∧
      ScaledHolder.scaledHolderNorm S k a r (fun x => (q x,u x)) ≤ B+1 := by
  have hq' := ScaledHolder.memScaledHolder_scale_le_one
    (ScaledHolder.memScaledHolder_open_restrict hs ht hst hq) hr hr1
  have hqN := (ScaledHolder.scaledHolderNorm_scale_le_one
    (ScaledHolder.memScaledHolder_open_restrict hs ht hst hq) hr hr1).trans
    ((ScaledHolder.scaledHolderNorm_open_restrict_le hs ht hst hq).trans hB)
  obtain ⟨hm,hn⟩ := ScaledHolder.scaledHolder_pair hs.uniqueDiffOn hq' hu
  exact ⟨hm,hn.trans (add_le_add hqN (huN.trans he1))⟩

/-- Application of the quadratic flow estimate to a phase field and its
actual variable height, on an arbitrary smaller open patch. -/
theorem flow_graphPhase_quadratic
    {V A : Set Q} (hV : IsOpen V) (hA : IsOpen A) (hc : Convex ℝ A)
    (hcomp : IsCompact (closure A)) (hAV : closure A ⊆ V)
    {η : ℝ} (hη : 0 < η) {f : Q × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (V ×ˢ ball 0 η)) (k : ℕ) {a B : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S T : Set E} {r ε : ℝ} (q : E → Q) (u : E → ℝ),
      IsOpen S → Convex ℝ S → IsOpen T → S ⊆ T →
      0 < r → r ≤ 1 → ε ≤ 1 →
      ScaledHolder.MemScaledHolder T (k+1) a 1 q →
      ScaledHolder.scaledHolderNorm T (k+1) a 1 q ≤ B →
      MapsTo q S A →
      ScaledHolder.MemScaledHolder S (k+1) a r u →
      ScaledHolder.scaledHolderNorm S (k+1) a r u ≤ ε →
      ε < η/4 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r
        (fun x => f (q x,u x) - f (q x,0) - (fderiv ℝ f (q x,0)) (0,u x)) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r
        (fun x => f (q x,u x) - f (q x,0) - (fderiv ℝ f (q x,0)) (0,u x)) ≤ C*ε^2 := by
  obtain ⟨C,hC,hest⟩ := flow_variableTime_scaled_quadratic hV hA hc hcomp hAV hη hf
    k ha ha1 (by linarith : 0 ≤ B+1)
  refine ⟨C,hC,?_⟩
  intro S T r ε q u hs hsc ht hst hr hr1 he1 hq hqN hqA hu huN heη hd
  obtain ⟨hp,hpN⟩ := flow_graphPhase_scaled hs ht hst hr hr1 he1 q u hq hqN hu huN
  have hpA : MapsTo (fun x => (q x,u x)) S (A ×ˢ ball 0 (η/4)) := by
    intro x hx
    refine ⟨hqA hx,?_⟩
    have hh := ENNReal.toReal_mono hu.2.2.2.2.ne
      ((ScaledHolder.ofReal_norm_le_eSupNormOn S u x hx).trans
        (ScaledHolder.eSupNormOn_le_eScaledHolderNorm S (k+1) a r u))
    have hh' : |u x| ≤ ε := (by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _),
        ScaledHolder.scaledHolderNorm] using hh : |u x| ≤
          ScaledHolder.scaledHolderNorm S (k+1) a r u) |>.trans huN
    simpa only [mem_ball, Real.dist_eq, sub_zero] using hh'.trans_lt heη
  exact hest (fun x => (q x,u x)) u hsc hs hr hr1 hp hpN hpA
    (fun _ _ => rfl) hu huN hd

end SteklovLean.Realization.Finite


