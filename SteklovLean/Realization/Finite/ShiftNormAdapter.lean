module

public import SteklovLean.Realization.Finite.ShiftInduction

@[expose] public section

/-! Derive the shift induction inputs from a single original norm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set
open scoped NNReal
namespace SteklovLean.Realization.Finite

/-- A small displacement in the original scaled norm supplies all the
source bounds needed by the variable-shift estimate. -/
theorem scaled_shift_data
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hc : Convex ℝ S) (ho : IsOpen S)
    {d : E → E} {k : ℕ} {a r η I : ℝ}
    (hd : ScaledHolder.MemScaledHolder S (k+1) a r d)
    (hn : ScaledHolder.scaledHolderNorm S (k+1) a r d ≤ η*r)
    (hη : 0 ≤ η) (_hI : 0 ≤ I)
    (hi : ScaledHolder.MemScaledHolder S (k+1) a r (id : E → E))
    (hiN : ScaledHolder.scaledHolderNorm S (k+1) a r (id : E → E) ≤ I*r)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) :
    DifferentiableOn ℝ d S ∧
    (∀ x ∈ S, ‖d x‖ ≤ η*r) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖d x-d y‖ ≤ η*‖x-y‖) ∧
    (∀ j ≤ k, ScaledHolder.MemScaledHolder S j a r (fun x => x+d x) ∧
      ScaledHolder.scaledHolderNorm S j a r (fun x => x+d x) ≤ (3*(I+η))*r) ∧
    LipschitzOnWith (⟨1+η, by positivity⟩ : ℝ≥0) (fun x => x+d x) S ∧
    (∀ j ≤ k, ScaledHolder.MemScaledHolder S j a r (fderiv ℝ d) ∧
      ScaledHolder.scaledHolderNorm S j a r (fderiv ℝ d) ≤ 3*η) := by
  have hr := hd.2.2.1
  have hdif := hd.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
  have hv (x) (hx : x ∈ S) : ‖d x‖ ≤ η*r := by
    have h := ENNReal.toReal_mono hd.2.2.2.2.ne
      ((ScaledHolder.ofReal_norm_le_eSupNormOn S d x hx).trans
        (ScaledHolder.eSupNormOn_le_eScaledHolderNorm S (k+1) a r d))
    exact (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ScaledHolder.scaledHolderNorm]
      using h : ‖d x‖ ≤ ScaledHolder.scaledHolderNorm S (k+1) a r d) |>.trans hn
  have hdd (x) (hx : x ∈ S) : ‖fderiv ℝ d x‖ ≤ η := by
    have h := scaled_field_fderiv_bound ho hd hn x hx
    exact h.trans_eq (by field_simp)
  have hl (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ‖d x-d y‖ ≤ η*‖x-y‖ :=
    hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hdif z hz).differentiableAt (ho.mem_nhds hz)) hdd hy hx
  have hdi := (scaled_field_derivative_norm ho hd hn)
  have hdiN : ScaledHolder.scaledHolderNorm S k a r (fderiv ℝ d) ≤ η := by
    simpa only [mul_div_cancel_right₀ _ hr.ne'] using hdi.2
  have hgd : ScaledHolder.MemScaledHolder S (k+1) a r (fun x => x+d x) :=
    hi.add hd ho.uniqueDiffOn
  have hgdN : ScaledHolder.scaledHolderNorm S (k+1) a r (fun x => x+d x) ≤ (I+η)*r := by
    calc
      _ ≤ ScaledHolder.scaledHolderNorm S (k+1) a r id +
          ScaledHolder.scaledHolderNorm S (k+1) a r d :=
        ScaledHolder.scaledHolderNorm_add_le ho.uniqueDiffOn hi hd
      _ ≤ _ := by linarith
  have hgl : LipschitzOnWith (⟨1+η, by positivity⟩ : ℝ≥0) (fun x => x+d x) S := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change dist (x+d x) (y+d y) ≤ (1+η)*dist x y
    rw [dist_eq_norm,dist_eq_norm]
    calc
      _ = ‖(x-y)+(d x-d y)‖ := by congr 1; abel
      _ ≤ ‖x-y‖+‖d x-d y‖ := norm_add_le _ _
      _ ≤ _ := by linarith [hl x hx y hy]
  refine ⟨hdif,hv,hl,?_,hgl,?_⟩
  · intro j hj
    obtain ⟨hm,hn'⟩ := scaledHolder_open_lower hc ho hgd (le_trans hj (Nat.le_succ _)) hdiam
    exact ⟨hm,hn'.trans (by nlinarith [mul_le_mul_of_nonneg_left hgdN (by norm_num : (0:ℝ) ≤ 3)])⟩
  · intro j hj
    obtain ⟨hm,hn'⟩ := scaledHolder_open_lower hc ho hdi.1 hj hdiam
    exact ⟨hm,hn'.trans (by linarith)⟩

end SteklovLean.Realization.Finite


