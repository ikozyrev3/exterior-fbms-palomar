module

public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

/-! Norms of constant and identity fields on bounded open patches. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set
open scoped ENNReal
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem scaledHolder_const_bound
    (S : Set E) (hs : UniqueDiffOn ℝ S) (k : ℕ) {a r : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (c : F) :
    MemScaledHolder S k a r (fun _ => c) ∧
      scaledHolderNorm S k a r (fun _ => c) ≤ ‖c‖ := by
  induction k with
  | zero =>
    apply And.intro
    · refine ⟨ha,ha1,hr,contDiffOn_const,?_⟩
      rw [eScaledHolderNorm_zero_order]
      have hh : eHolderSeminormOn S a (fun _ => c) = 0 := by
        simp [eHolderSeminormOn]
      rw [hh, mul_zero, add_zero]
      exact lt_of_le_of_lt (show eSupNormOn S (fun _ => c) ≤ ENNReal.ofReal ‖c‖ from
        iSup_le (fun _ => le_rfl)) ENNReal.ofReal_lt_top
    · unfold scaledHolderNorm
      rw [eScaledHolderNorm_zero_order]
      have hh : eHolderSeminormOn S a (fun _ => c) = 0 := by
        simp [eHolderSeminormOn]
      rw [hh,mul_zero,add_zero]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (show eSupNormOn S (fun _ => c) ≤ ENNReal.ofReal ‖c‖ from
          iSup_le (fun _ => le_rfl))).trans_eq (ENNReal.toReal_ofReal (norm_nonneg _))
  | succ k ih =>
    have he : EqOn (fderivWithin ℝ (fun _ : E => c) S) 0 S := by
      intro x hx
      simp
    have hzero := memScaledHolder_zero S hs k ha ha1 hr (F := F)
    have hz : MemScaledHolder S k a r (0 : E → E →L[ℝ] F) :=
      memScaledHolder_zero S hs k ha ha1 hr
    have hm := hz.congr he.symm
    have hn : scaledHolderNorm S k a r (fderivWithin ℝ (fun _ : E => c) S) = 0 := by
      unfold scaledHolderNorm
      rw [eScaledHolderNorm_congr S k a r he, eScaledHolderNorm_zero S hs]
      rfl
    obtain ⟨hm',hb⟩ := scaledHolder_succ_bound hs ha ha1 hr
      (show DifferentiableOn ℝ (fun _ : E => c) S from differentiableOn_const c)
      (norm_nonneg c) (show 0 ≤ (0:ℝ) from le_rfl)
      (fun x hx => le_rfl) hm (by rw [hn,mul_zero])
    exact ⟨hm',by simpa only [add_zero] using hb⟩

/-- The actual identity on a bounded patch has scaled norm at most
its value bound plus the physical radius. -/
theorem scaledHolder_id_bound
    {S : Set E} (hs : IsOpen S) (k : ℕ) {a r M : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r) (hM : 0 ≤ M)
    (hb : ∀ x ∈ S, ‖x‖ ≤ M) :
    MemScaledHolder S k a r (id : E → E) ∧
      scaledHolderNorm S k a r (id : E → E) ≤ M + (if k = 0 then r^a*(2*M)^(1-a) else r) := by
  induction k with
  | zero =>
    have hh (x y : E) (hx : x ∈ S) (hy : y ∈ S) :
        ‖id x-id y‖ ≤ ‖x-y‖ := le_rfl
    -- No diameter bound is needed for the higher induction. For k=0
    -- the Holder estimate uses the bounded value and the Lipschitz bound.
    have hH : eHolderSeminormOn S a (id : E → E) ≤ ENNReal.ofReal ((2*M)^(1-a)) := by
      apply iSup_le
      intro x
      apply iSup_le
      intro y
      apply ENNReal.ofReal_le_ofReal
      by_cases he : (x:E) = y
      · have he' : x = y := Subtype.ext he
        subst y
        simp only [sub_self,norm_zero,zero_div]
        positivity
      have hp := dist_pos.mpr he
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hp a)).2
      have hd : dist (x:E) y ≤ 2*M := by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hb x x.property,hb y y.property])
      calc
        _ = dist (x:E) y := by simp only [id_eq,dist_eq_norm]
        _ = dist (x:E) y ^ (1-a) * dist (x:E) y ^ a := by
          rw [← Real.rpow_add hp]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hd (by linarith))
          (Real.rpow_nonneg hp.le _)
    -- The zero-order norm includes a Hölder term, so its bound uses
    -- the diameter rather than a derivative.
    have hsup : eSupNormOn S (id : E → E) ≤ ENNReal.ofReal M :=
      iSup_le (fun x => ENNReal.ofReal_le_ofReal (hb x x.property))
    have heq : eScaledHolderNorm S 0 a r (id : E → E) =
        eSupNormOn S id + ENNReal.ofReal (r^a) * eHolderSeminormOn S a id :=
      eScaledHolderNorm_zero_order S a r id
    have hf : eScaledHolderNorm S 0 a r (id : E → E) ≤
        ENNReal.ofReal (M+r^a*(2*M)^(1-a)) := by
      rw [heq, ENNReal.ofReal_add hM (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ r^a)]
      exact add_le_add hsup (mul_le_mul' le_rfl hH)
    have hm : MemScaledHolder S 0 a r (id : E → E) :=
      ⟨ha,ha1,hr,contDiffOn_id, hf.trans_lt ENNReal.ofReal_lt_top⟩
    exact ⟨hm, by simpa only [Nat.zero_eq,ite_true,scaledHolderNorm,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ M+r^a*(2*M)^(1-a))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hf⟩
  | succ k ih =>
    have he : EqOn (fderivWithin ℝ (id : E → E) S)
        (fun _ => ContinuousLinearMap.id ℝ E) S := by
      intro x hx
      exact fderivWithin_id (hs.uniqueDiffOn x hx)
    have hc := scaledHolder_const_bound S hs.uniqueDiffOn k ha ha1 hr (ContinuousLinearMap.id ℝ E)
    have hm := hc.1.congr he.symm
    have hn : scaledHolderNorm S k a r (fderivWithin ℝ (id : E → E) S) ≤ 1 := by
      have hh : scaledHolderNorm S k a r (fderivWithin ℝ (id : E → E) S) =
          scaledHolderNorm S k a r (fun _ => ContinuousLinearMap.id ℝ E) :=
        congrArg ENNReal.toReal (eScaledHolderNorm_congr S k a r he)
      rw [hh]
      exact hc.2.trans ContinuousLinearMap.norm_id_le
    obtain ⟨hm',hb'⟩ := scaledHolder_succ_bound hs.uniqueDiffOn ha ha1 hr
      (differentiableOn_id : DifferentiableOn ℝ (id : E → E) S) hM
      (show 0 ≤ r from hr.le) hb hm
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn hr.le)
    exact ⟨hm',by simpa only [Nat.succ_ne_zero,ite_false] using hb'⟩

end SteklovLean.Realization.Finite.ScaledHolder


