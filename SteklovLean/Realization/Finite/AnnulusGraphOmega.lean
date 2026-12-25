module

public import SteklovLean.Realization.Finite.AnnulusGraphCompactSource
public import SteklovLean.Realization.Finite.AnnulusGraphSheetHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1200000
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem omega_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E, |Ω x - Ω y| ≤ L * ‖x-y‖ := by
  let w := articleSectionTwoAuxiliaryAmbientOmegaProfile
  have hs : ContDiffOn ℝ 1 w (Icc 0 3) :=
    fun _ _ => (articleSectionTwoAuxiliaryAmbientOmegaProfile_contDiffAt.of_le
      (by simp)).contDiffWithinAt
  obtain ⟨L,hL⟩ := hs.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have he (x : E) : Ω x = w (min ‖x‖ 3) := by
    rcases le_total ‖x‖ 3 with h | h
    · rw [min_eq_left h]; rfl
    · rw [min_eq_right h]
      exact (articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le h).trans
        (articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le le_rfl).symm
  have hm (x : E) : min ‖x‖ 3 ∈ Icc (0:ℝ) 3 :=
    ⟨le_min (norm_nonneg _) (by norm_num),min_le_right _ _⟩
  refine ⟨L,by positivity,fun x y => ?_⟩
  rw [he,he,← Real.dist_eq]
  apply (hL.dist_le_mul _ (hm x) _ (hm y)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.dist_eq]
  apply le_trans _ (abs_norm_sub_norm_le x y)
  rcases le_total ‖x‖ 3 with h | h <;> rcases le_total ‖y‖ 3 with k | k
  · rw [min_eq_left h,min_eq_left k]
  · rw [min_eq_left h,min_eq_right k,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h,min_eq_left k,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h,min_eq_right k,sub_self,abs_zero]; positivity

theorem aux_bounded {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set Plane} {c t θ r : ℝ} {f : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
      MemScaledHolder S 2 a r f → scaledHolderNorm S 2 a r f ≤ r →
      MemScaledHolder S 2 a r (correction (normalPhase c) f) →
      scaledHolderNorm S 2 a r (correction (normalPhase c) f) ≤ 1 →
      MemScaledHolder S 2 a r (auxSheet c f) ∧ scaledHolderNorm S 2 a r (auxSheet c f) ≤ C := by
  obtain ⟨B,_,hB,_,_,hphase⟩ := phase_control 2 ha ha1
  refine ⟨B+(productConstant 2 : ℝ)*B+1,by positivity,?_⟩
  intro S c t θ r f hc hc1 hp ho hv hsub hd hr1 hf hn hm hb
  have hr := hf.2.2.1
  obtain ⟨h,hh,_⟩ := hphase c t θ hc hc1 hp
  have hs := memScaledHolder_subset ho.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hsub h
  have hs' := (scaledHolderNorm_subset_le ho.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hsub h).trans hh
  have hcomp (L : E × E →L[ℝ] E) (hl : ‖L‖ ≤ 1) :
      MemScaledHolder S 2 a r (L ∘ normalPhase c) ∧
      scaledHolderNorm S 2 a r (L ∘ normalPhase c) ≤ B := by
    obtain ⟨h₁,h₂⟩ := phase_components ho hs hs' L hl
    exact ⟨h₁.change_radius hr,(scaledHolderNorm_radius_le h₁ hr le_rfl
      (by simpa using hr1 : r ≤ 1*1)).trans (by simpa using h₂)⟩
  obtain ⟨hp',hp''⟩ := hcomp _ (ContinuousLinearMap.norm_fst_le ..)
  obtain ⟨hv',hv''⟩ := hcomp _ (ContinuousLinearMap.norm_snd_le ..)
  have hg := hf.smul hv ho.uniqueDiffOn (by positivity) hd hv'
  have hg' := scaledHolderNorm_bilinear_le hv ho.uniqueDiffOn 2
    (ContinuousLinearMap.lsmul ℝ ℝ) hf hv' hd
  have hx : MemScaledHolder S 2 a r (sheet c f) := hp'.add hg ho.uniqueDiffOn
  have hx' : scaledHolderNorm S 2 a r (sheet c f) ≤ B+(productConstant 2 : ℝ)*B := by
    apply (scaledHolderNorm_add_le ho.uniqueDiffOn hp' hg).trans
    refine add_le_add hp'' (hg'.trans ?_)
    exact mul_le_mul ((mul_le_of_le_one_right (by positivity) (hn.trans hr1)).trans
      (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.opNorm_lsmul_le))
      hv'' ENNReal.toReal_nonneg (by positivity)
  have he : auxSheet c f = fun x => sheet c f x + correction (normalPhase c) f x := by
    rw [← correction_eq]
    ext1 x
    simp
  rw [he]
  exact ⟨hx.add hm ho.uniqueDiffOn,(scaledHolderNorm_add_le ho.uniqueDiffOn hx hm).trans
    (add_le_add hx' hb)⟩

theorem omega_pair {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S : Set Plane} {c t θ r : ℝ} {f : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
      MemScaledHolder S 2 a r f → scaledHolderNorm S 2 a r f ≤ r →
      MemScaledHolder S 2 a r (correction (normalPhase c) f) →
      scaledHolderNorm S 2 a r (correction (normalPhase c) f) ≤ 1 →
      ∀ x ∈ closure S, ∀ y ∈ closure S, ContinuousAt (auxSheet c f) x →
      ContinuousAt (auxSheet c f) y →
      r^a * |Ω (auxSheet c f x) - Ω (auxSheet c f y)| ≤ K*dist x y^a := by
  obtain ⟨L,hL,h⟩ := omega_lipschitz
  obtain ⟨C,hC,hb⟩ := aux_bounded ha ha1
  refine ⟨L*(2*C),by positivity,?_⟩
  intro S c t θ r f hc hc1 hp ho hv hsub hd hr1 hf hn hm hM x hx y hy h₁ h₂
  obtain ⟨hu,hu'⟩ := hb hc hc1 hp ho hv hsub hd hr1 hf hn hm hM
  have hr := hf.2.2.1
  apply (mul_le_mul_of_nonneg_left (h _ _) (by positivity : 0 ≤ r^a)).trans
  rw [mul_left_comm,mul_assoc L]
  exact mul_le_mul_of_nonneg_left (scaled_value_pair ho hv hd hu hu' hx hy h₁ h₂) hL

theorem weighted_trace_holder {T : Set Plane} {a r B D H K : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (w u v : Plane → ℝ) (hw : ∀ x ∈ T, |w x| ≤ K)
    (hw' : ∀ x ∈ T, ∀ y ∈ T, r^a * |w x-w y| ≤ H*dist x y^a)
    (hv : ∀ x ∈ T, |v x| ≤ B)
    (hu : ENNReal.ofReal (r^a) * eHolderSeminormOn T a u ≤ ENNReal.ofReal D)
    (hd : ENNReal.ofReal (r^a) * eHolderSeminormOn T a (v-u) ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (r^a) * eHolderSeminormOn T a (fun x => w x*v x) ≤
      ENNReal.ofReal (K*(D+B)+H*B) := by
  unfold eHolderSeminormOn
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun x => iSup_le fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases he : x.val = y.val
  · simp only [he,sub_self,norm_zero,zero_div,mul_zero]; positivity
  rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr he) a),Real.norm_eq_abs]
  have hu' := holder_pair (by positivity) hD hu x.2 y.2
  have hd' := holder_pair (by positivity) hB hd x.2 y.2
  simp only [Real.norm_eq_abs,Pi.sub_apply] at hu' hd'
  have hh : r^a * |v x-v y| ≤ (D+B)*dist x.val y.val^a := by
    rw [show v x-v y = u x-u y+(v x-u x-(v y-u y)) by ring,add_mul]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ r^a)).trans
    rw [mul_add]
    exact add_le_add hu' hd'
  rw [show w x*v x-w y*v y = w x*(v x-v y)+(w x-w y)*v y by ring,add_mul]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ r^a)).trans
  rw [mul_add,abs_mul,abs_mul,mul_left_comm,← mul_assoc (r^a),mul_assoc K,
    mul_right_comm H]
  exact add_le_add (mul_le_mul (hw x x.2) hh (by positivity) hK)
    (mul_le_mul (hw' x x.2 y y.2) (hv y y.2) (abs_nonneg _) (by positivity))

theorem aux_source_holder {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {S T : Set Plane} {c t θ r M D : ℝ} {f : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
      MemScaledHolder S 2 a r f → scaledHolderNorm S 2 a r f ≤ r →
      (∀ x ∈ T, ContDiffAt ℝ 2 f x ∧ |f x| ≤ 1/4 ∧
        1/2 ≤ annulusRadius c x.1 ∧ ‖annulusPosition c x.1 x.2‖ ≤ 4) →
      (∀ x ∈ T, ContDiffAt ℝ 2 (correction (normalPhase c) f) x) →
      MemScaledHolder S 2 a r (correction (normalPhase c) f) →
      scaledHolderNorm S 2 a r (correction (normalPhase c) f) ≤ M → M < δ*r → 0 ≤ D →
      let n := fun x : Plane => referenceNormal c f x.1 x.2
      let u := fun x : Plane => r^2 * jetTrace (jet (n x) (sheet c f) x.1 x.2 1)
      (∀ x ∈ T, |u x| ≤ D) →
      ENNReal.ofReal (r^a) * eHolderSeminormOn T a u ≤ ENNReal.ofReal D →
      ENNReal.ofReal (r^a) * eHolderSeminormOn T a
        (fun x => auxSource c f x.1 x.2 r) ≤ ENNReal.ofReal (C*(D+M)) := by
  obtain ⟨δ,L,hδ,hL,h⟩ := sheet_holder_transfer ha ha1
  obtain ⟨η,P,hη,hP,hp'⟩ := sheet_transfer
  obtain ⟨H,hH,hw⟩ := omega_pair ha ha1
  obtain ⟨K,hK,hk⟩ := omega_comparison
  have hK' : 0 ≤ K := by linarith
  let A := 1+L+P
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨min 1 (min δ η), K*(1+A)+H*A, by positivity,by positivity,?_⟩
  intro S T c t θ r M D f hc hc1 hp ho hv hs ht hd hr1 hf hn hg hj hm hb hsmall hD n u hu hu'
  have hr := hf.2.2.1
  have hM := ENNReal.toReal_nonneg.trans hb
  rw [min_mul_of_nonneg _ _ hr.le,min_mul_of_nonneg _ _ hr.le,one_mul] at hsmall
  obtain ⟨hMr,hsmall'⟩ := lt_min_iff.mp hsmall
  obtain ⟨hδ',hη'⟩ := lt_min_iff.mp hsmall'
  let v := fun x : Plane => r^2 * jetTrace (jet (n x) (auxSheet c f) x.1 x.2 1)
  let w := fun x => Ω (auxSheet c f x)
  have hcont (x) (hx : x ∈ T) : ContinuousAt (auxSheet c f) x := by
    obtain ⟨_,_,_,hsheet⟩ := sheet_holder ha ha1
    have hx' := (hsheet hc hc1 hp ho hv hs ht hd hr1 hf hn hg).1 x hx
    have hc' := hj x hx
    rw [← correction_eq] at hc'
    have he := hc'.continuousAt.add hx'.1.continuousAt
    change ContinuousAt (auxSheet c f - sheet c f + sheet c f) x at he
    rwa [sub_add_cancel] at he
  have hω := hw hc hc1 hp ho hv hs hd hr1 hf hn hm (hb.trans (hMr.le.trans hr1))
  have hv' (x) (hx : x ∈ T) : |v x| ≤ A*(D+M) := by
    obtain ⟨hx',hval,hlo,hpos⟩ := hg x hx
    have hh : |v x-u x| ≤ P*M :=
      (hp' hc hc1 hlo hpos ho (ht hx) hr1 hx' (hj x hx) hf hn hval hm hb hη').2.2.2.2.2
    unfold A
    nlinarith [abs_sub_abs_le_abs_sub (v x) (u x),hu x hx]
  have hdiff : ENNReal.ofReal (r^a) * eHolderSeminormOn T a (v-u) ≤
      ENNReal.ofReal (A*(D+M)) := by
    apply (h hc hc1 hp ho hv hs ht hd hr1 hf hn hg hj hm hb hδ'.le).trans
    apply ENNReal.ofReal_le_ofReal
    unfold A
    nlinarith
  have he : (fun x : Plane => auxSource c f x.1 x.2 r) = fun x => w x*v x := by
    funext x
    simp [auxSource,w,v,n,mul_assoc]
  rw [he]
  apply (weighted_trace_holder hr (by positivity) hD hH hK' w u v
    (fun x _ => by rw [abs_of_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _)]; exact (hk _ 0).1)
    (fun x hx y hy => hω x (ht hx) y (ht hy) (hcont x hx) (hcont y hy)) hv' hu' hdiff).trans
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end SteklovLean.Realization.Finite.AnnulusGraph


