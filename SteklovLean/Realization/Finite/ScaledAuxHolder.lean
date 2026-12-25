module

public import SteklovLean.Realization.Finite.AnnulusGraphOmega
public import SteklovLean.Realization.Finite.ScaledTraceScalars

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1500000

theorem scaled_aux_holder {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ρ ε C : ℝ, 0 < ρ ∧ 0 < ε ∧ 0 ≤ C ∧ ∀ {S T : Set Plane} {c t θ M a r : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ Metric.ball (t,θ) ρ → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → 0 < r → r ≤ 1 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, JacobiAt c u x ∧ Real.artanh c ≤ x.1) → 1 ≤ M → |a| ≤ r^2 → |a| * M ≤ r → |a| * M < ε →
      ENNReal.ofReal (r^α) * eHolderSeminormOn T α
        (fun x => auxSource c (a • u) x.1 x.2 r) ≤ ENNReal.ofReal (C*a^2*M^3) := by
  obtain ⟨L,hL,he⟩ := scaled_euclidean_holder ha ha1
  obtain ⟨ρ,η,P,hρ,hη,hP,hc'⟩ := annulus_correction 1 ha ha1
  obtain ⟨δ,K,hδ,hK,haux⟩ := aux_source_holder ha ha1
  obtain ⟨ζ,hζ,hgerm⟩ := correction_germ
  refine ⟨min ρ 1,min η (min (min ζ (1/4)) (δ/(P+1))),K*(L+P),
    by positivity,by positivity,by positivity,?_⟩
  intro S T c t θ M a r u hc hc1 ht hp ho hv hs hT hd hr hr1 hu hn hg hM ha2 hm hsmall
  obtain ⟨hη',h₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨h₃,hδ'⟩ := lt_min_iff.mp h₂
  obtain ⟨hζ',hval⟩ := lt_min_iff.mp h₃
  have hs1 := hs.trans (Metric.ball_subset_ball (min_le_right _ _))
  have hsρ := hs.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hMp : 0 < M := by linarith
  have hj := he hc hc1 hp ho hv hs1 hT hd hr1 hM ha2 hm hval.le hu hn (fun x hx => (hg x hx).1)
  let f := a • u
  have hsc : ENNReal.ofReal (r^α) * eHolderSeminormOn T α
      (fun x => r^2 * euclideanTrace c f x) ≤ ENNReal.ofReal (L*a^2*M^3) := by
    unfold eHolderSeminormOn
    simp only [ENNReal.mul_iSup]
    refine iSup_le fun x => iSup_le fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases heq : x.val = y.val
    · simp only [heq,sub_self,norm_zero,zero_div,mul_zero]; positivity
    rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr heq) α),Real.norm_eq_abs]
    exact hj.2 x x.2 y y.2
  have hf := hu.const_smul ho.uniqueDiffOn a
  have hn' : scaledHolderNorm S 2 α r f ≤ |a| * M := by
    unfold f
    rw [scaledHolderNorm_smul S ho.uniqueDiffOn hu,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  obtain ⟨_,hcor,hb⟩ := hc' c t θ hc hc1 ht hp f ho hv hsρ hr hr1 hη' hf hn' hd
  have hsm : P*(|a| * M)^2 < δ*r := by
    have hi : P*(|a| * M) < δ := by
      have hh := (lt_div_iff₀ (by positivity : 0 < P+1)).mp hδ'
      nlinarith [show 0 ≤ |a| * M by positivity]
    rw [sq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ P*(|a| * M))).trans_lt
      (mul_lt_mul_of_pos_right hi hr)
  have hff (x) (hx : x ∈ T) : ContDiffAt ℝ 2 f x := (hg x hx).1.1.const_smul a
  have hfv (x) (hx : x ∈ T) : |f x| ≤ |a| * M := by
    have hh := (closed_jet_bound ho hf (show 0 ≤ 2 by decide) (hT hx) (hff x hx)).trans hn'
    simpa [f,norm_iteratedFDeriv_zero] using hh
  have hbnd : K*(L*a^2*M^3+P*(|a| * M)^2) ≤ K*(L+P)*a^2*M^3 := by
    rw [mul_pow,sq_abs]
    have hi := mul_le_mul_of_nonneg_left (show M^2 ≤ M^3 by nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg M)]) (by positivity : 0 ≤ K*P*a^2)
    linarith
  apply le_trans _ (ENNReal.ofReal_le_ofReal hbnd)
  exact haux hc hc1 hp ho hv hs1 hT hd hr1 hf (hn'.trans hm)
    (fun x hx => ⟨hff x hx,(hfv x hx).trans hval.le,(hg x hx).1.2.1,(hg x hx).1.2.2.1⟩)
    (fun x hx => (hgerm hc hc1 (hg x hx).2 (hg x hx).1.2.2.1 (hff x hx)
      ((hfv x hx).trans_lt hζ')).1) hcor hb hsm (by positivity) hj.1 hsc


