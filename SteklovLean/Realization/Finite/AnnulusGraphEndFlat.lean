module

public import SteklovLean.Realization.Finite.AnnulusGraphCompactSource
public import SteklovLean.Realization.Finite.AnnulusGraphEndWeight

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
open Metric ScaledHolder
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

theorem relative_flat {p v : E} {h : ℝ} (hp : 3 + 2*|h| * ‖v‖ < ‖p‖) :
    endpoint ((p,v),h) = p+h • v ∧
    (∀ q, ExpEndpoint p v h q ↔ p+h • v = q) ∧
    articleSectionTwoAuxiliaryAmbientOmega (p+h • v) = 1 := by
  have hh (s : ℝ) (hs : s ∈ Ioo (-2:ℝ) 2) : 3 < ‖p+(h*s) • v‖ := by
    have ht := norm_sub_le (p+(h*s) • v) ((h*s) • v)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_mul] at ht
    have hl := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le (abs_nonneg h)) (norm_nonneg v)
    linarith
  have hd (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
      (phase p v (h*t)).1 ≠ 0 ∧ HasDerivAt (phase p v)
        (articleSectionTwoAuxiliaryAmbientGeodesicSpray (phase p v (h*t))) (h*t) := by
    refine ⟨norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 3) (hh t ht)),?_⟩
    rw [show phase p v (h*t) = (p+(h*t) • v,v) from rfl,
      articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_flat_of_three_lt _ _ (hh t ht)]
    have H : HasDerivAt (fun s : ℝ => p+s • v) v (h*t) := by
      simpa using ((hasDerivAt_id (h*t)).smul_const v).const_add p
    exact H.prodMk (hasDerivAt_const (h*t) v)
  obtain ⟨he,hq⟩ := flow_endpoint (z := ((p,v),h)) (g := phase p v) (by simp [phase]) hd
  refine ⟨he,fun q => (hq q).trans (by rw [he]; rfl),?_⟩
  apply articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le
  simpa using (hh 1 (by norm_num)).le

theorem relative_flat_source {c : ℝ} {f : Plane → ℝ} {x : Plane}
    (hf : ContinuousAt f x) (hp : 3+2*|f x| < ‖annulusPosition c x.1 x.2‖) :
    (∀ q, ExpEndpoint (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2) (f x) q ↔
      sheet c f x = q) ∧ auxSheet c f =ᶠ[𝓝 x] sheet c f ∧
    auxSource c f x.1 x.2 (annulusRadius c x.1) =
      annulusRadius c x.1^2 * euclideanTrace c f x := by
  let Q := normalPhase c
  have hn : ‖(Q x).2‖ = 1 := by
    have h := annulusNormal_unit x.1 x.2
    rw [real_inner_self_eq_norm_sq] at h
    change ‖annulusNormal x.1 x.2‖ = 1
    nlinarith [norm_nonneg (annulusNormal x.1 x.2)]
  have hc : ContinuousAt Q x := (global_phase_smooth c x).continuousAt
  have h0 : 3+2*|f x| * ‖(Q x).2‖ < ‖(Q x).1‖ := by rw [hn,mul_one]; exact hp
  have he : auxSheet c f =ᶠ[𝓝 x] sheet c f := by
    filter_upwards [continuousAt_const.add ((continuousAt_const.mul hf.abs).mul hc.snd.norm)
      |>.eventually_lt hc.fst.norm h0] with y hy
    exact (relative_flat hy).1
  refine ⟨(relative_flat h0).2.1,he,?_⟩
  have ht := he.comp_tendsto (show Tendsto (fun t => (t,x.2)) (𝓝 x.1) (𝓝 x) from
    (continuousAt_id.prodMk_nhds continuousAt_const))
  have ha := he.comp_tendsto (show Tendsto (fun s => (x.1,s)) (𝓝 x.2) (𝓝 x) from
    (continuousAt_const.prodMk_nhds continuousAt_id))
  have hm : (fun t => deriv (fun s => auxSheet c f (t,s)) x.2) =ᶠ[𝓝 x.1]
      (fun t => deriv (fun s => sheet c f (t,s)) x.2) := by
    filter_upwards [show ∀ᶠ t in 𝓝 x.1, auxSheet c f =ᶠ[𝓝 (t,x.2)] sheet c f from
      (show ContinuousAt (fun t => (t,x.2)) x.1 by fun_prop).eventually he.eventuallyEq_nhds] with t ht'
    exact (ht'.comp_tendsto (show ContinuousAt (fun s => (t,s)) x.2 by fun_prop)).deriv_eq
  have ho : articleSectionTwoAuxiliaryAmbientOmega (auxSheet c f x) = 1 := by
    rw [he.eq_of_nhds]; exact (relative_flat h0).2.2
  unfold auxSource euclideanTrace jet surfaceJet
  simp only [Prod.mk.eta,ho,one_mul]
  simp only [Function.comp_def] at ht ha
  rw [ht.deriv_eq,ha.deriv_eq,ht.deriv.deriv_eq,ha.deriv.deriv_eq,hm.deriv_eq]

def weightedAux (δ c : ℝ) (f : Plane → ℝ) (x : Plane) :=
  Real.exp (δ*x.1) * auxSource c f x.1 x.2 (annulusRadius c x.1)

theorem polynomial_aux_end (N : ℕ) {δ α : ℝ} (hd : δ < 1) (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ {S T : Set Plane} {c t θ A a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ A*(1+t)^N →
      (∀ x ∈ T, EndJacobiAt c t u x ∧ 4 ≤ ‖annulusPosition c x.1 x.2‖) →
      0 < A → |a| * A ≤ ε*neckScale c →
      let f := a • u
      (∀ x ∈ T, (∀ q, ExpEndpoint (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2)
          (f x) q ↔ sheet c f x = q) ∧ auxSheet c f =ᶠ[𝓝 x] sheet c f) ∧
      MemScaledHolder T 0 α 1 (weightedAux δ c f) ∧
      scaledHolderNorm T 0 α 1 (weightedAux δ c f) ≤ C * (a*A)^2 / neckScale c := by
  obtain ⟨ε,C,hε,hC,h⟩ := polynomial_end_holder N hd ha ha1
  obtain ⟨B,hB,hb⟩ := EndWeight.decay_bound N (δ := 0) zero_lt_one
  refine ⟨min ε (1/(32*B*Real.exp 1)),C,by positivity,hC,?_⟩
  intro S T c t θ A a u hc hc1 ht hl ho hv hs hT hu hn hg hA hsmall f
  have hp := neckScale_pos hc hc1
  rw [min_mul_of_nonneg _ _ hp.le,le_min_iff] at hsmall
  obtain ⟨hm,hm'⟩ := h hc hc1 ht hl ho hv hs hT hu hn (fun x hx => (hg x hx).1) hA hsmall.1
  have ht0 := (Real.artanh_nonneg hc.le).trans ht
  have hpoly : (1+t)^N ≤ B * Real.exp t := by
    simpa [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos t)] using hb t ht0
  have hr : neckScale c / 2 * Real.exp t ≤ annulusRadius c t := by
    rw [annulusRadius,Real.cosh_eq]
    nlinarith [mul_pos hp (Real.exp_pos (-t))]
  have he (x) (hx : x ∈ T) :
      (∀ q, ExpEndpoint (annulusPosition c x.1 x.2) (annulusNormal x.1 x.2) (f x) q ↔
        sheet c f x = q) ∧ auxSheet c f =ᶠ[𝓝 x] sheet c f ∧
      weightedTrace δ c f x = weightedAux δ c f x := by
    obtain ⟨⟨hx',_,hxt,_⟩,hx4⟩ := hg x hx
    have hval : |u x| ≤ A*(1+t)^N := by
      simpa [norm_iteratedFDeriv_zero] using
        (closed_jet_bound ho hu (show 0 ≤ 2 by decide) (hT hx) hx').trans hn
    have hratio := end_radius_compare (s := t) (t := x.1) hc hc1 (by rwa [abs_sub_comm])
    have hv' : |f x| ≤ annulusRadius c x.1 / 16 := by
      change |a*u x| ≤ _
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left hval (abs_nonneg a)).trans
      rw [← mul_assoc]
      apply (mul_le_mul hsmall.2 hpoly (by positivity) (by positivity)).trans
      apply le_of_mul_le_mul_left _ (Real.exp_pos 1)
      calc
        _ = (neckScale c / 2 * Real.exp t)/16 := by field_simp; norm_num
        _ ≤ _ := by linarith
    have hnorm : annulusRadius c x.1 ≤ ‖annulusPosition c x.1 x.2‖ := by
      nlinarith [annulusPosition_norm_sq c hc hc1 x.1 x.2,
        sq_nonneg (annulusHeight c x.1),norm_nonneg (annulusPosition c x.1 x.2)]
    obtain ⟨hq,hloc,hsrc⟩ := relative_flat_source (c := c) (f := f)
      (x := x) (hx'.continuousAt.const_smul a) (by linarith)
    refine ⟨hq,hloc,?_⟩
    rw [weightedTrace,weightedAux,hsrc,mul_assoc]
  have heq : EqOn (weightedTrace δ c f) (weightedAux δ c f) T := fun x hx => (he x hx).2.2
  refine ⟨fun x hx => ⟨(he x hx).1,(he x hx).2.1⟩,hm.congr heq,?_⟩
  rw [scaledHolderNorm,← eScaledHolderNorm_congr T 0 α 1 heq]
  exact hm'

end SteklovLean.Realization.Finite.AnnulusGraph


