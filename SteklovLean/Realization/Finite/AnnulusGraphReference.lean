module

public import SteklovLean.Realization.Finite.AnnulusGraphFrechet
public import SteklovLean.Realization.Finite.AnnulusGraphPhase
public import SteklovLean.Realization.Finite.AnnulusGraphTraceTransfer

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

def sheet (c : ℝ) (u : Plane → ℝ) (x : Plane) :=
  graph c (fun s y => u (s,y)) x.1 x.2

def auxSheet (c : ℝ) (u : Plane → ℝ) (x : Plane) :=
  endpoint (normalPhase c x,u x)

theorem correction_eq (c : ℝ) (u : Plane → ℝ) :
    auxSheet c u - sheet c u = correction (normalPhase c) u := by
  funext x
  simp [auxSheet,sheet,graph,correction,normalPhase,sub_add_eq_sub_sub]

theorem post {q : Plane → E × E} {x : Plane}
    (hq : ContDiffAt ℝ ∞ q x) (L : E × E →L[ℝ] E) (hl : ‖L‖ ≤ 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (L ∘ q) x‖ ≤ ‖iteratedFDeriv ℝ i q x‖ := by
  rw [L.iteratedFDeriv_comp_left hq (by simp)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

theorem product_bound {u : Plane → ℝ} {v : Plane → E} {x : Plane}
    {B r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ ∞ v x)
    (hu' : ∀ i ≤ 2, r^i * ‖iteratedFDeriv ℝ i u x‖ ≤ r)
    (hv' : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i v x‖ ≤ B)
    {j : ℕ} (hj : j ≤ 2) :
    r^j * ‖iteratedFDeriv ℝ j (fun y => u y • v y) x‖ ≤ 4*B*r := by
  obtain ⟨U,hU,h₁⟩ := hu.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨V,hV,h₂⟩ := hv.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨S,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hU hV)
  have he := norm_iteratedFDerivWithin_smul_le
    (h₁.mono (hs.trans inter_subset_left)) (h₂.mono (hs.trans inter_subset_right))
    ho.uniqueDiffOn hx (n := j) (by exact_mod_cast hj)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at he
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hr.le _)).trans
  rw [Finset.mul_sum]
  have hB := (norm_nonneg _).trans (hv' 0 (by omega))
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*r*B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 hij)
        (norm_nonneg _)).trans (hu' i (by omega))
      rw [← mul_assoc,mul_left_comm (r^j)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity))
        (hv' _ (by omega)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      interval_cases j <;> norm_num [Finset.sum_range_succ,Nat.choose] <;>
        nlinarith [mul_nonneg hr.le hB]

theorem reference_bound :
    ∃ R : ℝ, ∀ {c t θ r : ℝ} {u : Plane → ℝ} (n : E),
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 → ‖n‖ = 1 →
      0 < r → r ≤ 1 → ContDiffAt ℝ 2 u (t,θ) →
      (∀ i ≤ 2, r^i * ‖iteratedFDeriv ℝ i u (t,θ)‖ ≤ r) →
      ContDiffAt ℝ 2 (sheet c u) (t,θ) ∧ ‖jet n (sheet c u) t θ r‖ ≤ R := by
  obtain ⟨B,hB,h⟩ := phase_jets 2
  refine ⟨5*B,?_⟩
  intro c t θ r u n hc hc1 hp hn hr hr1 hu hjet
  obtain ⟨hs,hj⟩ := h c t θ hc hc1 hp 0 (by simp)
  rw [add_zero] at hs hj
  let p := ContinuousLinearMap.fst ℝ E E ∘ normalPhase c
  let v := ContinuousLinearMap.snd ℝ E E ∘ normalPhase c
  have hv : ContDiffAt ℝ ∞ v (t,θ) := hs.snd
  have hq : ContDiffAt ℝ 2 p (t,θ) := hs.fst.of_le (by simp)
  have hv' (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i v (t,θ)‖ ≤ B :=
    (post hs _ (ContinuousLinearMap.norm_snd_le ..) i).trans (hj i hi)
  have hX : ContDiffAt ℝ 2 (sheet c u) (t,θ) := hq.add (hu.smul (hv.of_le (by simp)))
  have hb (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 2) :
      r^j * ‖iteratedFDeriv ℝ j (sheet c u) (t,θ)‖ ≤ 5*B*r := by
    have hle : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast h2
    have hP : ‖iteratedFDeriv ℝ j p (t,θ)‖ ≤ B :=
      (post hs _ (ContinuousLinearMap.norm_fst_le ..) j).trans (hj j h2)
    have hpr : r^j ≤ r := by simpa using pow_le_pow_of_le_one hr.le hr1 h1
    change r^j * ‖iteratedFDeriv ℝ j (fun y => p y + u y • v y) (t,θ)‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply (g := fun y => u y • v y) (hq.of_le hle) ((hu.smul (hv.of_le (by simp))).of_le hle)]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hr.le _)).trans
    rw [mul_add]
    exact (add_le_add (mul_le_mul hpr hP (norm_nonneg _) hr.le)
      (product_bound hr hr1 hu hv hjet hv' h2)).trans_eq (by ring)
  have h0 := jet_bound hX hr (M := 5*B*r) (by simpa using hb 1 le_rfl (by decide))
    (hb 2 (by decide) le_rfl)
  rw [mul_div_cancel_right₀ _ hr.ne'] at h0
  refine ⟨hX,?_⟩
  simp only [jet,surfaceJet,Prod.norm_def,max_le_iff] at h0 ⊢
  exact ⟨by linarith,h0.2⟩

def referenceNormal (c : ℝ) (u : Plane → ℝ) (t θ : ℝ) :=
  unitNormal c t θ (u (t,θ)*curvature c t)
    (fderiv ℝ u (t,θ) (1,0)) (fderiv ℝ u (t,θ) (0,1))

theorem curvature_le_two {c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hl : 1/2 ≤ annulusRadius c t) : |curvature c t| ≤ 2 := by
  have hh := neckScale_pos hc hc1
  have hh' : neckScale c ≤ annulusRadius c t := le_mul_of_one_le_right hh.le (Real.one_le_cosh _)
  rw [curvature,abs_of_pos (by positivity : 0 < neckScale c / annulusRadius c t ^ 2),
    div_le_iff₀ (by positivity)]
  nlinarith

theorem correction_germ :
    ∃ η : ℝ, 0 < η ∧ ∀ {c t θ : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → ‖annulusPosition c t θ‖ ≤ 4 →
      ContDiffAt ℝ 2 u (t,θ) → |u (t,θ)| < η →
      ContDiffAt ℝ 2 (correction (normalPhase c) u) (t,θ) ∧
      ∀ y, ExpEndpoint (annulusPosition c t θ) (annulusNormal t θ) (u (t,θ)) y ↔
        auxSheet c u (t,θ) = y := by
  obtain ⟨η,hη,V,hV,hK,β,hβ,_,_,he⟩ := compact_flow
  refine ⟨η/2,half_pos hη,?_⟩
  intro c t θ u hc hc1 ht hp hu hh
  let z := (normalPhase c (t,θ),u (t,θ))
  have hn : ‖annulusNormal t θ‖ ≤ 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith
  have hq : z.1 ∈ V := hK (phase_ball (p := z.1)
    (annulusPosition_norm_ge_one_of_boundary hc hc1 ht) hp hn
    (subset_closure (mem_ball_self (by norm_num))))
  have hz : z ∈ V ×ˢ ball 0 (η/2) := ⟨hq,by simpa [z,mem_ball] using hh⟩
  have heq : endpoint =ᶠ[𝓝 z] fun w => (β w).1 := by
    filter_upwards [(hV.prod isOpen_ball).mem_nhds hz] with w hw
    exact (he _ hw.1 _ (by simpa [mem_ball] using hw.2)).1
  have hd : ContDiffAt ℝ 2 endpoint z :=
    (((hβ.contDiffAt ((hV.prod isOpen_ball).mem_nhds
      (show z ∈ V ×ˢ ball 0 η from ⟨hq,ball_subset_ball (half_le_self hη.le) hz.2⟩))).fst
      |>.congr_of_eventuallyEq heq).of_le (by simp))
  obtain ⟨_,_,h⟩ := phase_jets 0
  have hs := (h c t θ hc hc1 hp 0 (by simp)).1
  rw [add_zero] at hs
  have hs' := hs.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  refine ⟨?_,(he _ hq _ hh).2⟩
  exact ((hd.comp (t,θ) (f := fun x => (normalPhase c x,u x))
    (hs'.prodMk hu)).sub hs'.fst).sub (hu.smul hs'.snd)

theorem sheet_transfer :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
    ∀ {S : Set Plane} {c t θ r a M : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → 1/2 ≤ annulusRadius c t → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → (t,θ) ∈ closure S → r ≤ 1 → ContDiffAt ℝ 2 u (t,θ) →
      ContDiffAt ℝ 2 (correction (normalPhase c) u) (t,θ) →
      MemScaledHolder S 2 a r u → scaledHolderNorm S 2 a r u ≤ r →
      |u (t,θ)| ≤ 1/4 →
      MemScaledHolder S 2 a r (correction (normalPhase c) u) →
      scaledHolderNorm S 2 a r (correction (normalPhase c) u) ≤ M → M < δ*r →
      let n := referenceNormal c u t θ
      let y := jet n (auxSheet c u) t θ r
      0 < detJet y ∧ ‖oriented y‖ = 1 ∧ inner ℝ (oriented y) y.2.1 = 0 ∧
      inner ℝ (oriented y) y.2.2.1 = 0 ∧ 0 < inner ℝ (oriented y) n ∧
      |r^2 * jetTrace (jet n (auxSheet c u) t θ 1) -
        r^2 * jetTrace (jet n (sheet c u) t θ 1)| ≤ L*M := by
  obtain ⟨R,hR⟩ := reference_bound
  obtain ⟨δ,L,hδ,hL,h⟩ := trace_transfer R (b := 1/32) (by norm_num)
  refine ⟨δ,L,hδ,hL,?_⟩
  intro S c t θ r a M u hc hc1 hl hp ho ht hr1 hx hdiff hu hn hv hm hb hsmall n y
  have hd := hx.differentiableAt (by simp)
  have ht' := (direction hd ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))
    rfl (by simp [Prod.norm_def])).1
  have ha' := (direction hd ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
    rfl (by simp [Prod.norm_def])).1
  have hk := curvature_le_two hc hc1 hl
  have hs : |u (t,θ)*curvature c t| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul hv hk (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hreg : regularJet (jet n (sheet c u) t θ r) :=
    unit_normal (f := fun x y => u (x,y)) hc hc1 ht' ha' hs
  have hdet : 1/32 ≤ detJet (jet n (sheet c u) t θ r) := by
    apply le_trans _ (gram_lower (f := fun x y => u (x,y)) hc hc1 ht' ha' hs)
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 4
    linarith
  obtain ⟨hdX,hr⟩ := hR n hc hc1 hp hreg.1 hu.2.2.1 hr1 hx
    (fun _ hi => (closed_jet_bound ho hu hi ht hx).trans hn)
  rw [← correction_eq] at hm hb hdiff
  exact h n ho ht hdX hdiff hm hb hsmall hr hreg hdet

theorem omega_comparison :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p q : E, articleSectionTwoAuxiliaryAmbientOmega p ≤ K ∧
      articleSectionTwoAuxiliaryAmbientOmega p ≤ K * articleSectionTwoAuxiliaryAmbientOmega q := by
  let w := articleSectionTwoAuxiliaryAmbientOmegaProfile
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun _ =>
    articleSectionTwoAuxiliaryAmbientOmegaProfile_contDiffAt.continuousAt
  have hp (r : ℝ) : 0 < w r := Real.exp_pos _
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (K := Icc (0:ℝ) 3)
    (hw.add (hw.inv₀ (fun x => (hp x).ne'))).continuousOn
  let M := max 1 B
  have hm : 1 ≤ M := le_max_left _ _
  have h (x : E) : w ‖x‖ ≤ M ∧ (w ‖x‖)⁻¹ ≤ M := by
    by_cases hx : 3 ≤ ‖x‖
    · simp only [w,articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le hx,inv_one]
      exact ⟨hm,hm⟩
    have he : w ‖x‖ + (w ‖x‖)⁻¹ ≤ B :=
      hB ⟨‖x‖,⟨norm_nonneg _,le_of_not_ge hx⟩,rfl⟩
    constructor <;> linarith [le_max_right (1:ℝ) B,hp ‖x‖,inv_pos.mpr (hp ‖x‖)]
  refine ⟨M*M,by nlinarith,?_⟩
  intro p q
  refine ⟨(h p).1.trans (le_mul_of_one_le_right (by linarith) hm),?_⟩
  apply (div_le_iff₀ (hp ‖q‖)).mp
  rw [div_eq_mul_inv]
  exact mul_le_mul (h p).1 (h q).2 (inv_pos.mpr (hp _)).le (by linarith)

theorem reference_source {c t θ r a : ℝ} {u : Plane → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hl : 1/2 ≤ annulusRadius c t)
    (hu : ContDiffAt ℝ 2 u (t,θ)) (hs : |a*u (t,θ)| ≤ 1/4) :
    let f := a • u
    let n := referenceNormal c f t θ
    articleSectionTwoAuxiliaryAmbientOmega (sheet c f (t,θ)) * r^2 *
      jetTrace (jet n (sheet c f) t θ 1) =
      source c (fun x y => u (x,y)) t θ (fderiv ℝ u (t,θ) (1,0))
        (fderiv ℝ u (t,θ) (0,1)) a r := by
  intro f n
  have hd := hu.differentiableAt (by simp)
  have ht' := (direction hd ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))
    rfl (by simp [Prod.norm_def])).1
  have ha' := (direction hd ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
    rfl (by simp [Prod.norm_def])).1
  have hk := curvature_le_two hc hc1 hl
  have hsm : |a*u (t,θ)*curvature c t| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul hs hk (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hj := (graph_trace_eq (a := a) (f := fun x y => u (x,y)) hc hc1 ht' ha' hsm 1).2.2
  rw [one_mul] at hj
  unfold source
  rw [← hj]
  have he : n = unitNormal c t θ (a*(u (t,θ)*curvature c t))
      (a*fderiv ℝ u (t,θ) (1,0)) (a*fderiv ℝ u (t,θ) (0,1)) := by
    unfold n referenceNormal f
    rw [fderiv_const_smul hd]
    simp [mul_assoc]
  rw [he]
  rfl


