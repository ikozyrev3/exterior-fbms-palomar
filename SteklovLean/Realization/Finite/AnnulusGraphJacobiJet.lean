module

public import SteklovLean.Realization.Finite.AnnulusGraphNormalHolder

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

theorem affine_jet {X V : Plane → E} {t θ : ℝ}
    (hx : ContDiffAt ℝ 2 X (t,θ)) (hv : ContDiffAt ℝ 2 V (t,θ)) (n : E) (a : ℝ) :
    jet n (X+a • V) t θ 1 = jet n X t θ 1 + a • jet 0 V t θ 1 := by
  apply sub_eq_iff_eq_add'.mp
  rw [jet_sub (Y := X+a • V) hx (hx.add (hv.const_smul a)),add_sub_cancel_left]
  have he : fderiv ℝ (a • V) =ᶠ[𝓝 (t,θ)] a • fderiv ℝ V := by
    filter_upwards [hv.eventually (by simp)] with x h
    exact fderiv_const_smul (h.differentiableAt (by simp)) a
  rw [jet_eq (X := a • V) (hv.const_smul a),jet_eq hv,he.fderiv_eq,he.eq_of_nhds,
    fderiv_const_smul (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  simp [linearJet]

theorem jacobi_trace_origin {c t θ : ℝ} {u : Plane → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (h : ContDiffAt ℝ 2 u (t,θ))
    (he : deriv (deriv (fun x => u (x,θ))) t + deriv (deriv (fun y => u (t,y))) θ +
      2*u (t,θ)*(Real.cosh t)⁻¹ ^ 2 = 0) :
    let F := trace c (fun x y => u (x,y)) t θ (fderiv ℝ u (t,θ) (1,0))
      (fderiv ℝ u (t,θ) (0,1))
    F 0 = 0 ∧ HasDerivAt F 0 0 := by
  have ht (x : ℝ) := (hasDerivAt_id' x).prodMk (hasDerivAt_const x θ)
  have ha (x y : ℝ) := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have nt : ‖((1,0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have na : ‖((0,1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hn := (h.eventually (by simp)).mono (fun _ h' => h'.differentiableAt (by simp))
  have ht' := (ht t).continuousAt.eventually hn
  have ha' := (ha t θ).continuousAt.eventually hn
  obtain ⟨hp,hp'⟩ := direction (h.differentiableAt (by simp)) (ht t) rfl nt
  obtain ⟨hq,hq'⟩ := direction (h.differentiableAt (by simp)) (ha t θ) rfl na
  obtain ⟨htt,htt'⟩ := second_direction h (ht t) rfl nt nt
    (b := deriv fun x => u (x,θ)) (ht'.mono fun x h' => (direction h' (ht x) rfl nt).1.deriv)
  obtain ⟨haa,haa'⟩ := second_direction h (ha t θ) rfl na na
    (b := deriv fun y => u (t,y)) (ha'.mono fun y h' => (direction h' (ha t y) rfl na).1.deriv)
  obtain ⟨hm,hm'⟩ := second_direction h (ht t) rfl nt na
    (b := fun x => deriv (fun y => u (x,y)) θ)
    (ht'.mono fun x h' => (direction h' (ha x θ) rfl na).1.deriv)
  intro F
  have h₁ := ht'.mono fun x h' => (direction h' (ht x) rfl nt).1.differentiableAt
  have h₂ := ha'.mono fun y h' => (direction h' (ha t y) rfl na).1.differentiableAt
  have h₃ := ht'.mono fun x h' => (direction h' (ha x θ) rfl na).1.differentiableAt
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := jacobi_remainder (f := fun x y => u (x,y))
    hc hc1 hp hq h₁ h₂ h₃ hm htt haa he
  exact ⟨by simpa [F] using hh 0, jacobi_stationary (f := fun x y => u (x,y))
    hc hc1 hp hq h₁ h₂ h₃ hm htt haa he⟩

def baseJet (c : ℝ) (x : Plane) :=
  jet (annulusNormal x.1 x.2) (fun z => annulusPosition c z.1 z.2) x.1 x.2 1

def variationJet (u : Plane → ℝ) (x : Plane) :=
  jet 0 (fun z => u z • annulusNormal z.1 z.2) x.1 x.2 1

theorem global_phase_smooth (c : ℝ) (x : Plane) : ContDiffAt ℝ ∞ (normalPhase c) x := by
  let g := fun y : Plane => (centre c x.1 x.2,y-x)
  have hh : ContDiffAt ℝ ∞ localPhase (g x) := localPhase_smooth (Real.abs_tanh_lt_one x.1).le
  have he : normalPhase c = localPhase ∘ g := by
    funext y
    simp [g,localPhase_eq]
  rw [he]
  exact hh.comp x (by unfold g; fun_prop)

theorem affine_trace {c t θ a : ℝ} {u : Plane → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hl : 1/2 ≤ annulusRadius c t)
    (hu : ContDiffAt ℝ 2 u (t,θ)) (hs : |a*u (t,θ)| ≤ 1/4) :
    let f := a • u
    let n := referenceNormal c f t θ
    jetTrace (baseJet c (t,θ)+a • variationJet u (t,θ)) =
      jetTrace (jet n (sheet c f) t θ 1) ∧
    jetTrace (jet n (sheet c f) t θ 1) =
      trace c (fun x y => u (x,y)) t θ (fderiv ℝ u (t,θ) (1,0))
        (fderiv ℝ u (t,θ) (0,1)) a := by
  intro f n
  have hh := global_phase_smooth c (t,θ)
  have hd : ContDiffAt ℝ 2 (normalPhase c) (t,θ) := hh.of_le (by simp)
  have hf : ContDiffAt ℝ 2 f (t,θ) := hu.const_smul a
  have he : baseJet c (t,θ)+a • variationJet u (t,θ) =
      jet (annulusNormal t θ) (sheet c f) t θ 1 := by
    have h := affine_jet hd.fst (hu.smul hd.snd) (annulusNormal t θ) a
    have heq : sheet c f = (fun x => (normalPhase c x).1) +
        a • (fun x => u x • (normalPhase c x).2) := by
      funext x
      simp [sheet,graph,f,normalPhase,smul_smul]
    rw [heq]
    exact h.symm
  have hor := (normal_from_jet hc hc1 hl hf hs 1).2
  have hreg : regularJet (jet n (sheet c f) t θ 1) ∧
      1/32 ≤ detJet (jet n (sheet c f) t θ 1) := by
    have hd' := hf.differentiableAt (by simp)
    have ht := (direction hd' ((hasDerivAt_id' t).prodMk (hasDerivAt_const t θ))
      rfl (by simp [Prod.norm_def])).1
    have ha := (direction hd' ((hasDerivAt_const θ t).prodMk (hasDerivAt_id' θ))
      rfl (by simp [Prod.norm_def])).1
    have hw : |f (t,θ)*curvature c t| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul (show |f (t,θ)| ≤ 1/4 from hs) (curvature_le_two hc hc1 hl)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    refine ⟨unit_normal (f := fun x y => f (x,y)) hc hc1 ht ha hw,?_⟩
    apply le_trans _ (gram_lower (f := fun x y => f (x,y)) hc hc1 ht ha hw)
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 4]
  constructor
  · rw [he]
    unfold jetTrace
    rw [hor,oriented_eq hreg.1 (lt_of_lt_of_le (by norm_num) hreg.2)]
    rfl
  · have h := reference_source (r := 1) hc hc1 hl hu hs
    unfold source at h
    exact mul_left_cancel₀ (show articleSectionTwoAuxiliaryAmbientOmega (sheet c f (t,θ)) *
      (1:ℝ)^2 ≠ 0 by have := articleSectionTwoAuxiliaryAmbientOmega_pos (sheet c f (t,θ)); positivity) h

theorem stationary_jet {c t θ : ℝ} {u : Plane → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hl : 1/2 ≤ annulusRadius c t)
    (hu : ContDiffAt ℝ 2 u (t,θ))
    (he : deriv (deriv (fun x => u (x,θ))) t + deriv (deriv (fun y => u (t,y))) θ +
      2*u (t,θ)*(Real.cosh t)⁻¹ ^ 2 = 0) :
    jetTrace (baseJet c (t,θ)) = 0 ∧
    HasDerivAt (fun a : ℝ => jetTrace (baseJet c (t,θ)+a • variationJet u (t,θ))) 0 0 := by
  let F := trace c (fun x y => u (x,y)) t θ (fderiv ℝ u (t,θ) (1,0))
    (fderiv ℝ u (t,θ) (0,1))
  have hh : (fun a : ℝ => jetTrace (baseJet c (t,θ)+a • variationJet u (t,θ))) =ᶠ[𝓝 0] F := by
    have h : ContinuousAt (fun a : ℝ => |a*u (t,θ)|) 0 := by fun_prop
    filter_upwards [h.eventually (gt_mem_nhds (show |0*u (t,θ)| < 1/4 by norm_num))] with a ha
    have hx := affine_trace hc hc1 hl hu (le_of_lt ha)
    exact hx.1.trans hx.2
  obtain ⟨h0,h'⟩ := jacobi_trace_origin hc hc1 hu he
  exact ⟨by simpa using hh.eq_of_nhds.trans h0,h'.congr_of_eventuallyEq hh⟩

end SteklovLean.Realization.Finite.AnnulusGraph


