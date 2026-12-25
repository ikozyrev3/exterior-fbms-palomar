module

public import SteklovLean.Realization.Finite.ArticleTubeImmersion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The normal tube of the annulus is smooth of infinite order on a tube of relative size:
one neighbourhood serves all orders, because the compact flow is smooth on an open set. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph
private abbrev Plane := ℝ × ℝ
private abbrev Box := (ℝ × ℝ) × ℝ

theorem endpoint_smooth_nhds {p N : ExteriorAmbient} (hp : 1 ≤ ‖p‖) (hn : ‖N‖ = 1) :
    ∀ᶠ z : (ExteriorAmbient × ExteriorAmbient) × ℝ in 𝓝 ((p,N),(0:ℝ)), ContDiffAt ℝ ∞ endpoint z := by
  rcases le_total ‖p‖ 4 with h|h
  · obtain ⟨η,hη,V,hV,hK,β,hβ,_,_,he⟩ := compact_flow
    have hq : (p,N) ∈ V := hK (phase_ball (p := (p,N)) hp h hn.le
      (subset_closure (mem_ball_self (by norm_num))))
    have ho : IsOpen (V ×ˢ ball (0:ℝ) (η/2)) := hV.prod isOpen_ball
    filter_upwards [ho.mem_nhds
      (show ((p,N),(0:ℝ)) ∈ V ×ˢ ball 0 (η/2) from ⟨hq,mem_ball_self (by positivity)⟩)] with z hz
    have hh : endpoint =ᶠ[𝓝 z] fun z => (β z).1 := by
      filter_upwards [ho.mem_nhds hz] with y hy
      exact (he _ hy.1 y.2 (by simpa [mem_ball] using hy.2)).1
    have hz' : z ∈ V ×ˢ ball (0:ℝ) η := ⟨hz.1,ball_subset_ball (by linarith) hz.2⟩
    exact ((hβ.contDiffAt ((hV.prod isOpen_ball).mem_nhds hz')).fst).congr_of_eventuallyEq hh
  · have G : Continuous (fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ =>
        3+2*|z.2| *‖z.1.2‖) := by fun_prop
    have H : ∀ᶠ z : (ExteriorAmbient × ExteriorAmbient) × ℝ in 𝓝 ((p,N),(0:ℝ)),
        3+2*|z.2| *‖z.1.2‖ < ‖z.1.1‖ := G.continuousAt.eventually_lt
      (continuous_fst.fst.norm.continuousAt) (show 3+2*|(0:ℝ)| *‖N‖ < ‖p‖ by
        rw [abs_zero]; linarith)
    filter_upwards [H.eventually_nhds] with z hz
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z => z.1.1 + z.2 • z.1.2) (by fun_prop) ?_
    filter_upwards [hz] with y hy
    exact (relative_flat hy).1

def jointTube (w : ℝ × Box) : ExteriorAmbient := tubeMap w.1 w.2

theorem jointTube_smooth_nhds {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {t : ℝ}
    (ht : Real.artanh c ≤ t) (θ : ℝ) :
    ∀ᶠ w in 𝓝 ((c,((t,θ),0)) : ℝ × Box), ContDiffAt ℝ ∞ jointTube w := by
  let q : ℝ × Box → (ExteriorAmbient × ExteriorAmbient) × ℝ := fun w =>
    (normalPhase w.1 w.2.1,w.2.2)
  have hq (w : ℝ × Box) (h0 : 0 < w.1) (h1 : w.1 < 1) : ContDiffAt ℝ ∞ q w := by
    have h := tube_phase_smooth h0 h1 w.2.1.1 w.2.1.2
    have hl : ContDiffAt ℝ ∞ (fun z : ℝ × Box => ((z.1,(z.2.1,0)) : ℝ × (ℝ × ℝ) × ℝ)) w := by
      fun_prop
    have hs : ContDiffAt ℝ ∞ (fun z : ℝ × Box => z.2.2) w := by fun_prop
    exact (ContDiffAt.comp (g := fun z : ℝ × (ℝ × ℝ) × ℝ => normalPhase z.1 z.2.1)
      (f := fun z : ℝ × Box => ((z.1,(z.2.1,0)) : ℝ × (ℝ × ℝ) × ℝ)) w h hl).prodMk hs
  have hn : ‖annulusNormal t θ‖ = 1 := by
    have h := annulusNormal_unit t θ
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal t θ)]
  have he := endpoint_smooth_nhds (annulusPosition_norm_ge_one_of_boundary hc hc1 ht (θ := θ)) hn
  have hcq := (hq (c,((t,θ),0)) hc hc1).continuousAt
  have hf : ContinuousAt (fun w : ℝ × Box => w.1) (c,((t,θ),0)) := continuousAt_fst
  filter_upwards [hcq.eventually he,hf.eventually_const_lt (show 0 < c from hc),
    hf.eventually_lt_const (show c < 1 from hc1)] with w h1 h2 h3
  exact ContDiffAt.comp (g := endpoint) (f := q) w h1 (hq w h2 h3)

/-- The tube map is smooth on a tube of relative size, uniformly in the annulus. -/
theorem tubeSmooth_wide : ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, 1/2 ≤ c → c ≤ 4/5 →
    ∀ t θ s : ℝ, Real.artanh c ≤ t →
    |s| ≤ ε * ‖annulusPosition c t θ‖ → ContDiffAt ℝ ∞ (tubeMap c) ((t,θ),s) := by
  let K₀ : Set (ℝ × Plane) := Icc (1/2) (4/5) ×ˢ (Icc 0 32 ×ˢ Icc (-Real.pi) Real.pi)
  let g : ℝ × Plane → ℝ × Box := fun x => (x.1,((Real.artanh x.1+x.2.1,x.2.2),0))
  have hg : ContinuousOn g K₀ := by
    intro x hx
    have h1 := (article_artanh_hasDerivAt (c := x.1) (by linarith [hx.1.1])
      (by linarith [hx.1.2])).continuousAt
    have h2 : ContinuousAt (fun x : ℝ × Plane => Real.artanh x.1) x :=
      ContinuousAt.comp (g := Real.artanh) (f := fun x : ℝ × Plane => x.1) h1 continuousAt_fst
    have h3 : ContinuousAt g x := by unfold g; fun_prop
    exact h3.continuousWithinAt
  have hK : IsCompact (g '' K₀) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn hg
  have sub : g '' K₀ ⊆ interior {w | ContDiffAt ℝ ∞ jointTube w} := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (jointTube_smooth_nhds
      (by linarith [hx.1.1]) (by linarith [hx.1.2]) (by linarith [hx.2.1.1]) _)
  obtain ⟨η,hη,H⟩ := hK.exists_thickening_subset_open isOpen_interior sub
  refine ⟨min (1/32) (η/8),by positivity,fun c h1 h2 t θ s ht hs => ?_⟩
  have hc : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hn4 := neckScale_window h1 h2
  have hP : ContDiff ℝ ∞ (fun x : Box => normalPhase c x.1) := contDiff_iff_contDiffAt.mpr
    fun x => ContDiffAt.comp (g := normalPhase c) (f := fun x : Box => x.1) x
      (global_phase_smooth _ _) contDiffAt_fst
  rcases lt_or_ge 4 ‖annulusPosition c t θ‖ with hf | hf
  · let z : Box := ((t,θ),s)
    let G : Box → ExteriorAmbient := fun x =>
      (normalPhase c x.1).1 + x.2 • (normalPhase c x.1).2
    have hG : ContDiff ℝ ∞ G := (contDiff_fst.comp hP).add (contDiff_snd.smul (contDiff_snd.comp hP))
    have unit : ‖annulusNormal t θ‖ = 1 := by
      have h := annulusNormal_unit t θ
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (annulusNormal t θ)]
    have eq : tubeMap c =ᶠ[𝓝 z] G := by
      have k1 : Continuous fun x : Box => 3+2*|x.2| * ‖(normalPhase c x.1).2‖ := by
        have := hP.continuous.snd
        fun_prop
      have k2 : Continuous fun x : Box => ‖(normalPhase c x.1).1‖ := hP.continuous.fst.norm
      have h0 : 3+2*|z.2| * ‖(normalPhase c z.1).2‖ < ‖(normalPhase c z.1).1‖ := by
        change 3+2*|s| * ‖annulusNormal t θ‖ < ‖annulusPosition c t θ‖
        rw [unit]
        linarith [hs.trans (mul_le_mul_of_nonneg_right (min_le_left (1/32) (η/8))
          (norm_nonneg (annulusPosition c t θ)))]
      filter_upwards [k1.continuousAt.eventually_lt k2.continuousAt h0] with x hx
      exact (relative_flat hx).1
    exact hG.contDiffAt.congr_of_eventuallyEq eq
  have small : |s| < η := by
    have h1 := hs.trans (mul_le_mul (min_le_right (1/32) (η/8)) hf (norm_nonneg _) (by positivity))
    linarith
  have hT : t-Real.artanh c ≤ 32 := by
    let q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) :=
      (⟨t,ht⟩,(θ : AddCircle (2*Real.pi)))
    have h := cylinder_height_bound hc hc1 hn4 q
    rw [show annulusCylinderPosition c q = annulusPosition c t θ from
      annulusCylinderPosition_coe _ _ _] at h
    change 1+(t-Real.artanh c)^2/16 ≤ _ at h
    nlinarith [norm_nonneg (annulusPosition c t θ)]
  let θ' := (θ : Real.Angle).toReal
  have e : (θ' : Real.Angle) = θ := Real.Angle.coe_toReal _
  have mem : ((c,((t,θ'),s)) : ℝ × Box) ∈ {w | ContDiffAt ℝ ∞ jointTube w} := by
    refine interior_subset (H (mem_thickening_iff.mpr
      ⟨g (c,(t-Real.artanh c,θ')),
        ⟨_,⟨⟨h1,h2⟩,⟨⟨sub_nonneg.mpr ht,hT⟩,abs_le.mp
          (show |(θ : Real.Angle).toReal| ≤ Real.pi from Real.Angle.abs_toReal_le_pi _)⟩⟩,rfl⟩,?_⟩))
    simpa [g,Prod.dist_eq,hη] using small
  have h3 : ContDiffAt ℝ ∞ (tubeMap c) ((t,θ'),s) :=
    ContDiffAt.comp (g := jointTube) (f := fun z : Box => (c,z)) ((t,θ'),s) mem (by fun_prop)
  let S : Box → Box := fun z => z + ((0,θ'-θ),0)
  have hS : tubeMap c ∘ S = tubeMap c := by
    funext z
    have he : ((z.1.2+(θ'-θ) : ℝ) : Real.Angle) = z.1.2 := by
      rw [Real.Angle.coe_add,Real.Angle.coe_sub,e,sub_self,add_zero]
    have h1 : Real.cos (z.1.2+(θ'-θ)) = Real.cos z.1.2 := by
      rw [← Real.Angle.cos_coe,he,Real.Angle.cos_coe]
    have h2 : Real.sin (z.1.2+(θ'-θ)) = Real.sin z.1.2 := by
      rw [← Real.Angle.sin_coe,he,Real.Angle.sin_coe]
    simp [S,tubeMap,normalPhase,annulusPosition,annulusCoordinates,annulusNormal,h1,h2]
  have hs' : S ((t,θ),s) = ((t,θ'),s) := by simp [S]
  rw [← hS]
  exact ContDiffAt.comp (g := tubeMap c) (f := S) _ (by rw [hs']; exact h3) (by unfold S; fun_prop)

end SteklovLean.Realization.Finite.BridgeScale
