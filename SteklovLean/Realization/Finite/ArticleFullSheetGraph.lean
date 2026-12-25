module

public import SteklovLean.Realization.Finite.ArticleForcedFullCollar
public import SteklovLean.Realization.Finite.ArticleFullCoverage

@[expose] public section

/-! Recovering a continuous vertical graph and an inverse on a full matching annulus. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))

theorem fullSource_dist (q z : HalfCylinder (Real.artanh c)) :
    dist q z ≤ ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖ := by
  rw [Prod.dist_eq,Subtype.dist_eq,Real.dist_eq,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply max_le_max
  · simp only [cylinderPoleCoordinates,sub_sub_sub_cancel_right,le_refl]
  · let a := (cylinderPoleCoordinates p q).2
    let b := (cylinderPoleCoordinates p z).2
    have h : ((a-b : ℝ) : AddCircle (2*Real.pi)) = q.2-z.2 := by
      rw [AddCircle.coe_sub,show (a : AddCircle (2*Real.pi)) = q.2-p.2 from Real.Angle.coe_toReal _,
        show (b : AddCircle (2*Real.pi)) = z.2-p.2 from Real.Angle.coe_toReal _,
        sub_sub_sub_cancel_right]
    rw [dist_eq_norm,← h]
    rcases le_total |a-b| (|2*Real.pi|/2) with hle|hle
    · exact ((AddCircle.norm_coe_eq_abs_iff (p := 2*Real.pi) Real.two_pi_pos.ne').mpr hle).le
    · exact (AddCircle.norm_le_half_period _ Real.two_pi_pos.ne').trans hle

theorem fullSheet_graph_of_inverse (f : HalfCylinder (Real.artanh c) → ℝ)
    (S : Set (HalfCylinder (Real.artanh c))) (ρ : ℝ)
    (hcont : ContinuousOn (outerSheet c f) S)
    (hsep : ∀ q ∈ S, ∀ z ∈ S, annulusRadius c p.1 / 4 *
      ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖ ≤
        ‖fullSheetPlane hc hc1 p f q - fullSheetPlane hc hc1 p f z‖)
    (hcov : ∀ x ∈ fullAnnulus ρ, ∃ q ∈ S, fullSheetPlane hc hc1 p f q = x) :
    ∃ (g : ℝ × ℝ → HalfCylinder (Real.artanh c)) (v : ℝ × ℝ → ℝ),
      ContinuousOn g (fullAnnulus ρ) ∧ ContinuousOn v (fullAnnulus ρ) ∧
      MapsTo g (fullAnnulus ρ) S ∧
      (∀ x ∈ fullAnnulus ρ, fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v x) =
        outerSheet c f (g x)) ∧
      ∀ q ∈ S, fullSheetPlane hc hc1 p f q ∈ fullAnnulus ρ →
        g (fullSheetPlane hc hc1 p f q) = q := by
  let _ : Nonempty (HalfCylinder (Real.artanh c)) := ⟨p⟩
  choose! g hg eg using hcov
  let e := fullPlace hc hc1 p
  let X := e.symm ∘ outerSheet c f ∘ g
  let v := fun x => (X x).ofLp 2
  have hr := annulusRadius_pos hc hc1 p.1
  have hL : LipschitzOnWith ⟨4 / annulusRadius c p.1,by positivity⟩ g (fullAnnulus ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply (fullSource_dist p (g x) (g y)).trans
    have h := hsep _ (hg x hx) _ (hg y hy)
    rw [eg x hx,eg y hy] at h
    change _ ≤ 4 / annulusRadius c p.1 * dist x y
    rw [dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith
  have hX : ContinuousOn X (fullAnnulus ρ) :=
    e.symm.continuous.comp_continuousOn (hcont.comp hL.continuousOn hg)
  refine ⟨g,v,hL.continuousOn,
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hX,hg,?_,?_⟩
  · intro x hx
    have H : ((X x).ofLp 0,(X x).ofLp 1) = x := eg x hx
    apply e.eq_symm_apply.mp
    change articlePregluingVerticalGraphPoint v x = X x
    ext i
    fin_cases i
    · exact (articlePregluingVerticalGraphPoint_coord0 _ _).trans (congrArg Prod.fst H.symm)
    · exact (articlePregluingVerticalGraphPoint_coord1 _ _).trans (congrArg Prod.snd H.symm)
    · exact articlePregluingVerticalGraphPoint_coord2 _ _
  · intro q hq hx
    have h := hsep _ (hg _ hx) _ hq
    rw [eg _ hx,sub_self,norm_zero] at h
    apply dist_le_zero.mp
    exact (fullSource_dist p _ _).trans (nonpos_of_mul_nonpos_right h (by positivity))

theorem fullSheet_graph :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
      (p : HalfCylinder (Real.artanh c)) (r ρ ε : ℝ)
      (f : HalfCylinder (Real.artanh c) → ℝ),
      0 < r → r ≤ δ → r < (p.1 : ℝ)-Real.artanh c →
      0 < ρ → 0 ≤ ε → 4*ρ + ε < annulusRadius c p.1 * (r/4) →
      let S := ⋃ y ∈ fullAnnulus ρ, fullSourceDisk p r y ε
      ContinuousOn (outerSheet c f) S →
      (∀ q ∈ S, 3+2*|f q| < ‖annulusCylinderPosition c q‖) →
      (∀ q ∈ S, |f q| ≤ min (annulusRadius c p.1 / 16) (ε/(2*r))) →
      (∀ q ∈ S, ∀ z ∈ S, |f q - f z| * ‖cylinderPoleCoordinates p z‖ ≤
        annulusRadius c p.1 / 16 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖) →
      ∃ (g : ℝ × ℝ → HalfCylinder (Real.artanh c)) (v : ℝ × ℝ → ℝ),
        ContinuousOn g (fullAnnulus ρ) ∧ ContinuousOn v (fullAnnulus ρ) ∧
        MapsTo g (fullAnnulus ρ) S ∧
        (∀ x ∈ fullAnnulus ρ, fullPlace hc hc1 p (articlePregluingVerticalGraphPoint v x) =
          outerSheet c f (g x)) ∧
        ∀ q ∈ S, fullSheetPlane hc hc1 p f q ∈ fullAnnulus ρ →
          g (fullSheetPlane hc hc1 p f q) = q := by
  obtain ⟨δ₁,h₁,H₁⟩ := fullSheetPlane_preimage
  obtain ⟨δ₂,h₂,H₂⟩ := fullSheetPlane_separation
  refine ⟨min δ₁ δ₂,lt_min h₁ h₂,?_⟩
  intro c hc hc1 p r ρ ε f hr hrδ hm hp he hy S hcont hflat hf hd
  have small (q) (hq : q ∈ S) : ‖cylinderPoleCoordinates p q‖ ≤ δ₂ := by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp hq
    exact h.1.le.trans (le_min_iff.mp hrδ).2
  apply fullSheet_graph_of_inverse hc hc1 p f S ρ hcont
  · intro q hq z hz
    exact H₂ hc hc1 p q z f (small q hq) (small z hz) (hflat q hq) (hflat z hz)
      (le_min_iff.mp (hf q hq)).1 (hd q hq z hz)
  · intro x hx
    have hsub : fullSourceDisk p r x ε ⊆ S := fun _ h => mem_iUnion₂.mpr ⟨x,hx,h⟩
    have hx' : ‖x‖ ≤ 4*ρ := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,hx.2⟩)
    obtain ⟨q,⟨hq,eq⟩,_⟩ := H₁ hc hc1 p r x ε f hr (le_min_iff.mp hrδ).1 hm he
      (lt_of_le_of_lt (add_le_add_left hx' _) hy)
      (fun q h => hflat q (hsub h)) (fun q h => hf q (hsub h))
      (fun q h z hz => hd q (hsub h) z (hsub hz))
    exact ⟨q,hsub hq,eq⟩

end SteklovLean.Realization.Finite.BridgeScale
