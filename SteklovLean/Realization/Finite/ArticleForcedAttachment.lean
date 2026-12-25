module

public import SteklovLean.Realization.Finite.ArticleForcedExtendedRectangle

@[expose] public section

/-! Exact attaching loci of the two kinds of extended bridges on sheets cut at 4ρ. -/
noncomputable section
open Set Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

def projectedSq (X : ExteriorAmbient) :=
  articlePregluingRadiusSq (articlePregluingVerticalGraphProjection X)

def halfProjectedSq (X : ExteriorAmbient) := projectedSq (sphereChartInverse X)


variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hr : a*(Real.cosh 1 + 1) ≤ ρ) (hsmall : 4*ρ < 1)
    (B : ℝ → ℝ → ℝ) (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)

theorem outer_eq {ρ : ℝ} (hp : 0 < ρ) (tail plateau f : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) (hx : articlePregluingRadiusSq x = (4*ρ)^2) :
    articlePregluingVerticalGraphPoint
      (articlePregluingThreeStageInterpolation ρ tail plateau f) x =
      articlePregluingVerticalGraphPoint f x := by
  unfold articlePregluingVerticalGraphPoint
  rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ (by nlinarith),
    articlePregluingOuterInterpolation_eq_outer hp _ _ _ hx.ge]


theorem half_project (hp : 0 < ρ) (hsml : 4*ρ < 1)
    (f : ℝ × ℝ → ℝ) {x : ℝ × ℝ} (hx : x ∈ halfCollar ρ) :
    halfProjectedSq (sphereChart (articlePregluingVerticalGraphPoint f x)) =
      articlePregluingRadiusSq x := by
  have h := hx.2.2
  unfold articlePregluingRadiusSq at h
  have h1 : x.1 < 1 := by nlinarith [sq_nonneg x.2]
  unfold halfProjectedSq projectedSq
  rw [sphereChartInverse_leftInverse_of_denom_pos,articlePregluingVerticalGraphProjection_point]
  unfold sphereChartDenom
  rw [articlePregluingVerticalGraphPoint_coord0]
  linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint f x‖]

theorem half_trace (hp : 0 < ρ) (hsml : 4*ρ < 1) (tail plateau f : ℝ × ℝ → ℝ) :
    collarImage ρ (articlePregluingThreeStageInterpolation ρ tail plateau f) ∩
      {X | (4*ρ)^2 ≤ halfProjectedSq X} = range (outerArc ρ f) := by
  ext X
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    simp only [mem_ofPred_eq,half_project hp hsml _ hx] at h
    have e := le_antisymm hx.2.2 h
    obtain ⟨r,hr',φ,E⟩ := ray_surjective hp hx
    have er : r = 4*ρ := by
      rw [← E,ray_square] at e
      nlinarith [hr'.1]
    subst r
    refine ⟨φ,?_⟩
    unfold outerArc
    rw [E]
    exact congrArg sphereChart (outer_eq hp tail plateau f x e).symm
  · rintro ⟨φ,rfl⟩
    have hx : ray φ (4*ρ) ∈ halfCollar ρ := by
      refine ⟨mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc φ.property),?_⟩
      rw [ray_square]
      exact ⟨by nlinarith,le_rfl⟩
    unfold outerArc
    exact ⟨⟨_,hx,congrArg sphereChart (outer_eq hp _ _ _ _ (ray_square _ _))⟩,
      by simp only [mem_ofPred_eq,half_project hp hsml _ hx,ray_square,le_refl]⟩


include hc he hs hn hm ha hk hr hsmall in
theorem extended_cut (hb : |c| ≤ 1/24) :
    extendedPatch χ a k c ρ B gap outer ∩ {X | (4*ρ)^2 ≤ halfProjectedSq X} =
      range (outerArc ρ (outer 1)) ∪ range (outerArc ρ (outer (-1))) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have H : forcedPatch χ a k c ρ B ∩ {X | (4*ρ)^2 ≤ halfProjectedSq X} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨s,φ,hφ,hu,rfl⟩,h⟩
    let r := forcedFactor χ a k c s φ
    have hrp : 0 < r := by
      unfold r
      linarith [(abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1,
        mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
    have hd : 0 < sphereChartDenom (forcedHalf χ a k c B s φ) := by
      unfold sphereChartDenom
      rw [forced_first]
      have H := mul_le_of_le_one_left hrp.le (Real.cos_le_one φ)
      unfold r at H
      linarith [sq_nonneg ‖forcedHalf χ a k c B s φ‖]
    have e : articlePregluingVerticalGraphProjection (forcedHalf χ a k c B s φ) = ray φ r :=
      Prod.ext (forced_horizontal true χ a k 0 c B s φ).1 (forced_horizontal true χ a k 0 c B s φ).2
    change (4*ρ)^2 ≤ halfProjectedSq (sphereChart (forcedHalf χ a k c B s φ)) at h
    rw [halfProjectedSq,projectedSq,sphereChartInverse_leftInverse_of_denom_pos _ hd,e,
      ray_square] at h
    nlinarith [show r ≤ ρ from hu]
  simp only [extendedPatch,interpolant,union_inter_distrib_right,H,empty_union,half_trace hp hsmall]

/-- The relations identify just the two end copies of the angular space
with their prescribed locations in the cut sheets. -/
inductive endRelation {A : Type} (S : Set ExteriorAmbient) (l r : A → ExteriorAmbient) :
    (↥S ⊕ (Icc (0:ℝ) 1 × A)) → (↥S ⊕ (Icc (0:ℝ) 1 × A)) → Prop
  | left (φ : A) (x : S) (h : x.val = l φ) :
      endRelation S l r (.inl x) (.inr (⟨0,by simp⟩,φ))
  | right (φ : A) (x : S) (h : x.val = r φ) :
      endRelation S l r (.inl x) (.inr (⟨1,by simp⟩,φ))

section
variable {A : Type} [TopologicalSpace A]

def realizesAttachment (S P : Set ExteriorAmbient) (l r : A → ExteriorAmbient)
    (F : Icc (0:ℝ) 1 × A → ExteriorAmbient) : Prop :=
  ∃ e : Quot (endRelation S l r) ≃ₜ ↥(S ∪ P),
    (∀ x : S, (e (Quot.mk _ (.inl x))).val = x.val) ∧
    (∀ p, (e (Quot.mk _ (.inr p))).val = F p)

theorem attach_closed {S P : Set ExteriorAmbient} (hS : IsClosed S)
    {l r : A → ExteriorAmbient} {F : Icc (0:ℝ) 1 × A → ExteriorAmbient}
    (hF : IsClosedEmbedding F) (hP : range F = P)
    (hl : startEdge F = l) (hr' : endEdge F = r)
    (hi : P ∩ S = range r ∪ range l) :
    realizesAttachment S P l r F := by
  let R := endRelation S l r
  let g := Sum.elim (Subtype.val : S → ExteriorAmbient) F
  have hg (x) : g x ∈ S ∪ P := by
    cases x with
    | inl x => exact Or.inl x.property
    | inr p => exact Or.inr (hP ▸ mem_range_self (f := F) p)
  let f := (S ∪ P).codRestrict g hg
  have glue : ∀ x y, R x y → f x = f y := by
    intro x y h
    cases h with
    | left φ x e => exact Subtype.ext (e.trans (congrFun hl φ).symm)
    | right φ x e => exact Subtype.ext (e.trans (congrFun hr' φ).symm)
  let G := Quot.lift f glue
  have cross (x : S) (p) (h : x.val = F p) :
      Quot.mk R (.inl x) = Quot.mk R (.inr p) := by
    have hx : x.val ∈ P ∩ S := ⟨by rw [← hP]; exact ⟨p,h.symm⟩,x.property⟩
    rw [hi] at hx
    rcases hx with ⟨φ,e⟩ | ⟨φ,e⟩
    · have ep : p = (⟨1,by simp⟩,φ) :=
        hF.injective (h.symm.trans (e.symm.trans (congrFun hr' φ).symm))
      subst p
      exact Quot.sound (.right φ x e.symm)
    · have ep : p = (⟨0,by simp⟩,φ) :=
        hF.injective (h.symm.trans (e.symm.trans (congrFun hl φ).symm))
      subst p
      exact Quot.sound (.left φ x e.symm)
  have bij : Function.Bijective G := by
    constructor
    · intro u v
      obtain ⟨x,rfl⟩ := Quot.exists_rep u
      obtain ⟨y,rfl⟩ := Quot.exists_rep v
      intro h
      have e : g x = g y := congrArg Subtype.val h
      rcases x with x | x <;> rcases y with y | y
      · rw [show x = y from Subtype.ext e]
      · exact cross x y e
      · exact (cross y x e.symm).symm
      · rw [show x = y from hF.injective e]
    · rintro ⟨y,hy⟩
      rcases hy with h | h
      · exact ⟨Quot.mk _ (.inl ⟨y,h⟩),rfl⟩
      · rw [← hP] at h
        obtain ⟨p,rfl⟩ := h
        exact ⟨Quot.mk _ (.inr p),rfl⟩
  have cg : Continuous g := continuous_subtype_val.sumElim hF.continuous
  have cG : Continuous G := continuous_quot_lift glue (cg.codRestrict hg)
  have cl : IsClosedMap g := hS.isClosedEmbedding_subtypeVal.isClosedMap.sumElim hF.isClosedMap
  have clG : IsClosedMap G :=
    IsClosedMap.of_comp_surjective (isQuotientMap_quot_mk (r := R)).surjective
      continuous_quot_mk (cl.codRestrict hg)
  exact ⟨(Equiv.ofBijective G bij).toHomeomorphOfContinuousClosed cG clG,
    fun _ => rfl,fun _ => rfl⟩

/-- The sheet cut is only needed within a neighbourhood containing the patch.
Other distant parts of the sheets may project across the cut disk. -/
theorem attach_in_frame {S P U C : Set ExteriorAmbient} (hS : IsClosed S)
    (T : ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient)
    {l r : A → ExteriorAmbient} {F : Icc (0:ℝ) 1 × A → ExteriorAmbient}
    (hF : IsClosedEmbedding F) (hP : range F = P)
    (hl : startEdge F = l) (hr' : endEdge F = r)
    (hi : P ∩ C = range r ∪ range l) (hu : P ⊆ U)
    (hcut : ∀ X ∈ U, T X ∈ S → X ∈ C)
    (hleft : ∀ φ, T (l φ) ∈ S) (hright : ∀ φ, T (r φ) ∈ S) :
    realizesAttachment S (T '' P) (T ∘ l) (T ∘ r) (T ∘ F) := by
  refine attach_closed hS (T.toHomeomorph.isClosedEmbedding.comp hF)
    (by rw [range_comp,hP]) (congrArg (fun f => T ∘ f) hl)
    (congrArg (fun f => T ∘ f) hr') ?_
  rw [range_comp,range_comp,← image_union,← hi]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,hcut x (hu hx) hy⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rw [hi] at hx
    rcases hx with ⟨φ,rfl⟩ | ⟨φ,rfl⟩
    · exact hright φ
    · exact hleft φ

end

variable {S U : Set ExteriorAmbient} (hS : IsClosed S)
    (T : ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient)


include hc he hs hn hm ha hk hr hsmall hS in
theorem half_attach (hb : |c| ≤ 1/24)
    (hF : IsClosedEmbedding (extendedRectangle χ a k c ρ B gap outer))
    (hP : range (extendedRectangle χ a k c ρ B gap outer) =
      extendedPatch χ a k c ρ B gap outer)
    (hu : extendedPatch χ a k c ρ B gap outer ⊆ U)
    (hcut : ∀ X ∈ U, T X ∈ S → (4*ρ)^2 ≤ halfProjectedSq X)
    (hedge : ∀ d : ℝ, |d| = 1 → ∀ φ, T (outerArc ρ (outer d) φ) ∈ S) :
    realizesAttachment S (T '' extendedPatch χ a k c ρ B gap outer)
      (T ∘ outerArc ρ (outer (-1))) (T ∘ outerArc ρ (outer 1))
      (T ∘ extendedRectangle χ a k c ρ B gap outer) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  obtain ⟨hl,hu'⟩ := extendedRectangle_ends B gap outer χ a k c hp
  exact attach_in_frame hS T hF hP hl hu'
    (extended_cut hc he hs hn hm ha hk hr hsmall B gap outer hb) hu hcut
    (hedge _ (by norm_num)) (hedge _ abs_one)

end SteklovLean.Realization.Finite.BridgeScale
