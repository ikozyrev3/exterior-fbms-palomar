module

public import SteklovLean.Realization.Finite.ArticlePolygonRimGaps

@[expose] public section

/-! Cyclic decomposition with moving signed cuts at the boundary marks. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

variable {b : ℕ} [NeZero b] {s t : ZMod b → ℝ}

/-- Endpoints are measured from the fixed polygon vertices. A shifted
cut need not contain the fixed vertex. -/
def shiftedCuts (s t : ZMod b → ℝ) :=
  ∀ j, -(polygonStep b / 2) < s j ∧ s j < t j ∧ t j < polygonStep b / 2

theorem shiftedCuts.unique (h : shiftedCuts s t) {j k : ZMod b} {x y : ℝ}
    (hx : x ∈ Icc (t j) (polygonStep b + s (j+1)))
    (hy : y ∈ Icc (t k) (polygonStep b + s (k+1)))
    (he : polygonRay j x = polygonRay k y) : j = k ∧ x = y := by
  have hp := polygonStep_pos b
  have h₁ : x-y < 2*polygonStep b := by
    linarith [hx.2,hy.1,(h (j+1)).2.1,(h (j+1)).2.2,(h k).1,(h k).2.1]
  have h₂ : -(2*polygonStep b) < x-y := by
    linarith [hx.1,hy.2,(h (k+1)).2.1,(h (k+1)).2.2,(h j).1,(h j).2.1]
  rcases le_or_gt (polygonStep b) (x-y) with e|e
  · have he' : polygonRay (j+1) (x-polygonStep b) = polygonRay k y := by
      rw [polygonRay_next,add_sub_cancel,he]
    obtain ⟨rfl,ey⟩ := polygonRay_unique he' (by linarith) (by linarith)
    linarith [hx.2,hy.1,(h (j+1)).2.1]
  rcases le_or_gt (x-y) (-polygonStep b) with e'|e'
  · have he' : polygonRay (k+1) (y-polygonStep b) = polygonRay j x := by
      rw [polygonRay_next,add_sub_cancel,he]
    obtain ⟨rfl,ex⟩ := polygonRay_unique he' (by linarith) (by linarith)
    linarith [hy.2,hx.1,(h (k+1)).2.1]
  exact polygonRay_unique he e' e

theorem shiftedCuts.geometry (h : shiftedCuts s t) :
    (∀ j, IsCompact (polygonGap s t j) ∧ IsPathConnected (polygonGap s t j)) ∧
    Pairwise fun j k => Disjoint (polygonGap s t j) (polygonGap s t k) := by
  constructor
  · intro j
    have hc : Continuous (polygonRay j) := by unfold polygonRay; fun_prop
    exact ⟨isCompact_Icc.image hc,((convex_Icc _ _).isPathConnected
      (nonempty_Icc.mpr (by linarith [(h j).2.2,(h (j+1)).1]))).image hc⟩
  intro j k hjk
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact hjk (h.unique hx hy he.symm).1

theorem shiftedCuts.cover (h : shiftedCuts s t) (θ : Real.Angle) :
    θ ∈ ⋃ j, polygonGap s t j ↔ ∀ k, θ ∉ polygonRay k '' Ioo (s k) (t k) := by
  have hp := polygonStep_pos b
  constructor
  · intro hθ k hk
    obtain ⟨j,x,⟨hx,hx'⟩,rfl⟩ := mem_iUnion.mp hθ
    obtain ⟨y,⟨hy,hy'⟩,he⟩ := hk
    rcases lt_or_ge x (polygonStep b/2) with hxl|hxl
    · obtain ⟨rfl,rfl⟩ := polygonRay_unique he (by linarith [(h k).1])
        (by linarith [(h k).2.2,(h j).1,(h j).2.1])
      exact hy'.not_ge hx
    · have e : polygonRay k y = polygonRay (j+1) (x - polygonStep b) := by
        rw [polygonRay_next,add_sub_cancel,he]
      obtain ⟨rfl,rfl⟩ := polygonRay_unique e
        (by linarith [(h k).1,(h (j+1)).2.1,(h (j+1)).2.2]) (by linarith [(h k).2.2])
      linarith
  · intro hθ
    obtain ⟨j,x,⟨hx,hx'⟩,rfl⟩ := polygonRay_cover b θ
    rcases lt_or_ge x (t j) with e|e
    · have hxs : x ≤ s j := le_of_not_gt fun he => hθ j ⟨x,⟨he,e⟩,rfl⟩
      refine mem_iUnion.mpr ⟨j-1,polygonStep b+x,⟨by linarith [(h (j-1)).2.2],?_⟩,?_⟩
      · rw [sub_add_cancel]; linarith
      · rw [← polygonRay_next,sub_add_cancel]
    rcases le_or_gt x (polygonStep b+s (j+1)) with f|f
    · exact mem_iUnion.mpr ⟨j,x,⟨e,f⟩,rfl⟩
    have ht : t (j+1) ≤ x-polygonStep b := le_of_not_gt fun he =>
      hθ (j+1) ⟨x-polygonStep b,⟨by linarith,he⟩,by rw [polygonRay_next,add_sub_cancel]⟩
    exact mem_iUnion.mpr ⟨j+1,x-polygonStep b,⟨ht,by linarith [(h (j+1+1)).1]⟩,
      by rw [polygonRay_next,add_sub_cancel]⟩

variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}

theorem rimIntervals.retained_far {h : collarAtlas A τ d r} (he : rimIntervals h)
    (ht : 0 < τ) (i : Fin 2)
    (hfull : ∀ k θ, 16*Real.sqrt τ ≤ centreDistance (A.fullPole k).val (boundaryCylinderPoint c θ)) :
    ∃ s t : V → ℝ, (∀ j, s j ∈ Ioo (-Real.pi) 0 ∧ t j ∈ Ioo 0 Real.pi ∧
      h.source i j (collarRay (Real.sqrt τ) (sideAngle false)) =
        angularRay (seamPole A (.inr j)) (s j) ∧
      h.source i j (collarRay (Real.sqrt τ) (sideAngle true)) =
        angularRay (seamPole A (.inr j)) (t j)) ∧
    ∀ θ : Real.Angle, boundaryCylinderPoint c θ ∈ verticalSheets A τ d i ↔
      ∀ j, (θ - (show Real.Angle from A.boundaryAngle j)).toReal ∉ Ioo (s j) (t j) := by
  choose s hs t ht' H using he i
  refine ⟨s,t,fun j => ⟨hs j,ht' j,(H j).1,(H j).2.1⟩,?_⟩
  intro θ
  have eq (j : V) : boundaryCylinderPoint c θ ∈ removedRegion A τ d i (.inr j) ↔
      (θ - (show Real.Angle from A.boundaryAngle j)).toReal ∈ Ioo (s j) (t j) := by
    let φ : Real.Angle := A.boundaryAngle j
    have e : angularRay (seamPole A (.inr j)) (θ - φ).toReal = boundaryCylinderPoint c θ :=
      Prod.ext rfl (show φ + (((θ - φ).toReal : ℝ) : Real.Angle) = θ by
        rw [Real.Angle.coe_toReal,add_comm,sub_add_cancel])
    rw [← e]
    exact (H j).2.2 _ ⟨(Real.Angle.neg_pi_lt_toReal _).le,Real.Angle.toReal_le_pi _⟩
  constructor
  · exact fun hq j hj => ((eq j).mpr hj).2 hq
  intro hn
  by_contra hq
  have far (j : U ⊕ V) : 16*Real.sqrt τ ≤
      centreDistance (seamPole A j) (boundaryCylinderPoint c θ) := by
    cases j with
    | inl k => exact hfull k θ
    | inr j => exact le_of_not_gt fun hj => hn j ((eq j).mp ⟨hj,hq⟩)
  exact hq ⟨fun j => le_trans (by linarith [Real.sqrt_pos.mpr ht]) (far j),
    mem_iInter.mpr fun j => Or.inl (far j)⟩

variable {D : FiniteDoublingData c U (ZMod b)}

def shiftedRim (h : collarAtlas D τ d r) (i : Fin 2) :=
  ∃ s t : ZMod b → ℝ, shiftedCuts s t ∧
    parameterRim D τ d i = ⋃ j, polygonGap s t j ∧
    ∀ j, h.source i j (collarRay (Real.sqrt τ) (sideAngle true)) =
      boundaryCylinderPoint c (polygonRay j (t j)) ∧
      h.source i (j+1) (collarRay (Real.sqrt τ) (sideAngle false)) =
      boundaryCylinderPoint c (polygonRay j (polygonStep b + s (j+1)))

theorem rimIntervals.shifted {h : collarAtlas D τ d r} (he : rimIntervals h)
    (ht : 0 < τ) (hn : 1/4 ≤ neckScale c) (hs : Real.sqrt τ ≤ polygonStep b/2880)
    (hfull : ∀ k θ, 16*Real.sqrt τ ≤ centreDistance (D.fullPole k).val (boundaryCylinderPoint c θ))
    (u : ZMod b → ℝ) (hu : ∀ j, |u j| ≤ polygonStep b/8)
    (ha : ∀ j, (D.boundaryAngle j : Real.Angle) = polygonRay j (u j)) (i : Fin 2) :
    shiftedRim h i := by
  obtain ⟨s,t,H,E⟩ := he.retained_far ht i hfull
  let S := fun j => u j + s j
  let T := fun j => u j + t j
  have small : shiftedCuts S T := by
    intro j
    obtain ⟨⟨hl,hl'⟩,⟨hr,hr'⟩,es,et⟩ := H j
    have L := h.corner_angle_bound hn ht i j false ⟨hl,by linarith⟩ es
    have R := h.corner_angle_bound hn ht i j true ⟨by linarith,hr'.le⟩ et
    have hp := polygonStep_pos b
    unfold S T
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hu j)
    constructor
    · linarith [(abs_le.mp L).1]
    exact ⟨by linarith,by linarith [(abs_le.mp R).2]⟩
  have ray (j : ZMod b) (x : ℝ) :
      polygonRay j (u j+x) = (D.boundaryAngle j : Real.Angle) + (x : AddCircle (2*Real.pi)) := by
    rw [ha]
    unfold polygonRay
    rw [AddCircle.coe_add,add_assoc]
  refine ⟨S,T,small,?_,?_⟩
  · ext θ
    rw [small.cover,show θ ∈ parameterRim _ _ _ _ ↔ _ from E θ]
    refine forall_congr' fun j => not_congr ?_
    let φ : Real.Angle := D.boundaryAngle j
    change (θ-φ).toReal ∈ Ioo (s j) (t j) ↔ _
    constructor
    · intro hx
      refine ⟨u j+(θ-φ).toReal,⟨add_lt_add_right hx.1 _,add_lt_add_right hx.2 _⟩,?_⟩
      rw [ray]
      change φ + (((θ-φ).toReal : ℝ) : Real.Angle) = θ
      rw [Real.Angle.coe_toReal,add_comm,sub_add_cancel]
    · rintro ⟨x,⟨hl,hr⟩,rfl⟩
      have hy : x-u j ∈ Ioo (s j) (t j) := by
        unfold S at hl
        unfold T at hr
        exact ⟨by linarith,by linarith⟩
      have ex : polygonRay j x = φ + ((x-u j : ℝ) : Real.Angle) := by
        have E := ray j (x-u j)
        rw [add_sub_cancel] at E
        exact E
      rw [ex,add_sub_cancel_left,Real.Angle.toReal_coe_eq_self_iff.mpr
        ⟨(H j).1.1.trans hy.1,(hy.2.trans (H j).2.1.2).le⟩]
      exact hy
  intro j
  rw [← polygonRay_next,(H j).2.2.2,(H (j+1)).2.2.1]
  unfold S T
  rw [ray,ray]
  exact ⟨rfl,rfl⟩

end SteklovLean.Realization.Finite.BridgeScale
