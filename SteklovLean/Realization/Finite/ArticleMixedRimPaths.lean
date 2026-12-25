module

public import SteklovLean.Realization.Finite.ArticlePolygonRimPaths
public import SteklovLean.Realization.Finite.ArticlePolygonSheetEmbedding
public import SteklovLean.Realization.Finite.ArticleShiftedSectors

@[expose] public section

noncomputable section
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {b : ℕ} [NeZero b] {U : Type} [Fintype U] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U (ZMod b)}

theorem verticalFamily_rims (h : IsClosedEmbedding (verticalFamily A τ d)) :
    (∀ i, ContinuousOn (rimMap A τ d i) (parameterRim A τ d i) ∧
      InjOn (rimMap A τ d i) (parameterRim A τ d i)) ∧
    Disjoint (rimMap A τ d 0 '' parameterRim A τ d 0)
      (rimMap A τ d 1 '' parameterRim A τ d 1) := by
  let g (i : Fin 2) (x : parameterRim A τ d i) : Σ j, ↥(verticalSheets A τ d j) :=
    ⟨i,⟨boundaryCylinderPoint c x.val,x.property⟩⟩
  constructor
  · intro i
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous (g i) := by
        have cm : Continuous (Sigma.mk (β := fun j => ↥(verticalSheets A τ d j)) i) := continuous_sigmaMk
        apply cm.comp (f := fun x : parameterRim A τ d i =>
          (⟨boundaryCylinderPoint c x.val,x.property⟩ : verticalSheets A τ d i))
        exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
      exact Continuous.comp (f := g i) (g := verticalFamily A τ d) h.continuous hg
    intro x hx y hy he
    have eq : g i ⟨x,hx⟩ = g i ⟨y,hy⟩ := h.injective he
    exact congrArg (fun p => p.2.val.2) eq
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have eq : g 1 ⟨y,hy⟩ = g 0 ⟨x,hx⟩ := h.injective he
  exact one_ne_zero (congrArg Sigma.fst eq)

def mixedChain (h : collarAtlas A τ d r) (i : Fin 2)
    (R : ZMod b → Set ExteriorAmbient) :=
  rimMap A τ d i '' parameterRim A τ d i =
    ⋃ j, R j ∧
  (∀ j, IsCompact (R j) ∧ IsPathConnected (R j) ∧
    h.arc i j (sideAngle true) ∈ R j ∧ h.arc i (j+1) (sideAngle false) ∈ R j) ∧
  Pairwise fun j k => Disjoint (R j) (R k)

def mixedPaths (h : collarAtlas A τ d r) (i : Fin 2)
    (R : ZMod b → Set ExteriorAmbient) :=
  ∀ j, ∃ p : Path (h.arc i j (sideAngle true)) (h.arc i (j+1) (sideAngle false)),
    Function.Injective p ∧ range p = R j

theorem shiftedRim.paths {h : collarAtlas A τ d r} {i : Fin 2}
    (ho : shiftedRim h i) (hv : IsClosedEmbedding (verticalFamily A τ d)) :
    ∃ R, mixedChain h i R ∧ mixedPaths h i R := by
  obtain ⟨hc,hi⟩ := (verticalFamily_rims hv).1 i
  obtain ⟨s,t,hs,e,H⟩ := ho
  obtain ⟨hg,hd⟩ := hs.geometry
  let f := rimMap A τ d i
  have sub (j) : polygonGap s t j ⊆ parameterRim A τ d i := by
    rw [e]
    exact subset_iUnion _ j
  have paths : mixedPaths h i (fun j => f '' polygonGap s t j) := by
    intro j
    let I := Icc (t j) (polygonStep b + s (j+1))
    have hl : t j < polygonStep b + s (j+1) := by linarith [(hs j).2.2,(hs (j+1)).1]
    have hm : MapsTo (polygonRay j) I (parameterRim A τ d i) :=
      fun x hx => sub j ⟨x,hx,rfl⟩
    have cont : Continuous (polygonRay j) := by unfold polygonRay; fun_prop
    have inj : InjOn (f ∘ polygonRay j) I := fun _ hx _ hy he =>
      (hs.unique hx hy (hi (hm hx) (hm hy) he)).2
    obtain ⟨p,hp,ep⟩ := interval_image_path hl _ (hc.comp cont.continuousOn hm) inj
    rw [image_comp] at ep
    unfold collarAtlas.arc collarAtlas.sheet
    rw [(H j).1,(H j).2]
    exact ⟨p,hp,ep⟩
  refine ⟨_,⟨by rw [e,image_iUnion],?_,?_⟩,paths⟩
  · intro j
    obtain ⟨p,_,ep⟩ := paths j
    change range p = f '' polygonGap s t j at ep
    refine ⟨(hg j).1.image_of_continuousOn (hc.mono (sub j)),
      (hg j).2.image' (hc.mono (sub j)),?_,?_⟩
    · rw [← ep]; exact ⟨0,p.source⟩
    · rw [← ep]; exact ⟨1,p.target⟩
  intro j k hjk
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  obtain rfl := hi (sub k hy) (sub j hx) eq
  exact disjoint_left.mp (hd hjk) hx hy

end SteklovLean.Realization.Finite.BridgeScale
