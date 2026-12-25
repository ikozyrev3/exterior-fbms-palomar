module

public import SteklovLean.Realization.Finite.ArticleFullOutside
public import SteklovLean.Realization.Finite.ArticleOutsidePolar
public import SteklovLean.Realization.Finite.ArticleWideLocalization

@[expose] public section

noncomputable section
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}
variable {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
variable (h : fullGraphs A τ d) (a : collarAtlas A τ d r)
variable (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (hs : separateShells A τ)

theorem dependent_open_strip {X B J : Type} [TopologicalSpace X] [TopologicalSpace B]
    {Y : J → Type} [∀ j, TopologicalSpace (Y j)]
    (f : ∀ j, X × Y j → B) (hf : ∀ j, IsOpenEmbedding (f j))
    (hd : Pairwise fun j k => Disjoint (range (f j)) (range (f k))) :
    IsOpenEmbedding (fun p : X × (Σ j, Y j) => f p.2.1 (p.1,p.2.2)) := by
  let g : (Σ j : J, Y j × X) → B := fun p => f p.1 p.2.swap
  have hg (j : J) : IsOpenEmbedding (fun p : Y j × X => g ⟨j,p⟩) :=
    (hf j).comp (Homeomorph.prodComm (Y j) X).isOpenEmbedding
  have he : IsOpenEmbedding g := by
    refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨continuous_sigma (fun j => (hg j).continuous),?_,isOpenMap_sigma.mpr fun j => (hg j).isOpenMap⟩
    rintro ⟨j,x⟩ ⟨k,y⟩ e
    have ej : j = k := by
      by_contra ne
      exact disjoint_left.mp (hd ne) (mem_range_self x.swap) ⟨y.swap,e.symm⟩
    subst k
    exact congrArg (fun z => Sigma.mk j z) ((hg j).injective e)
  let u : X × (Σ j : J, Y j) ≃ₜ (Σ j : J, Y j × X) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  exact he.comp u.isOpenEmbedding

def bridgeRim : (Σ j : U ⊕ V, bridgeAngles j) → Prop
  | ⟨.inl _,_⟩ => False
  | ⟨.inr _,φ⟩ => |(φ : ↥coreAngles).val| = Real.pi/2

theorem mixed_sheet_strips {s : ℝ} (ho : openOutside A τ d s) (hu : fullOutside A τ d)
    (i : Fin 2) :
    ∃ f : seamHalf × (Σ j : U ⊕ V, bridgeAngles j) → (Σ k, ↥(verticalSheets A τ d k)),
      IsOpenEmbedding f ∧ (∀ p, f (seamOrigin,p) = mixedEdge h a hc hc1 ht hs i p) ∧
      (∀ p, (f p).1 = i) ∧
      ∀ t p, (((f (t,p)).2.val.1 : ℝ) = Real.artanh c ↔ bridgeRim p) := by
  obtain ⟨b,_,_,H⟩ := ho
  have hr := Real.sqrt_pos.mpr ht
  choose g hg eg bg using hu h hc hc1 ht i
  let f : ∀ j : U ⊕ V, seamHalf × bridgeAngles j → ↥(verticalSheets A τ d i)
    | .inl j => g j
    | .inr j => b.outside ht hs i j ∘ bandPolar hr
  have he (j) : IsOpenEmbedding (f j) := by
    cases j with
    | inl j => exact hg j
    | inr j => exact (H i j).1.comp (bandPolar_open hr)
  have bound (j) (p) : centreDistance (seamPole A j) (f j p).val ≤ 16*Real.sqrt τ := by
    cases j with
    | inl j => exact (bg j p).1
    | inr j =>
      exact (b.source_spec i j (outsideBand_wide (bandPolar hr p).property)).2.2.1.trans (by linarith)
  have hd : Pairwise fun j k => Disjoint (range (f j)) (range (f k)) := by
    intro j k ne
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,e⟩
    have hq := bound k q
    rw [e] at hq
    exact disjoint_left.mp (hs ne) (bound j p) hq
  have hi := IsOpenEmbedding.sigmaMk (σ := fun k => ↥(verticalSheets A τ d k)) (i := i)
  refine ⟨_,hi.comp (dependent_open_strip f he hd),?_,fun _ => rfl,?_⟩
  · rintro ⟨j|j,φ⟩
    · exact congrArg (fun z => Sigma.mk i z) (Subtype.ext (eg j φ))
    apply congrArg (fun z => Sigma.mk i z)
    apply Subtype.ext
    change b.source i j (bandPolar hr (seamOrigin,φ)).val = a.source i j (collarRay _ φ)
    rw [bandPolar_zero]
    exact b.agree i j a (collarRay_mem hr φ)
  rintro t ⟨j|j,φ⟩
  · exact iff_false_intro (ne_of_gt (bg j (t,φ)).2)
  exact ((H i j).2 (bandPolar hr (t,φ))).symm.trans (bandPolar_axis hr t φ)

end SteklovLean.Realization.Finite.BridgeScale
