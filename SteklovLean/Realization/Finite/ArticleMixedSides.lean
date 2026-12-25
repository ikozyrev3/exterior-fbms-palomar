module

public import SteklovLean.Realization.Finite.ArticleMixedAttachment

@[expose] public section

noncomputable section
open Set Topology
namespace SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}
variable {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}

theorem mixedAttachment.halfEmbedding (h : mixedAttachment A τ d G F) :
    IsClosedEmbedding (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F) := by
  have hc (j : V) : Continuous (F j) := by
    let g : Icc (0:ℝ) 1 × bridgeAngles (U := U) (.inr j) →
        Icc (0:ℝ) 1 × (Σ i : U ⊕ V, bridgeAngles i) := fun p => (p.1,⟨.inr j,p.2⟩)
    have hg : Continuous g := continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
    exact h.1.continuous.comp hg
  apply (bridgeFamily_continuous (A := fun _ : V => ↥coreAngles) F hc).isClosedEmbedding
  rintro ⟨u,⟨j,x⟩⟩ ⟨v,⟨k,y⟩⟩ e
  have eq : (u,(⟨.inr j,x⟩ : Σ i : U ⊕ V, bridgeAngles i)) =
      (v,(⟨.inr k,y⟩ : Σ i : U ⊕ V, bridgeAngles i)) := h.1.injective e
  obtain rfl : j = k := Sum.inr.inj (congrArg (fun p => p.2.1) eq)
  obtain rfl : u = v := congrArg Prod.fst eq
  have ex : x = y := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd eq)).2
  rw [ex]

theorem realizesAttachment.edge_only {D : Type} [TopologicalSpace D]
    {S P : Set ExteriorAmbient} {l r : D → ExteriorAmbient}
    {H : Icc (0:ℝ) 1 × D → ExteriorAmbient}
    (h : realizesAttachment S P l r H) (p) (hp : H p ∈ S) : p.1.val = 0 ∨ p.1.val = 1 := by
  obtain ⟨e,el,er⟩ := h
  let f : ↥S ⊕ (Icc (0:ℝ) 1 × D) → Prop :=
    Sum.elim (fun _ => True) (fun q => q.1.val = 0 ∨ q.1.val = 1)
  have glue : ∀ u v, endRelation S l r u v → f u = f v := by
    intro u v huv
    cases huv <;> simp [f]
  have eq := e.injective (show e (Quot.mk _ (.inl ⟨H p,hp⟩)) = e (Quot.mk _ (.inr p)) from
    Subtype.ext ((el _).trans (er p).symm))
  exact Eq.mp (congrArg (Quot.lift f glue) eq) trivial

theorem mixedAttachment.side_contact (hm : mixedAttachment A τ d G F)
    {h : collarAtlas A τ d r}
    (ha : ∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j)
    (k : V) (a : Bool) (X : ExteriorAmbient) (hx : X ∈ retainedSheets A τ d)
    (hp : X ∈ range (rectangleSide (F k) a)) :
    X = h.arc 0 k (sideAngle a) ∨ X = h.arc 1 k (sideAngle a) := by
  obtain ⟨t,rfl⟩ := hp
  rcases hm.2.edge_only (t,⟨.inr k,sideAngle a⟩) hx with e|e
  · obtain rfl : t = 0 := Subtype.ext e
    exact Or.inl (congrFun (ha k).1 _)
  · obtain rfl : t = 1 := Subtype.ext e
    exact Or.inr (congrFun (ha k).2 _)

end SteklovLean.Realization.Finite.BridgeScale
