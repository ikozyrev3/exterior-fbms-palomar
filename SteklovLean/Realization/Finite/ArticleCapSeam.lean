module

public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.Realization.Finite.ArticleSeamDescent
public import SteklovLean.Realization.Finite.InjectiveBoundaryAttachment

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

theorem attachment_strip {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] (l : B → X) (r : B → Y) (hl : Function.Injective l)
    (hr : Function.Injective r) {f : seamHalf × A → X} {g : seamHalf × A → Y}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : ∀ a, ∃ b, l b = f (seamOrigin,a) ∧ r b = g (seamOrigin,a))
    (hs : ∀ b, l b ∈ range f ∨ r b ∈ range g →
      ∃ a, l b = f (seamOrigin,a) ∧ r b = g (seamOrigin,a)) :
    ∃ e : seamInterval × A → BoundaryAttachment.Space l r hl hr, IsOpenEmbedding e ∧
      (∀ t a, e (seamNegative t,a) = BoundaryAttachment.original l r hl hr (f (t,a))) ∧
      (∀ t a, e (seamPositive t,a) = BoundaryAttachment.attached l r hl hr (g (t,a))) := by
  let R := BoundaryAttachment.Rel l r
  have H : IsOpenEmbedding (Sum.map f g) :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hf.continuous.sumMap hg.continuous,Sum.map_injective.mpr ⟨hf.injective,hg.injective⟩,
       hf.isOpenMap.sumMap hg.isOpenMap⟩
  have cross (s t : seamHalf) (a b : A) (e : (seamNegative s,a) = (seamPositive t,b)) :
      Quot.mk R (.inl (f (s,a))) = Quot.mk R (.inr (g (t,b))) := by
    have es : -s.val = t.val := congrArg (fun p => p.1.val) e
    have ha : a = b := congrArg Prod.snd e
    rw [ha,show s = seamOrigin from Subtype.ext (show s.val = 0 by linarith [s.property.1,t.property.1]),
      show t = seamOrigin from Subtype.ext (show t.val = 0 by linarith [s.property.1,t.property.1])]
    exact Quot.sound (h b)
  let F := Sum.map f g
  let q := Sum.elim (Prod.map seamNegative (@id A)) (Prod.map seamPositive id)
  let S (x y : X ⊕ Y) := (x ∉ range F ∧ y ∉ range F) ∨
    ∃ a b, F a = x ∧ F b = y ∧ q a = q b
  have refl (x) : S x x := by
    by_cases hx : x ∈ range F
    · obtain ⟨a,rfl⟩ := hx
      exact Or.inr ⟨a,a,rfl,rfl,rfl⟩
    exact Or.inl ⟨hx,hx⟩
  have pair (b) : S (.inl (l b)) (.inr (r b)) := by
    by_cases hb : l b ∈ range f ∨ r b ∈ range g
    · obtain ⟨a,ea,eb⟩ := hs b hb
      exact Or.inr ⟨.inl (seamOrigin,a),.inr (seamOrigin,a),congrArg Sum.inl ea.symm,
        congrArg Sum.inr eb.symm,Prod.ext (Subtype.ext (neg_zero : -(0:ℝ) = 0)) rfl⟩
    left
    constructor
    · rintro ⟨x|x,e⟩
      · exact hb (Or.inl ⟨x,Sum.inl.inj e⟩)
      cases e
    rintro ⟨x|x,e⟩
    · cases e
    exact hb (Or.inr ⟨x,Sum.inr.inj e⟩)
  obtain ⟨e,he,eq⟩ := seam_descent R H (seam_halves A) (by
    rintro (x|x) (y|y) rel
    · exact (show x = y from rel) ▸ refl (.inl x)
    · obtain ⟨b,rfl,rfl⟩ := rel
      exact pair b
    · obtain ⟨b,rfl,rfl⟩ := rel
      rcases pair b with hn|⟨a,d,ea,ed,eq⟩
      · exact Or.inl hn.symm
      exact Or.inr ⟨d,a,ed,ea,eq.symm⟩
    exact (show x = y from rel) ▸ refl (.inr x)) (by
    rintro (⟨s,a⟩|⟨s,a⟩) (⟨t,b⟩|⟨t,b⟩) he
    · have es : -s.val = -t.val := congrArg (fun p => p.1.val) he
      rw [show s = t from Subtype.ext (neg_injective es),show a = b from congrArg Prod.snd he]
    · exact cross s t a b he
    · exact (cross t s b a he.symm).symm
    have es : s.val = t.val := congrArg (fun p => p.1.val) he
    rw [show s = t from Subtype.ext es,show a = b from congrArg Prod.snd he])
  exact ⟨e,he,fun t a => eq (.inl (t,a)),fun t a => eq (.inr (t,a))⟩

end SteklovLean.Realization.Finite.BridgeScale
