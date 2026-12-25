module

public import SteklovLean.Realization.Finite.ArticleCapCollar
public import SteklovLean.Realization.Finite.ArticleCapPolar
public import SteklovLean.Realization.Finite.ArticleCapSeam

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


variable {N : Type} [TopologicalSpace N] [T2Space N] {D : Set N} {b : ℕ}

theorem finiteCap_seam (B : BoundaryCircleParametrization N b D)
    {x : N} (hx : x ∈ D) (he : rimChartAt (fun y => y ∈ D) x) :
    ∃ (V : Set ℝ) (_ : IsOpen V) (u : seamInterval × ↥V → FiniteBoundaryCap B),
      IsOpenEmbedding u ∧ finiteCapOriginal B x ∈ range u := by
  obtain ⟨V,hV,y,f,hf,hx',hD⟩ := he.collar hx
  let m (z : ↥V) : ↥D := ⟨f (seamOrigin,z),(hD _ _).mpr rfl⟩
  have hm : IsOpenEmbedding m := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      (hf.isEmbedding.comp (isEmbedding_prodMkRight seamOrigin)),?_⟩
    have eq : range m = Subtype.val ⁻¹' range f := by
      ext p
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨(seamOrigin,z),rfl⟩
      rintro ⟨⟨t,z⟩,e⟩
      have et := (hD t z).mp (e.symm ▸ p.property)
      subst t
      exact ⟨z,Subtype.ext e⟩
    rw [eq]
    exact hf.isOpen_range.preimage continuous_subtype_val
  let k := (boundaryCircleHomeomorph B).symm ∘ m
  have hk : IsOpenEmbedding k := (boundaryCircleHomeomorph B).symm.isOpenEmbedding.comp hm
  have ek (z) : B.map (k z) = f (seamOrigin,z) :=
    congrArg Subtype.val ((boundaryCircleHomeomorph B).apply_symm_apply (m z))
  let g := capStrip b ∘ Prod.map (id : seamHalf → seamHalf) k
  have hg : IsOpenEmbedding g := (capStrip_open b).comp (IsOpenEmbedding.id.prodMap hk)
  have eg (z) : g (seamOrigin,z) = finiteCapBoundary b (k z) := capStrip_zero b _
  have hs (p) (h : B.map p ∈ range f ∨ finiteCapBoundary b p ∈ range g) :
      ∃ z, B.map p = f (seamOrigin,z) ∧ finiteCapBoundary b p = g (seamOrigin,z) := by
    rcases h with ⟨⟨t,z⟩,e⟩ | ⟨⟨t,z⟩,e⟩
    · have et := (hD t z).mp (by exact B.range_eq.subset ⟨p,e.symm⟩)
      subst t
      rw [← B.injective ((ek z).trans e)]
      exact ⟨z,ek z,(eg z).symm⟩
    · have ep : (t,k z) = (seamOrigin,p) :=
        (capStrip_open b).injective (e.trans (capStrip_zero b p).symm)
      rw [← show k z = p from congrArg Prod.snd ep]
      exact ⟨z,ek z,(eg z).symm⟩
  obtain ⟨u,hu,el,_⟩ := attachment_strip B.map (finiteCapBoundary b) B.injective
    (finiteCapBoundary_injective b) hf hg (fun z => ⟨k z,ek z,(eg z).symm⟩) hs
  exact ⟨V,hV,u,hu,(seamNegative seamOrigin,y),(el _ _).trans (congrArg (finiteCapOriginal B) hx')⟩

end SteklovLean.Realization.Finite.BridgeScale
