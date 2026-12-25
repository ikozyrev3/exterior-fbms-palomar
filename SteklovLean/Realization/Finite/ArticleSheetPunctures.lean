module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.FraserSargentEndChart
public import SteklovLean.Realization.Finite.ArticleSheetEnds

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

variable {J : Type} [Finite J] {T : ℝ}
    (F : J → HalfCylinder T → ExteriorAmbient) (hF : ∀ i, IsClosedEmbedding (F i))
    (hd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    {C : Set ExteriorAmbient} (hC : IsCompact C)

def sheetTailMap (C : Set ExteriorAmbient) (u : ℝ) (i : J)
    (x : FraserSargentEndChart.tail T u) : ↥(sheetUnion F C) :=
  ⟨F i x.val,Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)⟩

include hF hd hC in
theorem sheetTailMap_open {u : ℝ} (hu : ∀ i q, F i q ∈ C → (q.1 : ℝ) ≤ u)
    (i : J) : IsOpenEmbedding (sheetTailMap F C u i) := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    ((hF i).isEmbedding.comp IsEmbedding.subtypeVal),?_⟩
  have eq : range (sheetTailMap F C u i) =
      (Subtype.val ⁻¹' sheetCore F C u)ᶜ ∩
      ((Subtype.val : ↥(sheetUnion F C) → ExteriorAmbient) ⁻¹'
        ⋃ j : {j // j ≠ i}, range (F j.val))ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨q,hq⟩,rfl⟩
      change u < (q.1 : ℝ) at hq
      constructor
      · rintro (h|h)
        · exact hq.not_ge (hu i q h)
        obtain ⟨j,p,hp,ep⟩ := mem_iUnion.mp h
        by_cases hji : j = i
        · subst j
          have e : p = q := (hF i).injective ep
          exact hq.not_ge (e ▸ hp)
        exact disjoint_left.mp (hd hji) ⟨p,ep⟩ (mem_range_self q)
      intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact disjoint_left.mp (hd j.property) hj (mem_range_self q)
    rintro ⟨hk,ho⟩
    rcases x.property with h|h
    · exact (hk (Or.inl h)).elim
    obtain ⟨j,p,ep⟩ := mem_iUnion.mp h
    have eji : j = i := by
      by_contra ne
      exact ho (mem_iUnion.mpr ⟨⟨j,ne⟩,p,ep⟩)
    subst j
    have hq : u < (p.1 : ℝ) := lt_of_not_ge fun hp => hk (Or.inr (mem_iUnion.mpr ⟨i,p,hp,ep⟩))
    exact ⟨⟨p,hq⟩,Subtype.ext ep⟩
  rw [eq]
  exact ((sheetCore_compact F hF hC u).isClosed.preimage continuous_subtype_val).isOpen_compl.inter
    ((isClosed_iUnion_of_finite (fun j : {j // j ≠ i} => (hF j.val).isClosed_range)).preimage
      continuous_subtype_val).isOpen_compl

theorem tail_puncture_chart {X : Type} [TopologicalSpace X] {u : ℝ} (hu : T ≤ u)
    {g : FraserSargentEndChart.tail T u → X} (hg : IsOpenEmbedding g) :
    ∃ p : OpenPartialHomeomorph X ℂ, p.source = range g ∧
      p.target = Metric.ball (0 : ℂ) (Real.exp (-u)) \ {0} ∧
      ∀ q, ‖p (g q)‖ = Real.exp (-(q.val.1 : ℝ)) := by
  let _ : Nonempty (FraserSargentEndChart.tail T u) :=
    ⟨⟨(⟨u+1,by change T ≤ u+1; linarith⟩,0),by change u < u+1; linarith⟩⟩
  let e := hg.toOpenPartialHomeomorph g
  let f := FraserSargentEndChart.tailInclusion T u hu
  let k := FraserSargentEndChart.chart T u hu
  have es : e.source = univ := hg.toOpenPartialHomeomorph_source g
  have et : e.target = range g := hg.toOpenPartialHomeomorph_target g
  have eq : k.source = f.target := by
    rw [FraserSargentEndChart.chart_source,FraserSargentEndChart.tailInclusion_target]
  have fs : f.source = univ := rfl
  have s : (f.trans k).source = univ := by
    rw [OpenPartialHomeomorph.trans_source,eq]
    exact eq_univ_of_forall fun x => ⟨fs.symm ▸ mem_univ _,f.map_source (fs.symm ▸ mem_univ _)⟩
  refine ⟨e.symm.trans (f.trans k),?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source,s,preimage_univ,inter_univ]
    exact et
  · rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,es,
      preimage_univ,inter_univ,OpenPartialHomeomorph.trans_target,← eq]
    exact (inter_eq_self_of_subset_left (fun _ hy => k.map_target hy)).trans
      (FraserSargentEndChart.chart_target T u hu)
  intro q
  have h : e.symm (g q) = q := hg.toOpenPartialHomeomorph_left_inv g
  rw [OpenPartialHomeomorph.trans_apply,h,OpenPartialHomeomorph.trans_apply]
  exact FraserSargentEndChart.norm_chart T u hu q.val q.property

end SteklovLean.Realization.Finite.BridgeScale
