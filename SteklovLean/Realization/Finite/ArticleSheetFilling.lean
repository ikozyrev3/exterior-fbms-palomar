module

public import SteklovLean.FinitePunctureCompactness
public import SteklovLean.FinitePunctureHausdorff
public import SteklovLean.Realization.Finite.ArticleSheetPunctures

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

variable {J : Type} [Fintype J] {T : ℝ}
    (F : J → HalfCylinder T → ExteriorAmbient) (hF : ∀ i, IsClosedEmbedding (F i))
    (hd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    {C : Set ExteriorAmbient} (hC : IsCompact C)

def sheetPunctures (M : Set ExteriorAmbient) (J : Type) [Fintype J] :=
  ∃ (p : J → OpenPartialHomeomorph (↥M) ℂ) (R : ℝ), 0 < R ∧
    (∀ i, (p i).target = Metric.ball (0 : ℂ) R \ {0}) ∧
    (Pairwise fun i j => Disjoint (p i).source (p j).source) ∧
    (∀ i, ∀ x ∈ (p i).source, 1 < ‖x.val‖) ∧
    PuncturesLieAtInfinity p (fun _ => R) ∧
    ∀ r : ℝ, 0 < r → IsCompact (truncatedCore p (fun _ => r))

include hF hd hC in
theorem sheetUnion_punctures : sheetPunctures (sheetUnion F C) J := by
  let M := sheetUnion F C
  obtain ⟨b,hb⟩ := sheetTime_bound F hF (hC.union (isCompact_closedBall (0 : ExteriorAmbient) 1))
  let u := max T b
  have hu (i q) (h : F i q ∈ C) : (q.1 : ℝ) ≤ u := (hb i q (Or.inl h)).trans (le_max_right _ _)
  choose p src tgt rad using fun i =>
    tail_puncture_chart (le_max_left T b) (sheetTailMap_open F hF hd hC hu i)
  refine ⟨p,Real.exp (-u),Real.exp_pos _,tgt,?_,?_,?_,?_⟩
  · intro i j ne
    rw [src,src]
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact disjoint_left.mp (hd ne) (mem_range_self x.val) ⟨y.val,congrArg Subtype.val e⟩
  · intro i x hx
    rw [src] at hx
    obtain ⟨q,rfl⟩ := hx
    apply lt_of_not_ge
    intro h
    have hq : F i q.val ∈ Metric.closedBall (0 : ExteriorAmbient) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact h
    exact (show u < (q.val.1 : ℝ) from q.property).not_ge
      ((hb i q.val (Or.inr hq)).trans (le_max_right _ _))
  · intro x i
    obtain ⟨a,ha⟩ := sheetTime_bound F hF (isCompact_closedBall x.val 1)
    let v := max a (u+1)
    refine ⟨Real.exp (-v),Real.exp_pos _,Real.exp_lt_exp.mpr (by
      linarith [show u+1 ≤ v from le_max_right _ _]),
      Subtype.val ⁻¹' Metric.ball x.val 1,Metric.isOpen_ball.preimage continuous_subtype_val,
      Metric.mem_ball_self one_pos,?_⟩
    intro y hy hy'
    rw [src] at hy'
    obtain ⟨q,rfl⟩ := hy'
    rw [rad,Real.exp_le_exp]
    exact neg_le_neg ((ha i q.val (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _))
  intro r hr
  let v := -Real.log r
  have hk' : IsCompact ((Subtype.val : ↥M → ExteriorAmbient) ⁻¹' sheetCore F C (max u v)) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
    · exact sheetCore_compact F hF hC _
    · rw [Subtype.range_coe]
      rintro x (h|h)
      · exact Or.inl h
      obtain ⟨i,q,_,rfl⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)
  apply hk'.of_isClosed_subset (isClosed_truncatedCore _ _)
  intro x hx
  rcases x.property with h|h
  · exact Or.inl h
  obtain ⟨i,q,e⟩ := mem_iUnion.mp h
  refine Or.inr (mem_iUnion.mpr ⟨i,q,?_,e⟩)
  rcases le_or_gt (q.1 : ℝ) u with hq|hq
  · exact hq.trans (le_max_left _ _)
  have eq : sheetTailMap F C u i ⟨q,hq⟩ = x := Subtype.ext e
  have h := hx i (by rw [src]; exact ⟨_,eq⟩)
  rw [← eq,rad,← Real.exp_log hr,Real.exp_le_exp] at h
  exact le_trans (by change (q.1 : ℝ) ≤ -Real.log r; linarith : (q.1 : ℝ) ≤ v) (le_max_right _ _)

end SteklovLean.Realization.Finite.BridgeScale
