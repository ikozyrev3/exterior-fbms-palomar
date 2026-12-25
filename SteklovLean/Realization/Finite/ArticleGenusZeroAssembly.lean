module

public import SteklovLean.Realization.Finite.ArticleHalfFamily
public import SteklovLean.Realization.Finite.ArticleVerticalConnected

@[expose] public section

/-! Topology of the two-sheet assembly with only boundary bridges. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open CompactComplementEnds ForceBallField
set_option maxHeartbeats 600000

theorem genusZero_assembly (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ K : ℝ, 0 < K → ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∃ h : collarAtlas A τ d r, ∀ D : HalfInputs (ZMod b), D.valid h K →
        let F := D.patch h
        let M := retainedSheets A τ d ∪ ⋃ j, range (F j)
        IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) ∧
        (∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j) ∧
        IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 ∧
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) := by
  obtain ⟨r,hr,H⟩ := genusZero_halfFamily b
  refine ⟨r,hr,fun K hK => ?_⟩
  filter_upwards [H K hK,genusZero_vertical_connected b,genusZero_vertical_union b,
    genusZero_rimIncidence b] with d h hc hu hs A τ
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  intro D hv F M
  obtain ⟨emb,hedge,att⟩ := ha D hv
  have cont (j : ZMod b) : Continuous (F j) := by
    let g : coreRectangle → Icc (0:ℝ) 1 × (Σ _ : ZMod b, ↥coreAngles) := fun p => (p.1,⟨j,p.2⟩)
    have hg : Continuous g := continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
    have hcomp := emb.continuous.comp hg
    exact hcomp
  let P : Fin 0 ⊕ ZMod b → Set ExteriorAmbient := Sum.elim Fin.elim0 (fun j => range (F j))
  have E : verticalUnion A τ d P = M := by
    apply congrArg (retainedSheets A τ d ∪ ·)
    ext x
    simp only [mem_iUnion]
    exact ⟨by rintro ⟨j|j,hj⟩; exact Fin.elim0 j; exact ⟨j,hj⟩,
      fun ⟨j,hj⟩ => ⟨.inr j,hj⟩⟩
  have top := hu P (Sum.rec (fun j => Fin.elim0 j) (fun j => isCompact_range (cont j)))
  change IsClosed (verticalUnion A τ d P) ∧ Nat.card (SourceEnd ↥(verticalUnion A τ d P)) = 2 at top
  rw [E] at top
  refine ⟨emb,hedge,top.1,?_,top.2,att⟩
  let S (i : Fin 2) := outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) ''
    verticalSheets A τ d i
  let _ : PathConnectedSpace coreAngles := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by constructor <;> linarith [Real.pi_pos]⟩)
  let _ : PathConnectedSpace (Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by simp⟩)
  let φ : coreAngles := ⟨0,by constructor <;> linarith [Real.pi_pos]⟩
  have hr' := Real.sqrt_pos.mpr (genusZeroWaist_pos b d)
  have hy : collarRay (Real.sqrt τ) φ ∈ collarArc (Real.sqrt τ) := by
    rw [← collarRay_range hr']
    exact mem_range_self _
  have mem (i : Fin 2) (j : ZMod b) : a.arc i j φ ∈ S i :=
    ⟨_,(a.source_retained (genusZeroWaist_pos b d) hs.1 i j (collarRay_mem hr' φ)).mpr hy.2,rfl⟩
  have left (j) : (S 0 ∩ range (F j)).Nonempty :=
    ⟨a.arc 0 j φ,mem 0 j,_,congrFun (hedge j).1 φ⟩
  have right (j) : (S 1 ∩ range (F j)).Nonempty :=
    ⟨a.arc 1 j φ,mem 1 j,_,congrFun (hedge j).2 φ⟩
  refine assembly_pathConnected (A := fun _ : ZMod b => ↥coreAngles) F (n := 1) S
    (fun i => (hc i).2) (fun j => isPathConnected_range (cont j)) (fun j => ⟨0,left j⟩) ?_
  intro i
  fin_cases i
  exact ⟨0,left 0,right 0⟩

end SteklovLean.Realization.Finite.BridgeScale
