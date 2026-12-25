module

public import SteklovLean.Realization.Finite.ArticleCollarAttachment
public import SteklovLean.Realization.Finite.ArticleSheetCuts

@[expose] public section

/-! Path connectivity from the actual vertical cut frontiers. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}
theorem verticalSheets_connected (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hb : sheetBands A τ d) (hs : separateShells A τ) (i : Fin 2)
    (hS : IsClosed (verticalSheets A τ d i))
    (he : ∀ j, IsPathConnected (frontier (removedRegion A τ d i j))) :
    IsPathConnected (verticalSheets A τ d i) := by
  let T := Real.artanh c
  let _ : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := fun x : ℝ => (x : Real.Angle))
      (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩) Real.Angle.continuous_coe
  let _ : PathConnectedSpace (Ici T) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ici T).isPathConnected ⟨T,mem_Ici.mpr le_rfl⟩)
  let S := verticalSheets A τ d i
  let D := removedRegion A τ d i
  have sub (j) : closure (D j) ⊆ {q | centreDistance (seamPole A j) q ≤ 16*Real.sqrt τ} :=
    fun _ h => le_trans (removedRegion_outer hc hc1 ht hb hs i j h)
      (show 15 * Real.sqrt τ ≤ 16 * Real.sqrt τ by linarith [Real.sqrt_pos.mpr ht])
  refine pathConnected_after_finite_cuts (fun j => closure (D j)) hS
    (fun _ => isClosed_closure) (fun j k hjk => (hs hjk).mono (sub j) (sub k)) ?_ ?_
  · have hf : S ∪ ⋃ j, closure (D j) = univ := by
      apply eq_univ_of_forall
      intro q
      by_cases h : ∃ j, centreDistance (seamPole A j) q < 16*Real.sqrt τ
      · obtain ⟨j,hj⟩ := h
        exact or_iff_not_imp_left.mpr fun hn => mem_iUnion.mpr ⟨j,subset_closure ⟨hj,hn⟩⟩
      · push Not at h
        exact Or.inl ⟨fun j => le_trans (by linarith [Real.sqrt_pos.mpr ht]) (h j),
          mem_iInter.mpr fun j => Or.inl (h j)⟩
    rw [hf]
    exact isPathConnected_univ
  · intro j
    have ho : IsOpen (D j) :=
      (isOpen_lt (centreDistance_continuous hc hc1 _) continuous_const).inter hS.isOpen_compl
    have eq : S ∩ closure (D j) = frontier (D j) := by
      rw [frontier,ho.interior_eq]
      ext q
      exact ⟨fun h => ⟨h.2,fun e => e.2 h.1⟩,fun h => ⟨by
        by_contra hn
        exact h.2 ⟨lt_of_le_of_lt (removedRegion_outer hc hc1 ht hb hs i j h.1)
          (show 15 * Real.sqrt τ < 16 * Real.sqrt τ by linarith [Real.sqrt_pos.mpr ht]),hn⟩,h.1⟩⟩
    rw [eq]
    exact he j

theorem halfFrontier_connected (ht : 0 < τ) (he : exactHalfFrontier A τ d r)
    (i : Fin 2) (j : V) : IsPathConnected (frontier (removedRegion A τ d i (.inr j))) := by
  obtain ⟨h,H⟩ := he
  have hr := Real.sqrt_pos.mpr ht
  let _ : PathConnectedSpace coreAngles := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by constructor <;> linarith [Real.pi_pos]⟩)
  rw [← (H i j).1,← collarRay_range hr,← range_comp]
  exact isPathConnected_range ((h.source_lipschitz i j).continuousOn.comp_continuous
    (by unfold collarRay ray; fun_prop) (collarRay_mem hr))

theorem genusZero_vertical_connected (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : Fin 2,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      IsPathConnected (verticalSheets A τ d i) ∧
      IsPathConnected (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) ''
        verticalSheets A τ d i) := by
  obtain ⟨r,_,H⟩ := genusZero_exactHalfFrontier b
  filter_upwards [H,genusZero_sheet_bands b,genusZero_rimIncidence b,genusZero_proper_cuts b,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d h hb hs hp he hd hd1 i A τ
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  have sep := he _ le_rfl A (fun i => Fin.elim0 i)
  have hS : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hc.1 hc.2 A _ _
      (hp.2 i _ (baseAway_closed hc.1 hc.2 A _) sep).1
  have ht := genusZeroWaist_pos b d
  have hc' := verticalSheets_connected hc.1 hc.2 ht hb hs.1 i hS
    (Sum.rec (fun j => Fin.elim0 j) (halfFrontier_connected ht h i))
  exact ⟨hc',hc'.image' (hp.2 i _ hS (fun q hq => sep q hq.1)).1⟩

end SteklovLean.Realization.Finite.BridgeScale
