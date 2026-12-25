module

public import SteklovLean.Realization.Finite.ArticleMatchedFullGraphs
public import SteklovLean.Realization.Finite.ArticleNestedCuts
public import SteklovLean.Realization.Finite.ArticleSheetInterior

@[expose] public section

/-! Periods on the actual vertically cut sheets of the doubling. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open ForceBallField
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}

theorem fullGraphs.frontier_local (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < τ) (i : Fin 2) (j : U) :
    LocallyPathConnectedSpace ↥(frontier (removedRegion A τ d i (.inl j))) := by
  have cov : IsCoveringMap ((↑) : ℝ → Real.Angle) :=
    AddCircle.isCoveringMap_coe (2 * Real.pi)
  have q := cov.isOpenMap.isQuotientMap cov.continuous
    (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩)
  have hl := q.locallyPathConnectedSpace
  obtain ⟨g,_,hg,_,_,_,he,_⟩ := h hc hc1 i j
  rw [← he,← range_comp]
  have hR : Continuous (fullRay (4*Real.sqrt τ)) :=
    (continuous_const.mul Real.Angle.continuous_cos).prodMk
      (continuous_const.mul Real.Angle.continuous_sin)
  have cont : Continuous (g ∘ fullRay (4*Real.sqrt τ)) := by
    apply hg.comp_continuous hR
    intro φ
    apply fullCircle_subset (Real.sqrt_pos.mpr ht)
    rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
    exact mem_range_self _
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  exact (IsQuotientMap.of_surjective_continuous Set.rangeFactorization_surjective
    cont.rangeFactorization).locallyPathConnectedSpace

theorem vertical_periods (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hs : separateShells A τ) (he : exactHalfFrontier A τ d r)
    (hb : sheetBands A τ d) (hg : fullGraphs A τ d) (i : Fin 2)
    (hS : IsClosed (verticalSheets A τ d i)) :
    letI := cylinderFilledTopology (Real.artanh c)
    cutSheet (filledCut (verticalSheets A τ d i))
      (fun j : U => ofOriginal '' frontier (removedRegion A τ d i (.inl j))) := by
  let T := Real.artanh c
  let := cylinderFilledTopology T
  let X := Filling (M := HalfCylinder T) (J := Unit)
  let _ : CompactSpace X := cylinderFilled_compact T
  let _ : T2Space X := cylinderFilled_hausdorff T
  let f : HalfCylinder T → X := ofOriginal
  have hf : IsOpenEmbedding f := isOpenEmbedding_ofOriginal
    (cylinderSingleEndCharts T) (cylinderSingleEndRadii T)
    (cylinderSingleEndGeometry T).radius_pos (cylinderSingleEndGeometry T).target_eq
  let D := removedRegion A τ d i
  let S := verticalSheets A τ d i
  have sub (j) : closure (D j) ⊆ {q | centreDistance (seamPole A j) q ≤ 16*Real.sqrt τ} :=
    fun _ h => le_trans (removedRegion_outer hc hc1 ht hb hs i j h)
      (show 15 * Real.sqrt τ ≤ 16 * Real.sqrt τ by linarith [Real.sqrt_pos.mpr ht])
  refine embedded_cuts hf S (⋃ j, D (.inr j))ᶜ (fun j => D (.inl j))
    (filled_half_cut_contractible hc hc1 ht hs he i hS) hS ?_ ?_ ?_ ?_ ?_
    (hg.frontier_local hc hc1 ht i)
  · intro x hx hx'
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
    exact hj.2 hx
  · intro j
    exact (verticalDomain_cocompact hc hc1 A (Real.sqrt_pos.mpr ht)
      (doublingSheets τ d A i)).of_isClosed_subset isClosed_closure
      (closure_mono (fun _ hx => hx.2))
  · intro j k hjk
    exact (hs (show (Sum.inl j : U ⊕ V) ≠ .inl k from fun e => hjk (Sum.inl.inj e))).mono
      (sub _) (sub _)
  · intro x hx
    apply or_iff_not_imp_left.mpr
    intro h
    have m : x ∈ Sᶜ := h
    unfold S at m
    rw [verticalSheets_compl] at m
    obtain ⟨j|j,hj⟩ := mem_iUnion.mp m
    · exact ⟨j,hj⟩
    exact (hx (mem_iUnion.mpr ⟨j,hj⟩)).elim
  intro k
  let j : U ⊕ V := .inl k
  have ho : IsOpen (D j) :=
    (isOpen_lt (centreDistance_continuous hc hc1 _) continuous_const).inter hS.isOpen_compl
  change S ∩ closure (D j) = frontier (D j)
  rw [frontier,ho.interior_eq]
  ext q
  exact ⟨fun h => ⟨h.2,fun e => e.2 h.1⟩,fun h => ⟨by
    by_contra hn
    exact h.2 ⟨lt_of_le_of_lt (removedRegion_outer hc hc1 ht hb hs i j h.1)
      (show 15 * Real.sqrt τ < 16 * Real.sqrt τ by linarith [Real.sqrt_pos.mpr ht]),hn⟩,h.1⟩⟩

theorem matched_vertical_periods (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        letI := cylinderFilledTopology (Real.artanh (realizationCriticalParameter d))
        ∀ i : Fin 2, cutSheet (filledCut (verticalSheets A τ d i))
          (fun j : ZMod γ => ofOriginal '' frontier (removedRegion A τ d i (.inl j))) := by
  obtain ⟨_,_,H⟩ := matched_exactHalfFrontier γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [H,P,matched_sheet_bands γ b,matched_fullGraphs γ b,
    baseAway_separated (U := ZMod γ) (V := ZMod b) (half_pos (doublingSourceGamma_pos γ b))]
    with d h p bands graphs sep F hF
  obtain ⟨z,hz,he,hd,hd1,g,hs,_⟩ := graphs F hF
  obtain ⟨w,hw,_,_,hp,hv,_,_,_,hpol⟩ := p F hF
  obtain ⟨y,hy,_,hb⟩ := bands F hF
  obtain ⟨v,hv',_,hh⟩ := h F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst w y v
  refine ⟨z,hz,he,?_⟩
  intro A τ i
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hsep := sep _ hv A hpol
  have hS : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hc.1 hc.2 A _ _
      (hp i _ (baseAway_closed hc.1 hc.2 A _) hsep).1
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  exact vertical_periods hc.1 hc.2 ht hs hh hb g i hS

end SteklovLean.Realization.Finite.BridgeScale
