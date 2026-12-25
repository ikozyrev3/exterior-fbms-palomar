module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.ArticleMatchedOriented
public import SteklovLean.Realization.Finite.DoublingSheetWindow

@[expose] public section

/-!
# The constructed doublings satisfy the hypotheses at the sheets

`matched_sheet_setting` and `genusZero_sheet_setting`: the reference data of the doubling with full bridges and
of the doubling without them lie in the window, and their surfaces have the properties `doublingSetting`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale ForceBallField FieldChord
open FraserSargentProperEmbedding (HalfCylinder)

/-- The surface with full and half bridges. -/
theorem matched_sheet_setting (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        mass A ≤ L ∧ (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
        nearCentres A τ d ∧
        ∀ {r : ℝ} (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (hu : 0 < realizationCriticalParameter d)
          (hu1 : realizationCriticalParameter d < 1) {G : ZMod γ → fullCylinder → ExteriorAmbient}
          {Q : ZMod b → RectMap}, (∀ i, h.attached hu hu1 i (G i)) →
          (∀ j, startEdge (Q j) = a.arc 0 j ∧ endEdge (Q j) = a.arc 1 j) → mixedAttachment A τ d G Q →
          doublingSetting A τ d (fun e => range (mixedBridge G Q e)) := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L,hL,bound⟩ := matched_normal_window γ b one_pos one_pos
  have hL3 : 0 < 3*L := by positivity
  obtain ⟨_,_,_,e,he,hdata⟩ := Classical.choose_spec (estimates γ b)
  obtain ⟨_,_,_,seam⟩ := matched_seam_gap γ b
  obtain ⟨ε₁,κ₁,hε₁,hκ₁,W⟩ := window_doublingSetting (U := ZMod γ) (V := ZMod b) gp hL3
  obtain ⟨ε₂,κ₂,hε₂,hκ₂,near⟩ := window_nearCentres (U := ZMod γ) (V := ZMod b) gp hL
  obtain ⟨ε₃,κ₃,hε₃,hκ₃,graphs⟩ := window_collarGraphs (U := ZMod γ) (V := ZMod b) (η := 1) gp one_pos
  obtain ⟨_,_,win⟩ := matched_normal_window γ b (δ := min (min ε₁ ε₂) (min ε₃ (1/120)))
    (κ := min κ₁ (min κ₂ κ₃)) (by positivity) (by positivity)
  refine ⟨3*L,hL3,?_⟩
  filter_upwards [bound,hdata,he.eventually_lt_const one_pos,seam,W,near,graphs,win,matched_vertical_embedding γ b]
    with d bound hdata he' seam W near graphs win emb F hF z hz A τ
  obtain ⟨hv,b₁,b₂,b₃,_⟩ := bound F hF z hz
  obtain ⟨_,_,_,_,_,hh,hs,sm,_,cut,_,hsep,_⟩ := win F hF z hz
  obtain ⟨z',hz',_,emb,_⟩ := emb F hF
  have ez : z' = z := Subtype.ext (hz'.trans hz.symm)
  subst ez
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp hs
  obtain ⟨s₁,s₁'⟩ := le_min_iff.mp s₁
  obtain ⟨s₂,s₂'⟩ := le_min_iff.mp s₂
  have ht : 0 < τ := referenceWaist_pos γ b d
  have mono {κ' : ℝ} (hk : min κ₁ (min κ₂ κ₃) ≤ κ') : smallWindow d τ κ' A := fun q h1 h2 =>
    (sm q h1 h2).trans (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
  have top := (seam F hF z' hz).1.1
  have hm : mass A ≤ 3*L := by unfold mass; linarith
  have pole : ∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1 := by
    intro k
    have hdev : ‖z'.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
      rw [hz]
      exact (hdata F hF).2.1
    have hq := (((doublingCoordinateDifference_abs_le z'.val
      (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 k).trans hdev).trans he'.le
    change |doublingOffset z'.val k - 0| ≤ 1 at hq
    change |realizationCriticalHeight d + doublingOffset z'.val k - realizationCriticalHeight d| ≤ 1
    simpa using hq
  have N : nearCentres A τ d := near _ hv A b₁ b₂ b₃ top s₁' (mono ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨hm,pole,N,?_⟩
  intro r h a hu hu1 G Q hg hq hatt
  obtain ⟨_,H⟩ := graphs _ hv A hh s₂ (mono ((min_le_right _ _).trans (min_le_right _ _))) cut r a
  have ret (k : Fin 2) (j) (φ) : h.circle hu hu1 k j φ ∈ retainedSheets A τ d := by
    obtain ⟨q,hq,_,e⟩ := h.circle_source hu hu1 ht k j φ
    exact mem_iUnion.mpr ⟨k,q,hq,e⟩
  obtain ⟨cl,dis,con⟩ := hatt.contact
    (by
      rintro ⟨j|j,φ⟩
      · exact (congrFun (hg j).2.1 φ).symm ▸ ret 0 j φ
      · exact (congrFun (hq j).1 φ).symm ▸ a.arc_retained ht hsep j 0 φ)
    (by
      rintro ⟨j|j,φ⟩
      · exact (congrFun (hg j).2.2.1 φ).symm ▸ ret 1 j φ
      · exact (congrFun (hq j).2 φ).symm ▸ a.arc_retained ht hsep j 1 φ)
  have circ := full_circle_radius N hu hu1 ht s₂' h
  have arcs (i j) := half_arc_radius hu hu1 ht s₂' a i j fun y hy => by
    exact ((H i j).2.2 y hy).1.trans_eq (one_mul _)
  refine W _ hv A hm pole top s₁ (mono (min_le_left _ _)) cut emb _ cl dis ?_
  rintro (j|j) X hX hX'
  · rcases con (.inl j) X hX hX' with ⟨φ,e⟩|⟨φ,e⟩
    · rw [e.trans (congrFun (hg j).2.1 φ)]
      exact circ 0 j φ
    · rw [e.trans (congrFun (hg j).2.2.1 φ)]
      exact circ 1 j φ
  · rcases con (.inr j) X hX hX' with ⟨φ,e⟩|⟨φ,e⟩
    · rw [e.trans (congrFun (hq j).1 φ)]
      exact arcs 0 j φ
    · rw [e.trans (congrFun (hq j).2 φ)]
      exact arcs 1 j φ

/-- The surface without full bridges. -/
theorem genusZero_sheet_setting (b : ℕ) [NeZero b] :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        let A := genusZeroNativeData b d
        let τ := genusZeroWaist b d
        mass A ≤ L ∧ nearCentres A τ d ∧
        ∀ {r : ℝ} (a : collarAtlas A τ d r) {Q : ZMod b → RectMap},
          IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) Q) →
          (∀ j, startEdge (Q j) = a.arc 0 j ∧ endEdge (Q j) = a.arc 1 j) →
          realizesAttachment (retainedSheets A τ d) (⋃ j, range (Q j))
            (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (Q p.1) p.2)
            (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (Q p.1) p.2)
            (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) Q) →
          doublingSetting A τ d (Sum.elim (fun k => Fin.elim0 k) fun j => range (Q j)) := by
  have gp := genusZeroGamma_pos b
  let L := |(-genusZeroGamma b)| + b + 1
  have hL : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  have hL3 : 0 < 3*L := by positivity
  obtain ⟨_,_,_,seam⟩ := genusZero_seam_gap b
  obtain ⟨ε₁,κ₁,hε₁,hκ₁,W⟩ := window_doublingSetting (U := Fin 0) (V := ZMod b) gp hL3
  obtain ⟨ε₂,κ₂,hε₂,hκ₂,near⟩ := window_nearCentres (U := Fin 0) (V := ZMod b) gp hL
  obtain ⟨ε₃,κ₃,hε₃,hκ₃,graphs⟩ := window_collarGraphs (U := Fin 0) (V := ZMod b) (η := 1) gp one_pos
  refine ⟨3*L,hL3,?_⟩
  filter_upwards [hlim,seam,W,near,graphs,genusZero_window_height b (δ := min (min ε₁ ε₂) (min ε₃ (1/120)))
    (κ := min κ₁ (min κ₂ κ₃)) (by positivity) (by positivity),genusZero_proper_cuts b,genusZero_rimIncidence b,
    genusZero_vertical_embedding b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hbg seam W near graphs w p rim emb hd hd1 A τ
  change 0 < d at hd
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp w.1
  obtain ⟨s₁,s₁'⟩ := le_min_iff.mp s₁
  obtain ⟨s₂,s₂'⟩ := le_min_iff.mp s₂
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have mono {κ' : ℝ} (hk : min κ₁ (min κ₂ κ₃) ≤ κ') : smallWindow d τ κ' A := fun q h1 h2 =>
    (w.2.2 q h1 h2).trans (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
  have b₁ : |A.background| ≤ L := hbg.le
  have b₂ : (∑ j, |A.boundaryWeight j|) ≤ L := by
    simp [A,genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  have b₃ : (∑ i, |A.fullWeight i|) ≤ L := by simpa [A,genusZeroNativeData] using hL.le
  have hm : mass A ≤ 3*L := by unfold mass; linarith
  have top := seam.1.1
  have N : nearCentres A τ d := near _ le_rfl A b₁ b₂ b₃ top s₁' (mono ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨hm,N,?_⟩
  intro r a Q bemb ends att
  obtain ⟨cl,dis,con⟩ := bridgeFamily_contact a ht rim.1 Q bemb ends att
  obtain ⟨_,H⟩ := graphs _ le_rfl A (fun k => Fin.elim0 k) s₂
    (mono ((min_le_right _ _).trans (min_le_right _ _))) p.2 r a
  refine W _ le_rfl A hm (fun k => Fin.elim0 k) top s₁ (mono (min_le_left _ _)) p.2 emb _ ?_ ?_ ?_
  · rintro (k|j)
    · exact Fin.elim0 k
    · exact cl j
  · rintro (k|j) (l|i) hne
    · exact Fin.elim0 k
    · exact Fin.elim0 k
    · exact Fin.elim0 l
    · exact dis fun e => hne (congrArg Sum.inr e)
  · rintro (k|j) X hX hX'
    · exact Fin.elim0 k
    · obtain ⟨k,φ,rfl⟩ := con j X hX hX'
      exact half_arc_radius hc.1 hc.2 ht s₂' a k j (fun y hy => by
        exact ((H k j).2.2 y hy).1.trans_eq (one_mul _)) φ

end SteklovLean.Realization.Finite.StackOuter
