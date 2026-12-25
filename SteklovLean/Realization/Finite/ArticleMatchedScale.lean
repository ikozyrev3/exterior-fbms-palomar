module

public import SteklovLean.Realization.Finite.ArticleDoublingScaleExists
public import SteklovLean.Realization.Finite.ArticleFullPlacedScale
public import SteklovLean.Realization.Finite.ArticleMatchedOriented

@[expose] public section

/-! The scale function on the matched doubling and on the doubling of genus zero. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
theorem matched_scale (γ b : ℕ) [NeZero γ] [NeZero b] {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    ∃ δ C : ℝ, (0 < δ ∧ 2*δ ≤ 1/8192) ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        IsClosedEmbedding (verticalFamily A τ d) →
        ∀ {r : ℝ} (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered → (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) →
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
            tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            D.valid a L → (∀ i, h.attached hu hu1 i (G i)) →
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) →
            mixedAttachment A τ d G (D.patch a) →
            ∃ (s : ZMod γ ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
              (∀ i, fullBridgeScale h hu hu1 i (B i) (gap i) χ (range (G i)) (s (.inl i))) ∧
              (∀ j, halfBridgeScale D a j (s (.inr j))) ∧
              doublingScale A τ d δ (fun e => range (mixedBridge G (D.patch a) e)) s R ∧
              doublingScaleEnds A τ δ C R ∧ centresApart A δ := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  -- the weights bound is needed before the window constants
  obtain ⟨M,hM,bound⟩ : ∃ M : ℝ, 0 < M ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        |A.background| ≤ M ∧ (∑ j, |A.boundaryWeight j|) ≤ M ∧ (∑ i, |A.fullWeight i|) ≤ M := by
    obtain ⟨M,hM,H⟩ := matched_normal_window γ b one_pos one_pos
    refine ⟨M,hM,?_⟩
    filter_upwards [H] with d H F hF z hz
    obtain ⟨_,h1,h2,h3,_⟩ := H F hF z hz
    exact ⟨h1,h2,h3⟩
  obtain ⟨ε₁,hε₁,_,seam⟩ := matched_seam_gap γ b
  obtain ⟨δ,C,ε,κ,hδ,hC,hε,hκ,half⟩ := window_scale (U := ZMod γ) (V := ZMod b) gp hL hM hε₁
  obtain ⟨_,_,win⟩ := matched_normal_window γ b hε hκ
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [half,bound,win,seam,doubling_sheets_immersed (U := ZMod γ) (V := ZMod b) gp hM,
    fullShell_separated (U := ZMod γ) (V := ZMod b) gp,
    waist_eventually gp (full_bridge_scale (U := ZMod γ) (V := ZMod b) hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d half bound win seam imm shell full hd hd1 F hF z hz A τ emb r h a B gap P v ho hdata hfields
      hu hu1 χ hc he hs hn hm G D hD hg hf hatt
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  obtain ⟨hbg,hb,hfw⟩ := bound F hF z hz
  obtain ⟨hv,_,_,_,hp,hh,hsq,sm,sm',cut,cb,hsep,ctrl,diff⟩ := win F hF z hz
  obtain ⟨_,reg,apart,bridge⟩ := half _ hv A hbg hb hfw hp (seam F hF z hz).1 hsq sm sm' cut cb hsep emb
  have shells : shellsRegular A τ d := by
    intro i j q hq
    obtain ⟨Φ,hΦ,_⟩ := imm _ hv A hbg hb hfw hp q
      (shell _ hv A ε₁ (seam F hF z hz).1 hsep j q hq).1 i
    exact ⟨Φ,hΦ⟩
  have ret (k : Fin 2) (j) (φ) : h.circle hu hu1 k j φ ∈ retainedSheets A τ d := by
    obtain ⟨q,hq,_,e⟩ := h.circle_source hu hu1 ht k j φ
    exact mem_iUnion.mpr ⟨k,q,hq,e⟩
  obtain ⟨cl,dis,con⟩ := hatt.contact
    (by
      rintro ⟨j|j,φ⟩
      · exact (congrFun (hg j).2.1 φ).symm ▸ ret 0 j φ
      · exact (congrFun (hf j).1 φ).symm ▸ a.arc_retained ht hsep j 0 φ)
    (by
      rintro ⟨j|j,φ⟩
      · exact (congrFun (hg j).2.2.1 φ).symm ▸ ret 1 j φ
      · exact (congrFun (hf j).2 φ).symm ▸ a.arc_retained ht hsep j 1 φ)
  obtain ⟨hb1,arcs,circles,glue⟩ := bridge a D hD (fun j => (hfields j).2.2.2.2.2.2.2.2.2.2.2)
    (fun j => (hfields j).2.2.2.2.2.2.2.2.2.2.1.1.1)
  have fb (j : ZMod γ) := full _ hv d hd hd1 A hp hsep ctrl diff shells hu hu1 h ho j α (B j) (gap j)
    (hdata j) χ hc he hs hn hm
  choose s₁ hs₁ using fb
  choose s₂ hs₂ using hb1
  obtain ⟨R,hR⟩ := glue (fun e => range (mixedBridge G (D.patch a) e)) (Sum.elim s₁ s₂) cl dis (by
      rintro (j|j)
      · exact ⟨(hs₁ j).1,(hs₁ j).2.1⟩
      · exact (hs₂ j).1) (by
      rintro (j|j) X hX hX'
      · rcases con (.inl j) X hX hX' with ⟨φ,e⟩|⟨φ,e⟩
        · rw [e.trans (congrFun (hg j).2.1 φ)]
          exact circles hu hu1 h 0 j φ
        · rw [e.trans (congrFun (hg j).2.2.1 φ)]
          exact circles hu hu1 h 1 j φ
      · rcases con (.inr j) X hX hX' with ⟨φ,e⟩|⟨φ,e⟩
        · rw [e.trans (congrFun (hf j).1 φ)]
          exact arcs 0 j φ
        · rw [e.trans (congrFun (hf j).2 φ)]
          exact arcs 1 j φ)
  exact ⟨Sum.elim s₁ s₂,R,hs₁,hs₂,hR.1,hR.2,apart⟩

theorem genusZero_scale (b : ℕ) [NeZero b] {K : ℝ} (hK : 0 < K) :
    ∃ δ C : ℝ, (0 < δ ∧ 2*δ ≤ 1/8192) ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ {r : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs (ZMod b)), D.valid a K →
      (∀ j, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j)) →
      (∀ j, smoothMiddle τ (D.B j)) →
      let F := D.patch a
      IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
      (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
      realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
        (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
        (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
        (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
      ∃ (s : Fin 0 ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
        (∀ j, halfBridgeScale D a j (s (.inr j))) ∧
        doublingScale A τ d δ (Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)) s R ∧
        doublingScaleEnds A τ δ C R ∧ centresApart A δ := by
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  obtain ⟨ε₁,hε₁,_,seam⟩ := genusZero_seam_gap b
  obtain ⟨δ,C,ε,κ,hδ,hC,hε,hκ,H⟩ := window_scale (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hK hl hε₁
  refine ⟨δ,C,hδ,hC,?_⟩
  filter_upwards [seam,H,hlim,genusZero_window_height b hε hκ,genusZero_window_height b one_pos one_pos,
    genusZero_proper_cuts b,genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b,
    genusZero_vertical_embedding b] with d seam h hbg w w1 p cb rim emb A τ r a D hD hgap hS F bemb ends att
  have ht : 0 < τ := genusZeroWaist_pos b d
  obtain ⟨_,reg,apart,half⟩ := h _ le_rfl A hbg.le
    (by
      simp [A,genusZeroNativeData,ZMod.card]
      unfold L
      linarith [abs_nonneg (-genusZeroGamma b)])
    (by simpa [A,genusZeroNativeData] using hl.le) (fun k => Fin.elim0 k) seam.1
    w.1 w.2.2 w1.2.2 p.2 cb rim.1 emb
  obtain ⟨cl,dis,con⟩ := bridgeFamily_contact a ht rim.1 F bemb ends att
  obtain ⟨hb1,arcs,_,glue⟩ := half a D hD hgap hS
  choose s₂ hs₂ using hb1
  obtain ⟨R,hR⟩ := glue (Sum.elim (fun k => Fin.elim0 k) fun j => range (F j))
      (Sum.elim (fun k => Fin.elim0 k) s₂) (by
      rintro (k|j)
      · exact Fin.elim0 k
      · exact cl j) (by
      rintro (k|j) (l|i) hne
      · exact Fin.elim0 k
      · exact Fin.elim0 k
      · exact Fin.elim0 l
      · exact dis fun e => hne (congrArg Sum.inr e)) (by
      rintro (k|j)
      · exact Fin.elim0 k
      · exact (hs₂ j).1) (by
      rintro (k|j) X hX hX'
      · exact Fin.elim0 k
      · obtain ⟨k,φ,rfl⟩ := con j X hX hX'
        exact arcs k j φ)
  exact ⟨_,R,hs₂,hR.1,hR.2,apart⟩

end SteklovLean.Realization.Finite.BridgeScale
