module

public import SteklovLean.Realization.Finite.ArticleFullBridgeOriented
public import SteklovLean.Realization.Finite.ArticleMixedConnected

@[expose] public section

/-! The matched doubling has a continuous unit normal which on the two sheets is the
normal of the parametrization with opposite signs. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

/-- The hypotheses of the gluing for the matched data. -/
theorem matched_normal_window (γ b : ℕ) [NeZero γ] [NeZero b] {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        doublingVarsigma (ForceBallField.input γ b (ForceBallField.branchRadius γ b) d 0) ≤ -(doublingSourceGamma γ b / 2) ∧
        |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L ∧
        (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) ∧
        (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) ∧
        Real.sqrt τ ≤ δ ∧ smallWindow d τ κ A ∧ smallWindow d τ 1 A ∧ properCutPair τ d A ∧
        collarBound A τ d (1/2) ∧ separateShells A τ ∧ fullShellControl A τ d 1 ∧
        fullShellDifference A τ d := by
  obtain ⟨_,L,rfl,_,hL,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  obtain ⟨_,_,_,e,he,hdata⟩ := Classical.choose_spec (estimates γ b)
  refine ⟨L,hL,?_⟩
  filter_upwards [P,W δ κ hδ hκ,W 1 1 one_pos one_pos,hdata,he.eventually_lt_const one_pos,
    high_centres one_pos,matched_collarBound γ b (half_pos one_pos),matched_rimIncidence γ b,
    matched_fullShellControl γ b one_pos,matched_fullShellDifference γ b]
    with d p w w' h he' hhigh cb rim ctrl diff F hF z hz A τ
  obtain ⟨z₁,h₁,_,_,cut,hv,hbg,hb,hf,hh⟩ := p F hF
  obtain ⟨z₂,h₂,_,s₂,_,sm,_⟩ := w F hF
  obtain ⟨z₃,h₃,_,_,_,sm',_⟩ := w' F hF
  obtain ⟨z₄,h₄,_,hcb⟩ := cb F hF
  obtain ⟨z₅,h₅,_,hrim⟩ := rim F hF
  obtain ⟨z₆,h₆,_,hct⟩ := ctrl F hF
  obtain ⟨z₇,h₇,_,hdf⟩ := diff F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  have e₅ : z₅ = z := Subtype.ext (h₅.trans hz.symm)
  have e₆ : z₆ = z := Subtype.ext (h₆.trans hz.symm)
  have e₇ : z₇ = z := Subtype.ext (h₇.trans hz.symm)
  subst z₁ z₂ z₃ z₄ z₅ z₆ z₇
  refine ⟨hv,hbg,hb,hf,?_,hh,s₂,sm,sm',cut,hcb,hrim.1,hct,hdf⟩
  intro k
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (h F hF).2.1
  have hq := (((doublingCoordinateDifference_abs_le z.val
    (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 k).trans hdev).trans he'.le
  change |doublingOffset z.val k - 0| ≤ 1 at hq
  exact (hhigh _ (show |realizationCriticalHeight d + doublingOffset z.val k -
    realizationCriticalHeight d| ≤ 1 by simpa using hq)).1.le

theorem matched_oriented (γ b : ℕ) [NeZero γ] [NeZero b] {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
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
            sheetOriented A τ d (mixedSurface A τ d G (D.patch a)) := by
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
  obtain ⟨ε,κ,hε,hκ,half⟩ := window_half_normal (U := ZMod γ) (V := ZMod b) gp hL hM
  obtain ⟨_,_,win⟩ := matched_normal_window γ b hε hκ
  obtain ⟨ε₁,_,_,seam⟩ := matched_seam_gap γ b
  filter_upwards [half,bound,win,seam,doubling_sheets_immersed (U := ZMod γ) (V := ZMod b) gp hM,
    fullShell_separated (U := ZMod γ) (V := ZMod b) gp,
    waist_eventually gp (full_bridge_oriented (U := ZMod γ) (V := ZMod b) hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d half bound win seam imm shell full hd hd1 F hF z hz A τ emb r h a B gap P v ho hdata hfields
      hu hu1 χ hc he hs hn hm G D hD hg hf hatt
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  obtain ⟨hbg,hb,hfw⟩ := bound F hF z hz
  obtain ⟨hv,_,_,_,hp,hh,hsq,sm,sm',cut,cb,hsep,ctrl,diff⟩ := win F hF z hz
  obtain ⟨reg,bridge⟩ := half _ hv A hbg hb hfw hp hh hsq sm sm' cut cb hsep emb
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
  have all (j : ZMod γ ⊕ ZMod b) :
      ∃ δ β, bridgeNormal A τ d (range (mixedBridge G (D.patch a) j)) δ β := by
    rcases j with j|j
    · refine full _ hv d hd hd1 A hp hsep ctrl diff shells emb hu hu1 h ho j α (B j) (gap j)
        (hdata j) χ hc he hs hn hm ?_
      intro X hX hX'
      rcases con (.inl j) X hX hX' with ⟨φ,e⟩|⟨φ,e⟩
      · exact ⟨0,φ,e.trans (congrFun (hg j).2.1 φ)⟩
      · exact ⟨1,φ,e.trans (congrFun (hg j).2.2.1 φ)⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hgap⟩ := hfields j
      refine bridge a D hD j hgap ?_
      intro X hX hX'
      rcases con (.inr j) X hX hX' with ⟨φ,e⟩|⟨φ,e⟩
      · exact ⟨0,φ,e.trans (congrFun (hf j).1 φ)⟩
      · exact ⟨1,φ,e.trans (congrFun (hf j).2 φ)⟩
  choose δ β hβ using all
  exact doubling_glue_normal emb reg cl dis hβ

end SteklovLean.Realization.Finite.BridgeScale
