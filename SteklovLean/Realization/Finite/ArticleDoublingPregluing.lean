module

public import SteklovLean.Realization.Finite.ArticleDoublingExactRank
public import SteklovLean.Realization.Finite.ArticleMatchedScale

@[expose] public section

/-! The pregluings of the doubling, with their orientation and their scale function. The
bridges, plateau graphs and outer sheets are the ones built from the doubling field. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

theorem matched_doubling_pregluing (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K L δ C : ℝ, 0 < r ∧ 0 < K ∧ 0 < L ∧ (0 < δ ∧ 2*δ ≤ 1/8192) ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∃ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) ∧
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
            tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            let M := mixedSurface A τ d G (D.patch a)
            D.valid a L ∧ (∀ i, h.attached hu hu1 i (G i)) ∧
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) ∧
            mixedAttachment A τ d G (D.patch a) ∧ IsClosed M ∧ sheetOriented A τ d M ∧
            ∃ (s : ZMod γ ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ),
              (∀ i, fullBridgeScale h hu hu1 i (B i) (gap i) χ (range (G i)) (s (.inl i))) ∧
              (∀ j, halfBridgeScale D a j (s (.inr j))) ∧
              doublingScale A τ d δ (fun e => range (mixedBridge G (D.patch a) e)) s R ∧
              doublingScaleEnds A τ δ C R ∧ centresApart A δ := by
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_exact_rank γ b hα hα1
  obtain ⟨δ,C,hδ,hC,S⟩ := matched_scale γ b (α := α) hK hL
  refine ⟨r,K,L,δ,C,hr,hK,hL,hδ,hC,?_⟩
  filter_upwards [H,S] with d H S F hF
  obtain ⟨z,hz,he,_,_,_,emb,h,a,B,gap,P,v,ho,hB,hP,E⟩ := H F hF
  refine ⟨z,hz,he,h,a,B,gap,P,v,ho,hB,hP,?_⟩
  intro hu hu1 χ hc hev hs hn hm G D M
  obtain ⟨hv,hg,hf,att,cl,_,_,_,E⟩ := E hu hu1 χ hc hev hs hn hm
  exact ⟨hv,hg,hf,att,cl,E.2.2.2.2.2.2,
    S F hF z hz emb h a B gap P v ho hB hP hu hu1 χ hc hev hs hn hm hv hg hf att⟩


end SteklovLean.Realization.Finite.BridgeScale
