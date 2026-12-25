module

public import SteklovLean.Realization.Finite.ArticleCutPunctures
public import SteklovLean.Realization.Finite.ArticleMixedAtlas
public import SteklovLean.Realization.Finite.ArticleMixedCircles
public import SteklovLean.Realization.Finite.ArticlePolygonManifold
public import SteklovLean.Realization.Finite.ArticleSheetCaps

@[expose] public section

/-! End fillings and disk attachments on the actual two-sheet assemblies. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem matched_doubling_caps (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K L : ℝ, 0 < r ∧ 0 < K ∧ 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ ambientSeparation A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
        ∃ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) ∧
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
            tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            D.valid a L ∧ (∀ i, h.attached hu hu1 i (G i)) ∧
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) ∧
            mixedAttachment A τ d G (D.patch a) ∧
            let M := mixedSurface A τ d G (D.patch a)
            IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 ∧
              mixedExterior A τ d G (D.patch a) ∧
              let T := M ∩ {X | ‖X‖ = 1}
              Nat.card (ConnectedComponents ↥T) = b ∧ Nonempty ((Fin b × Circle) ≃ₜ ↥T) ∧
              surfaceWithRim M b ∧ sheetCaps M (Fin 2) b := by
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_circles γ b hα hα1
  obtain ⟨_,_,O⟩ := matched_openOutside γ b
  obtain ⟨_,_,E⟩ := matched_exactHalfFrontier γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨δ,hδ,W⟩ := fullOutside_of_small (U := ZMod γ) (V := ZMod b)
  refine ⟨r,K,L,hr,hK,hL,?_⟩
  filter_upwards [H,O,E,P,baseAway_separated (U := ZMod γ) (V := ZMod b)
      (half_pos (doublingSourceGamma_pos γ b)),matched_rimIncidence γ b,matched_sheet_exterior γ b,
    matched_fullShellControl γ b one_pos,matched_fullShellDifference γ b,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) hδ]
    with d H' O' E' P' sep R Y C D small F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,hglue⟩ := H' F hF
  obtain ⟨z₁,h₁,_,hout⟩ := O' F hF
  obtain ⟨z₂,h₂,_,hex⟩ := E' F hF
  obtain ⟨z₃,h₃,_,_,hproper,hvar,_,_,_,hpoles⟩ := P' F hF
  obtain ⟨z₄,h₄,_,hsep,_⟩ := R F hF
  obtain ⟨z₅,h₅,_,hy⟩ := Y F hF
  obtain ⟨z₆,h₆,_,hctl⟩ := C F hF
  obtain ⟨z₇,h₇,_,hdiff⟩ := D F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  have e₅ : z₅ = z := Subtype.ext (h₅.trans hz.symm)
  have e₆ : z₆ = z := Subtype.ext (h₆.trans hz.symm)
  have e₇ : z₇ = z := Subtype.ext (h₇.trans hz.symm)
  subst z₁ z₂ z₃ z₄ z₅ z₆ z₇
  have hfull := W (critical_neck_lower hd hd1) (small _ hvar) hsep hemb.continuous hctl hdiff
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,?_⟩
  intro hu hu1 χ hc he' ht hn hm G I
  obtain ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx,hnc,hcirc⟩ := hglue hu hu1 χ hc he' ht hn hm
  have ha := mixedAttachment.rimAtlas h a hu hu1 hex hout hfull hatt hemb hg hf hy hx
    (finiteDoublingWaistScale_pos _ _) hsep
  let A := ForceBallField.referenceData γ b d z
  let τ := ForceBallField.referenceWaist γ b d
  have hD (i) : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hu hu1 A _ _ (hproper i _ (baseAway_closed hu hu1 A _)
      (sep _ hvar A hpoles)).1
  have hp := verticalUnion_punctures hu hu1 (finiteDoublingWaistScale_pos _ _) hD hemb _
    (mixedAttachment.compact_patches hatt)
  exact ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hx,hnc,hcirc,surfaceWithRim_of_atlas ha hcirc hnc,
    hp.caps hconn.isConnected ha hcirc⟩


end SteklovLean.Realization.Finite.BridgeScale
