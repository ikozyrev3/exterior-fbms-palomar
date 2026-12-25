module

public import SteklovLean.Realization.Finite.ArticleFullFamily
public import SteklovLean.Realization.Finite.ArticleHalfFamily

@[expose] public section

noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {U V : Type}

def bridgeAngles : U ⊕ V → Type
  | .inl _ => Real.Angle
  | .inr _ => ↥coreAngles

instance bridgeAnglesTopology : ∀ i : U ⊕ V, TopologicalSpace (bridgeAngles i)
  | .inl _ => inferInstanceAs (TopologicalSpace Real.Angle)
  | .inr _ => inferInstanceAs (TopologicalSpace ↥coreAngles)

instance bridgeAnglesCompact (i : U ⊕ V) : CompactSpace (bridgeAngles i) := by
  cases i with
  | inl _ =>
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    exact AddCircle.compactSpace (2 * Real.pi)
  | inr _ => exact inferInstanceAs (CompactSpace ↥coreAngles)

def mixedBridge (G : U → fullCylinder → ExteriorAmbient) (F : V → RectMap) :
    ∀ i : U ⊕ V, Icc (0:ℝ) 1 × bridgeAngles i → ExteriorAmbient
  | .inl i => G i
  | .inr j => F j

variable [Fintype U] [Fintype V] {u τ d r : ℝ} {A : FiniteDoublingData u U V}

def mixedAttachment (A : FiniteDoublingData u U V) (τ d : ℝ)
    (G : U → fullCylinder → ExteriorAmbient) (F : V → RectMap) :=
  let M := mixedBridge G F
  IsClosedEmbedding (bridgeFamilyMap M) ∧
  realizesAttachment (retainedSheets A τ d) (⋃ i, range (M i))
    (fun p : Σ i, bridgeAngles (U := U) (V := V) i => startEdge (M p.1) p.2)
    (fun p : Σ i, bridgeAngles (U := U) (V := V) i => endEdge (M p.1) p.2)
    (bridgeFamilyMap M)

theorem mixedAttachment_of_half {K : ℝ} (ht : 0 < τ) (hs : separateShells A τ)
    (ha : ambientSeparation A τ) (hS : IsClosed (retainedSheets A τ d))
    (hh : halfAttachment A τ d r K) :
    ∃ h : collarAtlas A τ d r, ∀ D : HalfInputs V, D.valid h K →
    ∀ G : U → fullCylinder → ExteriorAmbient, (∀ i, IsClosedEmbedding (G i)) →
    (∀ i q, G i q ∈ retainedSheets A τ d ↔ q.1.val = 0 ∨ q.1.val = 1) →
    (∀ i q, dist (G i q) (annulusCylinderPosition u (A.fullPole i).val) ≤ 15*Real.sqrt τ) →
    (∀ j, startEdge (D.patch h j) = h.arc 0 j ∧ endEdge (D.patch h j) = h.arc 1 j) ∧
    mixedAttachment A τ d G (D.patch h) := by
  obtain ⟨h,H⟩ := hh
  refine ⟨h,?_⟩
  intro D hv G hG hi hl
  let F := D.patch h
  let M := mixedBridge G F
  obtain ⟨hc,he,hχ,hn,hm,hdata⟩ := hv
  have E (j : V) : range (F j) ⊆ Metric.closedBall
      (annulusCylinderPosition u (seamPole A (.inr j))) (15*Real.sqrt τ) ∧
      IsClosedEmbedding (F j) ∧ (startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j) ∧
      realizesAttachment (retainedSheets A τ d) (range (F j)) (h.arc 0 j) (h.arc 1 j) (F j) := by
    obtain ⟨hp,hw,hu,hb,hB,hM,hz,hg,hmid,ho,hC⟩ := hdata j
    obtain ⟨hl',hf,_,el,er,g⟩ := (H j).2 D.χ hc he hχ hn hm (D.a j) (D.b j) D.α (D.B j)
      (D.v j) hp hw hu hb hB hM hz hg hmid ho hC
    exact ⟨fun x hx => hl' x hx,hf,⟨el,er⟩,g⟩
  have loc (i) : range (M i) ⊆ Metric.closedBall
      (annulusCylinderPosition u (seamPole A i)) (15*Real.sqrt τ) := by
    cases i with
    | inl i => rintro _ ⟨q,rfl⟩; exact hl i q
    | inr j => exact (E j).1
  have hd : Pairwise fun i j => Disjoint (range (M i)) (range (M j)) :=
    fun i j hij => (ha hij).mono (loc i) (loc j)
  have emb (i) : IsClosedEmbedding (M i) := by
    cases i with
    | inl i => exact hG i
    | inr j => exact (E j).2.1
  refine ⟨fun j => (E j).2.2.1,bridgeFamily_embedding M emb hd,bridgeFamily_attach M hS emb hd ?_⟩
  intro i
  cases i with
  | inr j => exact attachment_inter (h.arc_retained ht hs j 0) (h.arc_retained ht hs j 1) (E j).2.2.2
  | inl i =>
    change range (G i) ∩ _ = range (endEdge (G i)) ∪ range (startEdge (G i))
    ext x
    constructor
    · rintro ⟨⟨q,rfl⟩,hx⟩
      rcases (hi i q).mp hx with e|e
      · exact Or.inr ⟨q.2,congrArg (G i) (Prod.ext (Subtype.ext e.symm) rfl)⟩
      · exact Or.inl ⟨q.2,congrArg (G i) (Prod.ext (Subtype.ext e.symm) rfl)⟩
    · rintro (⟨φ,rfl⟩|⟨φ,rfl⟩)
      · let q : fullCylinder := (⟨1,by simp⟩,φ)
        exact ⟨mem_range_self q,(hi i q).mpr (Or.inr rfl)⟩
      · let q : fullCylinder := (⟨0,by simp⟩,φ)
        exact ⟨mem_range_self q,(hi i q).mpr (Or.inl rfl)⟩

/-- The full cylinders are fixed by their matched data. The rectangular
inputs can be any valid half data in the atlas on this same branch. -/
theorem matched_mixedAttachment (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ L : ℝ, 0 < L → ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ ambientSeparation A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
        ∃ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ),
          h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (D : HalfInputs (ZMod b)), D.valid a L →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) D.χ
            (∀ i, h.attached hu hu1 i (G i)) ∧
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) ∧
            mixedAttachment A τ d G (D.patch a) := by
  obtain ⟨K,hK,H⟩ := matched_fullFamily γ b hα hα1
  obtain ⟨r,hr,J⟩ := matched_halfAttachment γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨ε,hε,_,S⟩ := matched_seam_gap γ b
  refine ⟨r,K,hr,hK,fun L hL => ?_⟩
  filter_upwards [H,J L hL,P,S,matched_fullExclusion γ b,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) (show 0 < ε/256 by positivity)]
    with d H' J' P' S' E W F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,B,gap,ho,hdata,hfam⟩ := H' F hF
  obtain ⟨w,hw,_,_,_,hv,_⟩ := P' F hF
  obtain ⟨y,hy,_,hh⟩ := J' F hF
  obtain ⟨v,hv',_,hex⟩ := E F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst w y v
  have ha := ambientSeparation_of_gap hd hd1 (S' F hF z hz).1 hε (W _ hv)
  obtain ⟨a,glue⟩ := mixedAttachment_of_half (finiteDoublingWaistScale_pos _ _) hs ha hex.1 hh
  refine ⟨z,hz,he,hd,hd1,ha,hemb,h,a,B,gap,ho,hdata,?_⟩
  intro hu hu1 D hD G
  have ⟨hc,he',ht,hn,hm,_⟩ := hD
  obtain ⟨hg,hi,hl,_⟩ := hfam hu hu1 D.χ hc he' ht hn hm
  exact ⟨hg,glue D hD G (fun i => (hg i).1) hi hl⟩

end SteklovLean.Realization.Finite.BridgeScale
