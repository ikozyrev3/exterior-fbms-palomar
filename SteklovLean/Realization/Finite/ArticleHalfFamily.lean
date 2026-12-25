module

public import SteklovLean.Realization.Finite.ArticleBridgeAssembly
public import SteklovLean.Realization.Finite.ArticleMatchedHalfAttachment

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Simultaneous half-bridge attachments in the matched ambient frames. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

open ScaledHolder

def ambientSeparation (A : FiniteDoublingData c U V) (τ : ℝ) :=
  Pairwise fun j k => Disjoint
    (Metric.closedBall (annulusCylinderPosition c (seamPole A j)) (15*Real.sqrt τ))
    (Metric.closedBall (annulusCylinderPosition c (seamPole A k)) (15*Real.sqrt τ))

omit [Fintype U] [Fintype V] in
theorem ambientSeparation_of_gap {d ε : ℝ} (hd : 0 < d) (hd1 : d < 1/2)
    {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    (hg : seamGap A ε) (he : 0 < ε) (hs : Real.sqrt τ ≤ ε/256) :
    ambientSeparation A τ := by
  intro j k hjk
  refine disjoint_left.mpr ?_
  intro x hx hy
  have hl := (hg.2 j k hjk).trans
    (ambient_chord_lower (critical_neck_lower hd hd1) (seamPole A j) (seamPole A k))
  have hu := (dist_triangle_left _ _ x).trans
    (add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy))
  linarith

structure HalfInputs (V : Type) where
  χ : ℝ → ℝ
  a : V → ℝ
  b : V → ℝ
  α : ℝ
  B : V → ℝ → ℝ → ℝ
  v : V → ℂ → ℝ

def HalfInputs.valid (D : HalfInputs V) (h : collarAtlas A τ d r) (K : ℝ) :=
  let R := articleInitialErrorMatchingRadius τ
  let ρ := Real.sqrt τ
  ContDiff ℝ ∞ D.χ ∧ (∀ x, D.χ (-x) = D.χ x) ∧ tsupport D.χ ⊆ Ioo (-1) 1 ∧
  (∀ x, 0 ≤ D.χ x) ∧ 0 < forceMass D.χ ∧ ∀ j,
    let a := D.a j
    let b := D.b j
    let B := D.B j
    let v := D.v j
    0 < a ∧ τ ≤ K*a ∧ a ≤ K*τ ∧ |b| ≤ K*a ∧
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 D.α R (Function.uncurry B) ∧
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 D.α R (Function.uncurry B) ≤ K*R^2 ∧
    fderiv ℝ (Function.uncurry B) 0 = 0 ∧ halfGapEstimate K τ a b D.α v ∧
    (∀ x ∈ halfCollar ρ, R ≤ physicalRadiusFlatDisplacement x →
      physicalRadiusFlatDisplacement x ≤ 4*ρ → |Function.uncurry B x| ≤ ρ) ∧
    (∀ x ∈ halfAnnulus ρ, h.height 0 j x < h.height 1 j x) ∧
    Continuous (Function.uncurry B)

def HalfInputs.patch (D : HalfInputs V) (h : collarAtlas A τ d r) (j : V) : RectMap :=
  h.rectangle j D.χ (D.a j) (articleBridgeMiddleGraphTraceFreeCoefficient (D.B j))
    (D.b j) (D.B j) (gapPlane (D.v j))

def halfFamily (A : FiniteDoublingData c U V) (τ d r K : ℝ) :=
  ∃ h : collarAtlas A τ d r, ∀ D : HalfInputs V, D.valid h K →
    let F := D.patch h
    IsClosedEmbedding (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F) ∧
    (∀ j, startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j) ∧
    realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
      (fun p : Σ _ : V, ↥coreAngles => startEdge (F p.1) p.2)
      (fun p : Σ _ : V, ↥coreAngles => endEdge (F p.1) p.2)
      (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F)

theorem halfFamily_of_attachment {K : ℝ} (ht : 0 < τ) (hs : separateShells A τ)
    (ha : ambientSeparation A τ) (hex : halfExclusion A τ d) (hh : halfAttachment A τ d r K) :
    halfFamily A τ d r K := by
  obtain ⟨h,H⟩ := hh
  refine ⟨h,?_⟩
  intro D hv F
  obtain ⟨hc,he,hχ,hn,hm,G⟩ := hv
  have L (j : V) := (H j).2 D.χ hc he hχ hn hm (D.a j) (D.b j) D.α (D.B j) (D.v j)
  have E (j : V) : range (F j) ⊆ Metric.closedBall
      (annulusCylinderPosition c (seamPole A (.inr j))) (15*Real.sqrt τ) ∧
      IsClosedEmbedding (F j) ∧ (startEdge (F j) = h.arc 0 j ∧ endEdge (F j) = h.arc 1 j) ∧
      realizesAttachment (retainedSheets A τ d) (range (F j)) (h.arc 0 j) (h.arc 1 j) (F j) := by
    obtain ⟨hp,hw,hu,hb,hB,hM,hz,hg,hmid,ho,hC⟩ := G j
    obtain ⟨hl,hf,_,el,er,g⟩ := L j hp hw hu hb hB hM hz hg hmid ho hC
    exact ⟨fun x hx => hl x hx,hf,⟨el,er⟩,g⟩
  have hd : Pairwise fun j k => Disjoint (range (F j)) (range (F k)) := by
    intro j k hjk
    exact (ha (show (Sum.inr j : U ⊕ V) ≠ .inr k by simpa)).mono (E j).1 (E k).1
  have emb := fun j => (E j).2.1
  exact ⟨bridgeFamily_embedding (A := fun _ : V => ↥coreAngles) F emb hd,
    fun j => (E j).2.2.1,
    assemble_attachments (A := fun _ : V => ↥coreAngles) F hex.1 emb hd (P := fun j => range (F j))
      (h.arc 0) (h.arc 1) (fun j => h.arc_retained ht hs j 0)
      (fun j => h.arc_retained ht hs j 1) (fun j => (E j).2.2.2)⟩


theorem genusZero_halfFamily (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ K : ℝ, 0 < K → ∀ᶠ d : ℝ in 𝓝[>] 0,
      halfFamily (genusZeroNativeData b d) (genusZeroWaist b d) d r K := by
  obtain ⟨r,hr,H⟩ := genusZero_halfAttachment b
  refine ⟨r,hr,fun K hK => ?_⟩
  obtain ⟨ε,he,_,E⟩ := genusZero_seam_gap b
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds,
    H K hK,genusZero_halfExclusion b,genusZero_rimIncidence b,E,
    waist_eventually_small (genusZeroGamma_pos b) (show 0 < ε/256 by positivity)]
    with d hd hd1 h e m eg hs
  change 0 < d at hd
  exact halfFamily_of_attachment (genusZeroWaist_pos b d) m.1
    (ambientSeparation_of_gap hd hd1 eg.1 he (hs _ le_rfl)) e h

end SteklovLean.Realization.Finite.BridgeScale
