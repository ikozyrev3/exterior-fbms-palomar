module

public import SteklovLean.Realization.Finite.ArticleCollarHeight
public import SteklovLean.Realization.Finite.ArticleHalfGapContinuity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Attaching a half-bridge at any boundary mark on the two matched branches. -/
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

def halfAttachment (A : FiniteDoublingData c U V) (τ d r K : ℝ) :=
  let R := articleInitialErrorMatchingRadius τ
  let ρ := Real.sqrt τ
  ∃ h : collarAtlas A τ d r, ∀ j,
    (∀ i, IsClosedEmbedding (h.arc i j) ∧
      range (h.arc i j) = outerSheet c (doublingSheets τ d A i) ''
        frontier (removedRegion A τ d i (.inr j))) ∧
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a b α : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
    0 < a → τ ≤ K*a → a ≤ K*τ → |b| ≤ K*a →
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) →
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 →
    halfGapEstimate K τ a b α v →
    (∀ x ∈ halfCollar ρ, R ≤ physicalRadiusFlatDisplacement x →
      physicalRadiusFlatDisplacement x ≤ 4*ρ → |Function.uncurry B x| ≤ ρ) →
    (∀ x ∈ halfAnnulus ρ, h.height 0 j x < h.height 1 j x) →
    Continuous (Function.uncurry B) →
    let k := articleBridgeMiddleGraphTraceFreeCoefficient B
    let T := articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0
    let F := h.rectangle j χ a k b B (gapPlane v)
    (∀ X ∈ range F, dist X (annulusCylinderPosition c (boundaryCylinderPoint c (A.boundaryAngle j))) ≤ 15*ρ) ∧
    IsClosedEmbedding F ∧
    range F = T '' extendedPatch χ a k b ρ B (gapPlane v) (h.outerData j) ∧
    startEdge F = h.arc 0 j ∧ endEdge F = h.arc 1 j ∧
    realizesAttachment (retainedSheets A τ d) (range F) (h.arc 0 j) (h.arc 1 j) F

theorem eventually_halfAttachment {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {c d r : ℝ} {A : FiniteDoublingData c U V},
      0 < c → c < 1 → attachedHalfEdges A t d r 1 → separateShells A t → halfExclusion A t d →
      halfAttachment A t d r K := by
  have hlim : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [eventually_bridgeHeightBounds hK,eventually_core_data K hK,
    self_mem_nhdsWithin,hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/32),
    eventually_collar_attachment (U := U) (V := V) hK] with t H D ht hsm E c d r A hc₀ hc₁ h hs hex
  obtain ⟨_,⟨h',G⟩,h,F⟩ := h
  refine ⟨h,fun j => ⟨(F j).1,?_⟩⟩
  intro χ hc he hχ hn hm a b α B v ha hw haw hba hB hM hz hv hmid ho hC
  have hg := halfGapEstimate_continuous ht (by linarith) ha hv
  have hh := H χ hc he hχ hn hm a b α B v (h.outerData j) ha haw hba hB hM hz hv hmid
    (fun s _ x hx => by
      simpa only [one_mul,articleInitialErrorRho,collarAtlas.outerData] using
        ((G (if s < 0 then 0 else 1) j).2.2 x hx).1)
  have att := E h j (fun i => (G i j).2.1) χ hc he hχ hn hm a b α B v ha hw haw hba hB hM hz hv
    ho hC hg hs hex hh
  change 0 < t at ht
  refine ⟨?_,att⟩
  obtain ⟨_,hk,hb,_,_⟩ := D χ hc he hχ hn hm a b α B ha haw hba hB hM hz
  have hloc := half_patch_local hc he hχ hn hm ha hk hb (Real.sqrt_pos.mpr ht) (by linarith) hh
  intro X hX
  rw [att.2.1] at hX
  obtain ⟨Y,hY,rfl⟩ := hX
  rw [dist_eq_norm,← (boundary_frame_band (c := c) (by assumption) (by assumption) (A.boundaryAngle j) _).1,
    articleAnnulusInverseFrameLinear_apply,AffineIsometryEquiv.symm_apply_apply]
  exact hloc hY

theorem waist_eventually {G : ℝ} (hg : 0 < G) {P : ℝ → Prop}
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), P t) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G → P (finiteDoublingWaistScale v d) := by
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  filter_upwards [waist_eventually_small hg (Real.sqrt_pos.mpr hδ)] with d h v hv
  exact H ⟨finiteDoublingWaistScale_pos _ _,(Real.sqrt_le_sqrt_iff hδ.le).mp (h v hv)⟩

theorem matched_halfAttachment (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ K : ℝ, 0 < K →
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        halfAttachment A τ d r K := by
  obtain ⟨r,hr,H⟩ := matched_attachedHalfEdges γ b
  refine ⟨r,hr,fun K hK => ?_⟩
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,H 1 one_pos,P,matched_halfExclusion γ b,matched_rimIncidence γ b,
    waist_eventually (half_pos (doublingSourceGamma_pos γ b))
      (eventually_halfAttachment (U := ZMod γ) (V := ZMod b) hK)] with d hd hd1 h p e m g F hF
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  obtain ⟨z,hz,heq,_,_,hv,_⟩ := p F hF
  obtain ⟨u,hu,_,hh⟩ := h F hF
  obtain ⟨x,hx,_,hb⟩ := e F hF
  obtain ⟨y,hy,_,hi⟩ := m F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  have ex : x = z := Subtype.ext (hx.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  subst u x y
  exact ⟨z,hz,heq,g _ hv hc.1 hc.2 hh hi.1 hb⟩

theorem genusZero_halfAttachment (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ K : ℝ, 0 < K → ∀ᶠ d : ℝ in 𝓝[>] 0,
      halfAttachment (genusZeroNativeData b d) (genusZeroWaist b d) d r K := by
  obtain ⟨r,hr,H⟩ := genusZero_attachedHalfEdges b
  refine ⟨r,hr,fun K hK => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,H 1 one_pos,genusZero_halfExclusion b,genusZero_rimIncidence b,
    waist_eventually (genusZeroGamma_pos b)
      (eventually_halfAttachment (U := Fin 0) (V := ZMod b) hK)] with d hd hd1 h e m g
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  exact g _ le_rfl hc.1 hc.2 h m.1 e

end SteklovLean.Realization.Finite.BridgeScale
