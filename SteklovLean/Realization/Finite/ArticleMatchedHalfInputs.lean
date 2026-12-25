module

public import SteklovLean.Realization.Finite.ArticleForcedHalfData
public import SteklovLean.Realization.Finite.ArticleMixedAttachment
public import SteklovLean.Realization.Finite.ArticleVerticalCollarOrder

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def forcedHalfInputs {u : ℝ} {U V : Type} [Fintype U] [Fintype V]
    (A : FiniteDoublingData u U V) (τ d α : ℝ) (B : V → ℝ → ℝ → ℝ)
    (v : V → ℂ → ℝ) (χ : ℝ → ℝ) : HalfInputs V :=
  ⟨χ,fun j => τ*A.boundaryWeight j,
    fun j => τ*A.boundaryWeight j*finiteDoublingBoundaryForce d A j/u,α,B,v⟩

theorem matched_halfInputs (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∃ (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          (∀ j, forcedHalfData A τ d α K j (B j) (v j)) ∧
          ∀ r : ℝ, ∀ h : collarAtlas A τ d r,
          ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) → tsupport χ ⊆ Ioo (-1) 1 →
          (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
          (forcedHalfInputs A τ d α B v χ).valid h K := by
  obtain ⟨K,hK,H⟩ := matched_forcedHalfData γ b hα hα1
  obtain ⟨σ,hσ,S⟩ := collar_signed_order (U := ZMod γ) (V := ZMod b)
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  have hg := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨K,hK,?_⟩
  filter_upwards [H,W σ 1 hσ one_pos,matched_rimIncidence γ b,
    matched_collarBound γ b (by norm_num : (0:ℝ)<1/4),
    baseAway_separated (U := ZMod γ) (V := ZMod b) hg,
    waist_eventually hg (eventually_gap_lower hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d data win rim cb sep low hd hd1 F hF
  change 0 < d at hd
  obtain ⟨z,hz,he,hdata⟩ := data F hF
  obtain ⟨w,hw,_,hsmall,_,hwin,hvar,hpoles⟩ := win F hF
  obtain ⟨y,hy,_,hrim⟩ := rim F hF
  obtain ⟨s,hs,_,hcb⟩ := cb F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have es : s = z := Subtype.ext (hs.trans hz.symm)
  subst y w s
  refine ⟨z,hz,he,?_⟩
  intro A τ
  choose B v hB using hdata
  refine ⟨B,v,hB,?_⟩
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hf (q) (hq : q ∈ collarSet A (Real.sqrt τ)) : |finiteDoublingField τ d A q| ≤ Real.sqrt τ := by
    have ht' : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      rw [realizationCriticalHeight]
      linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
    simpa only [one_mul] using hwin q ht' (sep _ hvar A hpoles q hq.1)
  intro r h χ hc heven hsupp hn hm
  refine ⟨hc,heven,hsupp,hn,hm,?_⟩
  intro j
  obtain ⟨ha,hl,hu,hβ,hcont,_,hzB,hreg,hnorm,hgap,hmid,hfield⟩ := hB j
  refine ⟨ha,hl,hu,hβ,hreg,hnorm,hzB,hgap,fun x _ _ hx => hmid.2 x hx,?_,hcont⟩
  intro x hx
  have hh : x ∈ halfCollar (Real.sqrt τ) := by
    have e : physicalRadiusFlatDisplacement x ^ 2 = articlePregluingRadiusSq x :=
      physicalRadiusFlatDisplacement_sq x
    refine ⟨hx.1,?_,?_⟩ <;> nlinarith only [e,hx.2.1,hx.2.2,Real.sqrt_pos.mpr ht]
  obtain ⟨_,w,hw,hw',ew,_,ev⟩ := hfield x hh
  have hv := low _ hvar _ _ α (v j) ha hu hβ hgap ⟨x.1,x.2⟩ (halfCollar_complex ht hh)
  have pos : 0 < gapPlane (v j) x := ha.trans_le hv
  rw [ev] at pos
  have hp := pos_of_mul_pos_right pos (heightGraphAreaDensity_pos _ _).le
  have e := S hd hd1 ht hsmall A hrim.1 hcb hf h j x hx w hw hw' ew hp
  exact e.1.trans e.2

/-- Simultaneous quotient presentation using the physical fields on both
types of bridge and the matched external sheets. -/
theorem matched_doubling_attachment (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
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
            mixedAttachment A τ d G (D.patch a) := by
  obtain ⟨r,K,hr,hK,H⟩ := matched_mixedAttachment γ b hα hα1
  obtain ⟨L,hL,J⟩ := matched_halfInputs γ b hα hα1
  refine ⟨r,K,L,hr,hK,hL,?_⟩
  filter_upwards [H L hL,J] with d H' J' F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,ho,hdata,hglue⟩ := H' F hF
  obtain ⟨y,hy,_,P,v,hfields,hvalid⟩ := J' F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  subst y
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,P,v,ho,hdata,hfields,?_⟩
  intro hu hu1 χ hc he' ht hn hm G D
  have hv := hvalid r a χ hc he' ht hn hm
  exact ⟨hv,hglue hu hu1 D hv⟩

end SteklovLean.Realization.Finite.BridgeScale
