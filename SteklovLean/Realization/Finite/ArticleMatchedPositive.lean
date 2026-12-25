module

public import SteklovLean.Realization.Finite.ArticleMatchedMargin
public import SteklovLean.Realization.Finite.ArticleMatchedSheetEmbedding

@[expose] public section

/-! Positive separation of the two unbounded sheets for all matched forces. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

variable (γ b : ℕ) [NeZero γ] [NeZero b]

set_option maxHeartbeats 600000 in
theorem matched_field_positive :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ q ∈ baseAway A (Real.sqrt τ),
          τ * (doublingSourceGamma γ b / (50*d)) < finiteDoublingField τ d A q := by
  obtain ⟨_,L,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  obtain ⟨ε,he,he1,H⟩ := matched_seam_gap γ b
  let K := Fintype.card (ZMod γ ⊕ ZMod b) * (11/10 * (|Real.log ε| + 2*modeConstant))
  have hg := doublingSourceGamma_pos γ b
  filter_upwards [P,H,matched_margin γ b,mode_error_small hg L K,
    chordCutoff_ambient (half_pos hg),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d p h m herr hch hd hd1 F hF
  change 0 < d at hd
  obtain ⟨z,hz,heq,hs,_,hv,hbg,_,_,ha⟩ := p F hF
  refine ⟨z,hz,heq,?_⟩
  intro A τ q hq
  obtain ⟨hm,hh,hb,hf⟩ := m F hF z hz
  let c := realizationCriticalParameter d
  let v := doublingVarsigma (input γ b (branchRadius γ b) d 0)
  let T := realizationCriticalHeight d + 2
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
  have hτ : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hv0 : v ≤ 0 := hv.trans (by linarith)
  have hT : Real.artanh c ≤ T := by
    unfold T realizationCriticalHeight c
    linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  have hB : 0 ≤ modeBase A := by
    change doublingSourceGamma γ b / 25 < c * modeBase A + 33/50*v at hm
    have hc0 : 0 < c := hc.1
    exact le_of_not_gt fun hn => by linarith [mul_neg_of_pos_of_neg hc0 hn]
  have h0 := doublingModeLower_bound hc.1 hc.2 hd hcrit q.1.property hT ha
    (fun i => (hf i).1) hB hτ hs
  have gap := (h F hF z hz).1
  obtain ⟨hp,hp1,hlog⟩ := chordCutoff_spec hd hv0
  have hcut (k) : chordCutoff v d ≤ cylinderPoleChordSeparation (seamPole A k) q :=
    hch v hv _ q ((gap.1 k).trans (by linarith)) (hq k)
  have hu := matched_mode_sum hd hd1 he he1 gap hh hb hf hp hp1 q hcut
  have cost : d * |A.background| * (1 + (T - Real.artanh c)) + d*K < doublingSourceGamma γ b/50 := by
    refine lt_of_le_of_lt ?_ herr
    exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbg hd.le)
      (by change 0 ≤ 1 + (T - Real.artanh c); linarith)) _
  unfold finiteDoublingField
  apply mul_lt_mul_of_pos_left _ hτ
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [show d * (doublingSourceGamma γ b / (50*d)) = doublingSourceGamma γ b/50 by field_simp]
  change doublingSourceGamma γ b / 25 < c * modeBase A + 33/50*v at hm
  change doublingModeLower A d q.1 - (K + 11/10 * |Real.log (chordCutoff v d)|) ≤
    normalizedFiniteDoublingField d A q at hu
  change c * modeBase A - d * |A.background| * (1 + (T - Real.artanh c)) ≤
    d * doublingModeLower A d q.1 at h0
  linarith only [cost,h0,hm,hlog,mul_le_mul_of_nonneg_left hu hd.le]

theorem matched_vertical_embedding :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        IsClosedEmbedding (verticalFamily A τ d) ∧ sheetExterior A τ d ∧
        retainedSheets A τ d ⊆ {X | 1 ≤ ‖X‖} ∧
        retainedSheets A τ d ∩ {X | ‖X‖ = 1} =
          ⋃ i, rimMap A τ d i '' parameterRim A τ d i := by
  filter_upwards [matched_field_positive γ b,matched_sheet_embeddings γ b,
    self_mem_nhdsWithin] with d h e hd F hF
  change 0 < d at hd
  obtain ⟨z,hz,heq,hpos⟩ := h F hF
  obtain ⟨u,hu,_,hex,_,_,hi⟩ := e F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  subst u
  refine ⟨z,hz,heq,hi.mpr ?_,hex,hex.slice⟩
  intro p hp
  exact (lt_trans (mul_pos (finiteDoublingWaistScale_pos _ _)
    (div_pos (doublingSourceGamma_pos γ b) (by positivity))) (hpos _ hp.1)).ne'

end SteklovLean.Realization.Finite.BridgeScale
