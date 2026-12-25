module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleCollarExclusion

@[expose] public section

/-! Retained sheets near moving full poles, with no restriction on source height. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

theorem window_sheet_shift {G L : ℝ} (hg : 0 < G) (hl : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V, |A.background| ≤ L →
      (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      ∀ (i : Fin 2) (q : HalfCylinder (Real.artanh c)), poleSeparated A τ q →
      let Z := outerSheet c (doublingSheets τ d A i) q
      ‖Z‖ ≤ 2 + windowFactor * d⁻¹ ^ 10 → ‖Z-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 := by
  obtain ⟨ε,hε,E⟩ := endpoint_relative
  obtain ⟨δ,κ,hδ,hκ,H⟩ := outer_sheet_shift
  filter_upwards [relative_small hg hl hε,window_coefficient hg hl (show 0 < κ/10 by positivity),
    waist_eventually_small hg hδ,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/8)).filter_mono nhdsWithin_le_nhds]
    with d hs hw hd' hd hd1 hd2 v hv c τ A hbg hb hf i q hsep Z hz
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  let W := annulusCylinderPosition c q
  let N := articleAnnulusCylinderNormal c q
  let f := doublingSheets τ d A i
  have hn : ‖N‖ = 1 := by
    have h := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at h
    unfold N
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  obtain ⟨ht1,hsmall⟩ := hs v hv
  have hf' : |f q| ≤ |τ| * (L * (34/d + 3*(|Real.log τ| + modeConstant))) * ‖W‖ := by
    have h := doubling_relative (realizationCriticalParameter_ge_half hd1.le) hc.2
      (critical_neck_lower hd hd1) ht ht1 q τ hd
      (realizationCriticalParameter_criticality (by linarith)) A hbg hb hf hsep
    unfold f doublingSheets
    split <;> simpa only [abs_neg] using h
  have he : ‖W‖ ≤ 4+2*‖Z‖ := (E W N (f q) (annulusCylinderPosition_exterior hc.1 hc.2 q)
    hn (hf'.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg W)))).2.2
  have hu : ‖W‖ ≤ 10 * (windowFactor * d⁻¹ ^ 10) := by
    have h₁ : 8 ≤ d⁻¹ := by rw [le_inv_comm₀ (by norm_num) hd]; linarith
    have h₂ := Real.one_le_exp_iff.mpr (show 0 ≤ Real.artanh (Real.sqrt (1/2)) + 2 by
      linarith [Real.artanh_nonneg (Real.sqrt_nonneg (1/2))])
    unfold windowFactor at hz ⊢
    nlinarith [le_self_pow₀ (by linarith : 1 ≤ d⁻¹) (by decide : (10:ℕ) ≠ 0)]
  have hm := modeConstant_nonneg
  exact H hc.1 hc.2 (Real.sqrt_pos.mpr ht) (hd' _ hv) f q
    (hf'.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (by
      have hw' := (hw v hv).2
      change |τ| * (L * (34/d + 3*(|Real.log τ| + modeConstant))) *
        (windowFactor * d⁻¹ ^ 10) ≤ κ/10 * Real.sqrt τ at hw'
      linarith)))

def fullExclusion (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  IsClosed (retainedSheets A τ d) ∧ ∀ j : U, ∀ Z ∈ retainedSheets A τ d,
    dist Z (annulusCylinderPosition c (A.fullPole j).val) ≤ 15*Real.sqrt τ →
      4*Real.sqrt τ ≤ fullHorizontalRadius (A.fullPole j).val Z

theorem window_fullExclusion {G L : ℝ} (hg : 0 < G) (hl : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V, |A.background| ≤ L →
      (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      properCutPair τ d A → fullExclusion A τ d := by
  filter_upwards [window_sheet_shift (U := U) (V := V) hg hl,
    baseAway_separated (U := U) (V := V) hg,waist_eventually_small hg
      (show 0 < (1:ℝ)/16 by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d H E hs hd hd1 v hv c τ A hbg hb hf ha hp
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (finiteDoublingWaistScale_pos _ _)
  have hsep := E v hv A ha
  refine ⟨retainedSheets_closed hc.1 hc.2 hp hsep,?_⟩
  intro j Z hZ hx
  obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hZ
  let Z := outerSheet c (doublingSheets τ d A i) q
  let p := (A.fullPole j).val
  change dist Z (annulusCylinderPosition c p) ≤ 15*Real.sqrt τ at hx
  have hz : ‖Z‖ ≤ 2 + windowFactor * d⁻¹ ^ 10 := by
    have h := norm_sub_norm_le Z (annulusCylinderPosition c p)
    have hp' : ‖annulusCylinderPosition c p‖ ≤ windowFactor * d⁻¹ ^ 10 :=
      window_position hd hd1 p (ha j)
    have hsmall : Real.sqrt τ ≤ 1/16 := hs v hv
    rw [dist_eq_norm] at hx
    linarith
  have hw := H v hv A hbg hb hf i q (hsep q hq.1) hz
  have hu : centreDistance (seamPole A (.inl j)) q < 16*Real.sqrt τ := by
    change dist (annulusCylinderPosition c p) (annulusCylinderPosition c q) < _
    apply lt_of_le_of_lt (dist_triangle _ Z _)
    rw [dist_comm _ Z,dist_eq_norm Z (annulusCylinderPosition c q)]
    change ‖Z-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 at hw
    linarith
  exact (mem_iInter.mp hq.2 (.inl j)).resolve_left hu.not_ge

theorem matched_fullExclusion (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        fullExclusion A τ d := by
  obtain ⟨_,L,rfl,_,hL,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [P,window_fullExclusion (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b)) hL] with d p g F hF
  obtain ⟨z,hz,heq,_,hp,hv,hg,hb,hf,ha⟩ := p F hF
  exact ⟨z,hz,heq,g _ hv _ hg hb hf ha hp⟩


end SteklovLean.Realization.Finite.BridgeScale
