module

public import SteklovLean.Realization.Finite.ArticleForcedAttachment
public import SteklovLean.Realization.Finite.ArticleRimEndpoints

@[expose] public section

/-! Localizing all retained sheets near a boundary bridge, including sources far along the end. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def retainedSheets (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ⋃ i, outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i

def halfExclusion (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  IsClosed (retainedSheets A τ d) ∧ ∀ j : V, ∀ X : ExteriorAmbient,
    ‖X-sphereChartXAxis‖ ≤ 15*Real.sqrt τ →
    articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0 X ∈
      retainedSheets A τ d → (4*Real.sqrt τ)^2 ≤ halfProjectedSq X

theorem retainedSheets_closed (hc : 0 < c) (hc1 : c < 1) (hp : properCutPair τ d A)
    (hsep : ∀ x ∈ baseAway A (Real.sqrt τ), poleSeparated A τ x) :
    IsClosed (retainedSheets A τ d) := by
  apply isClosed_iUnion_of_finite
  intro i
  have h := (hp i _ (baseAway_closed hc hc1 A _) hsep).1
  exact (hp i _ (verticalDomain_closed hc hc1 A _ _ h) (fun x hx => hsep x hx.1)).2.2.1

theorem bounded_sheet_shift {G L : ℝ} (hg : 0 < G) (hl : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V, |A.background| ≤ L →
      (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      ∀ (i : Fin 2) (q : HalfCylinder (Real.artanh c)), poleSeparated A τ q →
      let Z := outerSheet c (doublingSheets τ d A i) q
      ‖Z‖ ≤ 2 → ‖Z-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 := by
  obtain ⟨ε,hε,E⟩ := endpoint_relative
  obtain ⟨δ,κ,hδ,hκ,H⟩ := outer_sheet_shift
  filter_upwards [relative_small hg hl hε,window_coefficient hg hl hκ,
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
  have hu : ‖W‖ ≤ windowFactor * d⁻¹ ^ 10 := by
    have h₁ : 8 ≤ d⁻¹ := by rw [le_inv_comm₀ (by norm_num) hd]; linarith
    have h₂ := Real.one_le_exp_iff.mpr (show 0 ≤ Real.artanh (Real.sqrt (1/2)) + 2 by
      linarith [Real.artanh_nonneg (Real.sqrt_nonneg (1/2))])
    unfold windowFactor
    nlinarith [le_self_pow₀ (by linarith : 1 ≤ d⁻¹) (by decide : (10:ℕ) ≠ 0)]
  have hm := modeConstant_nonneg
  exact H hc.1 hc.2 (Real.sqrt_pos.mpr ht) (hd' _ hv) f q
    (hf'.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (hw v hv).2))

theorem window_halfExclusion {G L : ℝ} (hg : 0 < G) (hl : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V, |A.background| ≤ L →
      (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      properCutPair τ d A → sheetBands A τ d → halfExclusion A τ d := by
  filter_upwards [bounded_sheet_shift (U := U) (V := V) hg hl,
    baseAway_separated (U := U) (V := V) hg,waist_eventually_small hg
      (show 0 < (1:ℝ)/16 by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d H E hs hd hd1 v hv c τ A hbg hb hf ha hp hband
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (finiteDoublingWaistScale_pos _ _)
  have hsep := E v hv A ha
  refine ⟨retainedSheets_closed hc.1 hc.2 hp hsep,?_⟩
  intro j X hx hX
  obtain ⟨i,q,hq,he⟩ := mem_iUnion.mp hX
  let θ := Real.Angle.toReal (A.boundaryAngle j)
  let Z := outerSheet c (doublingSheets τ d A i) q
  let p := boundaryCylinderPoint c (A.boundaryAngle j)
  have heq : rimFrame c (A.boundaryAngle j) Z = X := by
    change (articleAnnulusHalfCenterFrame c θ 0).symm Z = X
    change Z = articleAnnulusHalfCenterFrame c θ 0 X at he
    rw [he,AffineIsometryEquiv.symm_apply_apply]
  have hz : ‖Z‖ ≤ 2 := by
    have h := norm_sub_norm_le X sphereChartXAxis
    have h0 : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
    rw [← rimFrame_norm (c := c) (A.boundaryAngle j),heq]
    have hsmall : Real.sqrt τ ≤ 1/16 := hs v hv
    linarith
  have hw := H v hv A hbg hb hf i q (hsep q hq.1) hz
  have hh : ‖Z-annulusCylinderPosition c p‖ ≤ 15*Real.sqrt τ := by
    rw [← (boundary_frame_band hc.1 hc.2 (A.boundaryAngle j) Z).1]
    exact heq.symm ▸ hx
  have hu : centreDistance (seamPole A (.inr j)) q < 16*Real.sqrt τ := by
    have h := dist_triangle (annulusCylinderPosition c q) Z (annulusCylinderPosition c p)
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev (annulusCylinderPosition c q) Z,norm_sub_rev (annulusCylinderPosition c q) (annulusCylinderPosition c p)] at h
    change ‖Z-annulusCylinderPosition c q‖ ≤ Real.sqrt τ/4 at hw
    change dist (annulusCylinderPosition c p) (annulusCylinderPosition c q) < _
    rw [dist_eq_norm]
    linarith
  have hcut := (mem_iInter.mp hq.2 (.inr j)).resolve_left hu.not_ge
  have hvalid := (hband i (.inr j) q (hq.1 _) hu.le).1
  change halfCutTest (Real.sqrt τ) (rimFrame c (A.boundaryAngle j) Z) at hcut
  rw [← heq]
  exact (halfCutTest_iff hvalid).mp hcut

theorem matched_halfExclusion (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        halfExclusion A τ d := by
  obtain ⟨_,L,rfl,_,hL,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [P,matched_sheet_bands γ b,window_halfExclusion (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b)) hL] with d p b' g F hF
  obtain ⟨z,hz,heq,_,hp,hv,hg,hb,hf,ha⟩ := p F hF
  obtain ⟨x,hx,_,hm⟩ := b' F hF
  have ex : x = z := Subtype.ext (hx.trans hz.symm)
  subst x
  exact ⟨z,hz,heq,g _ hv _ hg hb hf ha hp hm⟩

theorem genusZero_halfExclusion (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, halfExclusion (genusZeroNativeData b d) (genusZeroWaist b d) d := by
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  filter_upwards [hlim,genusZero_proper_cuts b,genusZero_sheet_bands b,
    window_halfExclusion (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hl]
    with d hbg p m H
  refine H _ le_rfl (genusZeroNativeData b d) hbg.le ?_ ?_ (fun k => Fin.elim0 k) p.2 m
  · simp [genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  · simpa [genusZeroNativeData] using hl.le

end SteklovLean.Realization.Finite.BridgeScale
