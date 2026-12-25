module

public import SteklovLean.Realization.Finite.AnnulusGraphBoundarySource
public import SteklovLean.Realization.Finite.ArticleRimCrossing

@[expose] public section

/-! The two signed endpoints of a half rim in the inverse sphere chart. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

variable {c : ℝ}

theorem outerSheet_sphere :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ (f : HalfCylinder (Real.artanh c) → ℝ) (θ : Real.Angle),
      |f (boundaryCylinderPoint c θ)| < ε →
      ‖outerSheet c f (boundaryCylinderPoint c θ)‖ = 1 := by
  obtain ⟨ε,hε,H⟩ := AnnulusGraph.sphere_endpoint
  refine ⟨ε,hε,?_⟩
  intro c hc hc1 f θ hf
  obtain ⟨a,rfl⟩ := Quotient.exists_rep θ
  let q := boundaryCylinderPoint c (a : Real.Angle)
  change ‖AnnulusGraph.endpoint ((annulusCylinderPosition c q,articleAnnulusCylinderNormal c q),f q)‖ = 1
  have e : q = (q.1,(a : AddCircle (2*Real.pi))) := rfl
  rw [e,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
  exact H hc hc1 hf

def rimFrame (c : ℝ) (θ : Real.Angle) := articleAnnulusInverseFrameLinear c θ.toReal 0

theorem rimFrame_norm (θ : Real.Angle) (Z : ExteriorAmbient) :
    ‖rimFrame c θ Z‖ = ‖Z‖ := by
  let R := (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ.toReal : Real.Angle)).symm.trans
    (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0)
  exact R.norm_map Z

theorem rimFrame_angular (hc : 0 < c) (hc1 : c < 1) (θ : Real.Angle) (s : ℝ) :
    (rimFrame c θ (annulusCylinderPosition c
      (angularRay (boundaryCylinderPoint c θ) s))).ofLp 1 = c * Real.sin s := by
  let T := Real.artanh c
  let a := θ.toReal
  let R := (articleAnnulusAzimuthRotationLinearIsometryEquiv (a : Real.Angle)).symm.trans
    (articleHalfRecenteringQTransposeLinearIsometryEquiv (articleAnnulusBoundaryChartDisplacement c) 0)
  have e : annulusCylinderPosition c (angularRay (boundaryCylinderPoint c θ) s) =
      annulusPosition c T (a+s) := by
    have h := annulusCylinderPosition_coe c (boundaryCylinderPoint c θ).1 (a+s)
    rw [AddCircle.coe_add,show (a : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal θ] at h
    exact h
  rw [e]
  have h := R.inner_map_map (annulusPosition c T (a+s) - annulusPosition c T a)
    (annulusAngleVector c T a)
  have ha := (articleActualAnnulusChart_angle_hasDerivAt hc hc1 a 0).unique
    (articleActualAnnulusChart_angle_derivative_zero_slope hc hc1 a)
  have h0 : R (annulusPosition c T a) = sphereChartXAxis :=
    articleAnnulusHalfCenterFrame_symm_center hc hc1 a 0
  change R (annulusAngleVector c T a) = _ at ha
  have hp := annulusDisplacement_inner_angle c T a (0,s)
  simp only [add_zero] at hp
  rw [map_sub,h0,ha,inner_smul_right,EuclideanSpace.inner_single_right,hp] at h
  have hr : neckScale c * Real.cosh T = c := annulusRadius_boundary hc hc1
  simp [sphereChartXAxis] at h
  change (R (annulusPosition c T (a+s))).ofLp 1 = _
  apply mul_left_cancel₀ hc.ne'
  rw [h,show c * (c * Real.sin s) = (neckScale c * Real.cosh T)^2 * Real.sin s by rw [hr]; ring]
  ring

theorem signed_chart_endpoint {ρ b : ℝ} (hr : 0 < ρ) {X : ExteriorAmbient}
    (hx : ‖X‖ = 1) (hd : ‖X-sphereChartXAxis‖ ≤ 1/2)
    (hb : |X.ofLp 1-b| ≤ ρ/4)
    (he : (sphereChartInverse X).ofLp 0 ^ 2 + (sphereChartInverse X).ofLp 1 ^ 2 = (4*ρ)^2) :
    (sphereChartInverse X).ofLp 0 = 0 ∧
    (b < 0 → (sphereChartInverse X).ofLp 1 = -(4*ρ)) ∧
    (0 < b → (sphereChartInverse X).ofLp 1 = 4*ρ) := by
  have h0 : (sphereChartInverse X).ofLp 0 = 0 := by rw [sphereChartInverse_axis_coord,hx]; ring
  rw [h0,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have ha : 1 ≤ ‖X + sphereChartXAxis‖ := by
    have h := norm_add_le (X + sphereChartXAxis) (X - sphereChartXAxis)
    rw [show X + sphereChartXAxis + (X - sphereChartXAxis) = (2 : ℝ) • X by
      rw [two_smul]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),hx] at h
    linarith
  have hp : 0 < ‖X+sphereChartXAxis‖ := by linarith
  have H : (sphereChartInverse X).ofLp 1 * ‖X+sphereChartXAxis‖^2 = 4 * X.ofLp 1 := by
    rw [sphereChartInverse_first_transverse_coord]
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ ‖X+sphereChartXAxis‖^2 by nlinarith) hr.le
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  refine ⟨h0,fun h => ?_,fun h => ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · rw [e] at H
      linarith
    · exact e
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · exact e
    · rw [e] at H
      linarith

def halfRimPoint (c : ℝ) (θ : Real.Angle) (Z : ExteriorAmbient) (y : ℝ) :=
  let X := rimFrame c θ Z
  ‖Z‖ = 1 ∧ sphereChart (sphereChartInverse X) = X ∧
    (sphereChartInverse X).ofLp 0 = 0 ∧ (sphereChartInverse X).ofLp 1 = y

theorem small_halfRimPoint :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ {c ρ : ℝ}, 0 < c → c < 1 → 0 < ρ → ρ ≤ δ →
      ∀ (θ : Real.Angle) (s : ℝ) (f : HalfCylinder (Real.artanh c) → ℝ),
      let p := boundaryCylinderPoint c θ
      let q := angularRay p s
      let Z := outerSheet c f q
      let X := rimFrame c θ Z
      centreDistance p q ≤ 15*ρ → |f q| ≤ κ*ρ → X + sphereChartXAxis ≠ 0 →
      (sphereChartInverse X).ofLp 0 ^ 2 + (sphereChartInverse X).ofLp 1 ^ 2 = (4*ρ)^2 →
      (Real.sin s < 0 → halfRimPoint c θ Z (-(4*ρ))) ∧
      (0 < Real.sin s → halfRimPoint c θ Z (4*ρ)) := by
  obtain ⟨δ,κ,hδ,hκ,H⟩ := outer_sheet_shift
  obtain ⟨ε,hε,E⟩ := outerSheet_sphere
  refine ⟨min δ (min (ε/2) (1/32)),min κ 1,by positivity,by positivity,?_⟩
  intro c ρ hc hc1 hr hs θ s f p q Z X hq hf hv he
  obtain ⟨hδ',hs'⟩ := le_min_iff.mp hs
  obtain ⟨hε',hr'⟩ := le_min_iff.mp hs'
  have hz : ‖Z‖ = 1 := E hc hc1 f q.2
    (lt_of_le_of_lt (hf.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le))
      (by linarith))
  let W := annulusCylinderPosition c q
  have hw : ‖Z-W‖ ≤ ρ/4 := H hc hc1 hr hδ' f q
    (hf.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))
  have hd : ‖X-sphereChartXAxis‖ ≤ 1/2 := by
    refine (boundary_frame_band hc hc1 θ Z).1.le.trans ?_
    have hh := norm_add_le (Z-W) (W-annulusCylinderPosition c p)
    rw [sub_add_sub_cancel] at hh
    have hw' : ‖W-annulusCylinderPosition c p‖ = centreDistance p q := by
      rw [centreDistance,dist_comm,dist_eq_norm_sub]
    change ‖Z-annulusCylinderPosition c p‖ ≤ _
    linarith
  have hb : |X.ofLp 1-c*Real.sin s| ≤ ρ/4 := by
    rw [← rimFrame_angular hc hc1 θ s]
    have hm := PiLp.norm_apply_le (rimFrame c θ (Z-W)) (1 : Fin 3)
    rw [Real.norm_eq_abs,rimFrame_norm,map_sub] at hm
    exact hm.trans hw
  have hx : ‖X‖ = 1 := (rimFrame_norm θ Z).trans hz
  obtain ⟨h0,hl,hu⟩ := signed_chart_endpoint hr hx hd hb he
  have h := sphereChart_rightInverse X hv
  exact ⟨fun hs => ⟨hz,h,h0,hl (mul_neg_of_pos_of_neg hc hs)⟩,
    fun hs => ⟨hz,h,h0,hu (mul_pos hc hs)⟩⟩

variable {U V : Type} [Fintype U] [Fintype V]

def halfRimEndpoints (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ i v, ∃ s ∈ Ioo (-Real.pi) 0, ∃ t ∈ Ioo 0 Real.pi,
    let q := angularRay (seamPole A (.inr v))
    let Z := fun a => outerSheet c (doublingSheets τ d A i) (q a)
    rimAtAngle A τ d i (.inr v) s ∧ rimAtAngle A τ d i (.inr v) t ∧
    q s ∈ verticalSheets A τ d i ∧ q t ∈ verticalSheets A τ d i ∧
    Z s ≠ Z t ∧ halfRimPoint c (A.boundaryAngle v) (Z s) (-(4*Real.sqrt τ)) ∧
      halfRimPoint c (A.boundaryAngle v) (Z t) (4*Real.sqrt τ)

theorem window_halfRimEndpoints {G ε : ℝ} (hg : 0 < G) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, seamGap A ε →
        Real.sqrt τ ≤ δ → smallWindow d τ κ A → rimIncidence A τ d →
        properCutPair τ d A → halfRimEndpoints A τ d := by
  obtain ⟨δ,κ,hδ,hκ,H⟩ := small_halfRimPoint
  refine ⟨δ,κ,hδ,hκ,?_⟩
  filter_upwards [ambient_shell_separation (U := U) (V := V) hg he he1,
    baseAway_separated (U := U) (V := V) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with d e b hd hd1 u hu τ A ha hs hw hi hp i v
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,hd1⟩)
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (finiteDoublingWaistScale_pos _ _)
  let j : U ⊕ V := .inr v
  let q := angularRay (seamPole A j)
  let f := doublingSheets τ d A i
  let Z := fun a => outerSheet _ f (q a)
  have hb := b u hu A (fun k => by
    have h := ha.1 (.inl k)
    change ((A.fullPole k).val.1 : ℝ) ≤ _ at h
    linarith)
  have hcl : IsClosed (verticalSheets A τ d i) :=
    verticalDomain_closed hc.1 hc.2 A _ _ (hp i _ (baseAway_closed hc.1 hc.2 A _) hb).1
  have aux (a : ℝ) (h : rimAtAngle A τ d i j a) :
      (Real.sin a < 0 → halfRimPoint (realizationCriticalParameter d) (A.boundaryAngle v) (Z a) (-(4*Real.sqrt τ))) ∧
      (0 < Real.sin a → halfRimPoint (realizationCriticalParameter d) (A.boundaryAngle v) (Z a) (4*Real.sqrt τ)) := by
    obtain ⟨_,hl,hhi,hv⟩ := h
    have ⟨hsep,ht⟩ := e u hu A ha j (q a) (by linarith) (by linarith)
    have hf : |f (q a)| ≤ κ*Real.sqrt τ := by
      unfold f doublingSheets
      split <;> simpa only [abs_neg] using hw _ ht hsep
    exact H hc.1 hc.2 hr hs (A.boundaryAngle v) a f hhi hf hv.1 hv.2
  obtain ⟨s,hs',t,ht',_,h₁,h₂⟩ := hi.2.2 i j
  have hneg := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hs'.2)
    (show -s < Real.pi by linarith [hs'.1])
  rw [Real.sin_neg] at hneg
  have hL := (aux s h₁).1 (neg_pos.mp hneg)
  have hR := (aux t h₂).2 (Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2)
  refine ⟨s,hs',t,ht',h₁,h₂,frontier_subset_iff_isClosed.mpr hcl h₁.1,
    frontier_subset_iff_isClosed.mpr hcl h₂.1,?_,hL,hR⟩
  change Z s ≠ Z t
  intro eq
  have h := hL.2.2.2
  rw [eq,hR.2.2.2] at h
  linarith

theorem matched_halfRimEndpoints (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        halfRimEndpoints A τ d := by
  obtain ⟨ε,he,he1,E⟩ := matched_seam_gap γ b
  obtain ⟨δ,κ,hδ,hκ,H⟩ := window_halfRimEndpoints (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b)) he he1
  obtain ⟨r,rfl,_,W⟩ := matched_window_height γ b
  obtain ⟨r,L,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [E,H,W δ κ hδ hκ,P,matched_rimIncidence γ b] with d e h w p m F hF
  obtain ⟨z,hz,heq,hs,_,hw,hv,_⟩ := w F hF
  obtain ⟨a,ha,_,_,hp,_⟩ := p F hF
  obtain ⟨u,hu,_,hi⟩ := m F hF
  have ea : a = z := Subtype.ext (ha.trans hz.symm)
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  subst a u
  exact ⟨z,hz,heq,h _ hv _ (e F hF z hz).1 hs hw hi hp⟩

theorem genusZero_halfRimEndpoints (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, halfRimEndpoints (genusZeroNativeData b d) (genusZeroWaist b d) d := by
  obtain ⟨ε,he,he1,E⟩ := genusZero_seam_gap b
  obtain ⟨δ,κ,hδ,hκ,H⟩ := window_halfRimEndpoints (U := Fin 0) (V := ZMod b)
    (genusZeroGamma_pos b) he he1
  filter_upwards [E,H,genusZero_window_height b hδ hκ,genusZero_proper_cuts b,
    genusZero_rimIncidence b] with d e h w p m
  exact h _ le_rfl _ e.1 w.1 w.2.2 m p.2

end SteklovLean.Realization.Finite.BridgeScale
