module

public import SteklovLean.Realization.Finite.ArticleBridgeNormalPieces
public import SteklovLean.Realization.Finite.ArticleDoublingSheetImmersion
public import SteklovLean.Realization.Finite.BoundaryFiniteHalfDiskAssembly
public import SteklovLean.Realization.Finite.GraphEquationDivergence

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The half gap of the doubling is regular up to the straight edge of the half
collar. The horizontal chart is inverted near each point by the inverse function
theorem, uniformly on the critical branch. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- A map close to a multiple of the identity on a ball has a regular inverse near each
value, which selects the only preimage in the ball. -/
theorem near_identity_inverse {H : Plane → Plane} {c ε : ℝ} {n : WithTop ℕ∞} (hc : 0 < c)
    (hL : LipschitzOnWith (1/2 : ℝ≥0) (fun w => c⁻¹ • H w-w) (ball 0 ε))
    (hs : ∀ w ∈ ball (0:Plane) ε, ContDiffAt ℝ n (fun w => c⁻¹ • H w-w) w)
    {w₀ : Plane} (hw : w₀ ∈ ball (0:Plane) ε) (hn0 : n ≠ 0 := by simp) :
    ∃ Ψ : Plane → Plane, ContDiffAt ℝ n Ψ (H w₀) ∧ Ψ (H w₀) = w₀ ∧
      ∀ᶠ y in 𝓝 (H w₀), ∀ w ∈ ball (0:Plane) ε, H w = y → w = Ψ y := by
  let D := fun w => c⁻¹ • H w-w
  have eH : H = fun w => c • (D w + w) := by
    funext w
    change H w = c • (c⁻¹ • H w - w + w)
    rw [sub_add_cancel,smul_inv_smul₀ hc.ne']
  have hD := hs w₀ hw
  have hH : ContDiffAt ℝ n H w₀ := by
    rw [eH]
    exact ContDiffAt.const_smul c (hD.add contDiffAt_id)
  have dD := (hD.differentiableAt hn0).hasFDerivAt
  let A : Plane →L[ℝ] Plane := c • (fderiv ℝ D w₀ + ContinuousLinearMap.id ℝ Plane)
  have hA : HasFDerivAt H A w₀ := by
    rw [eH]
    exact (dD.add (hasFDerivAt_id w₀)).const_smul c
  have hn : ‖fderiv ℝ D w₀‖ ≤ 1/2 := by
    simpa using norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hw) hL
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : fderiv ℝ D w₀ v + v = 0 := (smul_eq_zero.mp hv).resolve_left hc.ne'
    have h2 : ‖v‖ = ‖fderiv ℝ D w₀ v‖ := by
      rw [eq_neg_of_add_eq_zero_left h1,norm_neg]
    have h3 := (fderiv ℝ D w₀).le_of_opNorm_le hn v
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (A : Plane →ₗ[ℝ] Plane) inj).toContinuousLinearEquiv
  have ee : (e : Plane →L[ℝ] Plane) = A := by ext <;> rfl
  have he : HasFDerivAt H (e : Plane →L[ℝ] Plane) w₀ := ee ▸ hA
  have n0 : n ≠ 0 := hn0
  refine ⟨hH.localInverse he n0,hH.to_localInverse he n0,hH.localInverse_apply_image he n0,?_⟩
  obtain ⟨δ,hδ,left⟩ := Metric.eventually_nhds_iff_ball.mp
    (hH.hasStrictFDerivAt' he n0).eventually_left_inverse
  filter_upwards [ball_mem_nhds (H w₀) (show 0 < c*δ/2 by positivity)] with y hy w hwε e1
  have h1 : ‖D w - D w₀‖ ≤ 1/2*‖w-w₀‖ := by simpa using hL.norm_sub_le hwε hw
  have h2 : w - w₀ = c⁻¹ • (y - H w₀) - (D w - D w₀) := by
    simp only [D,e1,smul_sub]
    abel
  have h3 : ‖w-w₀‖ ≤ c⁻¹*‖y-H w₀‖ + 1/2*‖w-w₀‖ := by
    calc ‖w-w₀‖ = ‖c⁻¹ • (y - H w₀) - (D w - D w₀)‖ := congrArg norm h2
      _ ≤ ‖c⁻¹ • (y - H w₀)‖ + ‖D w - D w₀‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
        linarith
  rw [mem_ball,dist_eq_norm] at hy
  have h4 : c⁻¹*‖y-H w₀‖ < δ/2 := by
    rw [inv_mul_lt_iff₀ hc]
    linarith
  have h5 := left w (by rw [mem_ball,dist_eq_norm]; linarith)
  rw [e1] at h5
  exact h5.symm

/-- The area density of a graph loses one derivative. -/
theorem areaDensity_regular {P : Plane → ℝ} {x : Plane} (hP : ContDiffAt ℝ 7 P x) :
    ContDiffAt ℝ 6 (fun y : Plane =>
      heightGraphAreaDensity (fun z : ℂ => P (z.re,z.im)) ⟨y.1,y.2⟩) x := by
  let e : Plane → ℂ := fun x => ⟨x.1,x.2⟩
  have he : ContDiff ℝ ∞ e := by
    have : e = Complex.equivRealProdCLM.symm := by
      funext x
      apply Complex.ext <;> simp [e]
    rw [this]
    exact Complex.equivRealProdCLM.symm.contDiff
  let f := fun z : ℂ => P (z.re,z.im)
  have hf : ContDiffAt ℝ 7 f (e x) :=
    ContDiffAt.comp (g := P) (f := fun z : ℂ => (z.re,z.im)) (e x) hP
      (Complex.equivRealProdCLM.contDiff.contDiffAt)
  have hd : ContDiffAt ℝ 6 (fderiv ℝ f) (e x) := hf.fderiv_right (by norm_num)
  have hc : ContDiffAt ℝ 6 (fun x => fderiv ℝ f (e x)) x :=
    ContDiffAt.comp (g := fderiv ℝ f) (f := e) x hd (he.contDiffAt.of_le (by simp))
  have h1 := hc.clm_apply (contDiffAt_const (c := (1:ℂ)))
  have h2 := hc.clm_apply (contDiffAt_const (c := Complex.I))
  change ContDiffAt ℝ 6 (fun x => Real.sqrt (1+(fderiv ℝ f (e x) 1)^2+(fderiv ℝ f (e x) Complex.I)^2)) x
  refine ContDiffAt.sqrt ((contDiffAt_const.add (h1.pow 2)).add (h2.pow 2)) ?_
  positivity

/-- The denominator of the marked chart is smooth wherever the horizontal
coordinate does not vanish. -/
theorem verticalDenom_regular {c θ : ℝ} {w : Plane} (h : nativeBoundaryHorizontal c θ w ≠ 0) :
    ContDiffAt ℝ 6 (nativeBoundaryVerticalDenom c θ) w := by
  let X := fun w : Plane => (articleAnnulusHalfCenterFrame c θ 0).symm
    (annulusPosition c (Real.artanh c+w.1) (θ+w.2))
  have ne : X w + sphereChartXAxis ≠ 0 := by
    intro he
    apply h
    change ((sphereChartInverse (X w)).ofLp 0,(sphereChartInverse (X w)).ofLp 1) = 0
    simp [sphereChartInverse,he]
  have hm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => annulusPosition c q.1 q.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  have hf : ContDiff ℝ ∞ (fun X : ExteriorAmbient =>
      (articleAnnulusHalfCenterFrame c θ 0).symm X) :=
    (articleAnnulusHalfCenterFrame c θ 0).symm.toAffineIsometry.toContinuousAffineMap.contDiff
  have hq : ContDiff ℝ ∞ (fun w : Plane => (Real.artanh c+w.1,θ+w.2)) := by fun_prop
  have hX : ContDiffAt ℝ 6 X w := ((hf.comp (hm.comp hq)).of_le (by simp)).contDiffAt
  have hi := (sphereChartInverse_contDiffAt_of_not_southPole _ ne).of_le (m := 6) (by simp)
  have h1 : ContDiffAt ℝ 6 (fun w => sphereChartInverse (X w)) w :=
    ContDiffAt.comp (g := sphereChartInverse) (f := X) w hi hX
  exact ContDiffAt.comp (g := sphereChartDenom) (f := fun w => sphereChartInverse (X w)) w
    ((sphereChartDenom_contDiff.of_le le_top).contDiffAt) h1

theorem boundary_mark_distance {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ φ : Real.Angle) :
    centreDistance (boundaryCylinderPoint c θ) (boundaryCylinderPoint c φ) = c*angleChord (φ-θ) := by
  have ha : 0 ≤ angleChord (φ-θ) := norm_nonneg _
  have h0 : 0 ≤ centreDistance (boundaryCylinderPoint c θ) (boundaryCylinderPoint c φ) := dist_nonneg
  apply (sq_eq_sq₀ h0 (by positivity)).mp
  unfold centreDistance
  rw [ambient_chord_identity]
  change (annulusRadius c (Real.artanh c)-annulusRadius c (Real.artanh c))^2 +
    annulusRadius c (Real.artanh c)*annulusRadius c (Real.artanh c)*angleChord (φ-θ)^2 +
      (neckScale c * (Real.artanh c-Real.artanh c))^2 = _
  rw [annulusRadius_boundary hc hc1]
  ring

omit [Fintype U] [Fintype V] in
/-- Points of the chart near a boundary mark, other than the mark, are not poles. -/
theorem chart_point_ne_pole {c τ : ℝ} (hc : 0 < c) (hc1 : c < 1) {A : FiniteDoublingData c U V}
    (hsep : separateShells A τ) (hp : ∀ k, Real.artanh c + 1 ≤ ((A.fullPole k).1.1 : ℝ))
    (j : V) {w : Plane} (hw : 0 ≤ w.1) (hw0 : w ≠ 0) (hn : ‖w‖ ≤ 16*Real.sqrt τ)
    (hsmall : 16*Real.sqrt τ < 1) (k : U ⊕ V) :
    (⟨⟨Real.artanh c+w.1,le_add_of_nonneg_right hw⟩,
      ((Real.Angle.toReal (A.boundaryAngle j)+w.2 : ℝ) : AddCircle (2*Real.pi))⟩ :
        HalfCylinder (Real.artanh c)) ≠ seamPole A k := by
  intro e
  have h1 := (norm_fst_le w).trans hn
  have h2 := (norm_snd_le w).trans hn
  rw [Real.norm_eq_abs] at h1 h2
  cases k with
  | inl k =>
    have e1 : Real.artanh c+w.1 = ((A.fullPole k).1.1 : ℝ) :=
      congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) e
    linarith [hp k,le_abs_self w.1]
  | inr k =>
    have e1 : Real.artanh c+w.1 = Real.artanh c :=
      congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) e
    have e2 : ((Real.Angle.toReal (A.boundaryAngle j)+w.2 : ℝ) : Real.Angle) = A.boundaryAngle k :=
      congrArg (fun q : HalfCylinder (Real.artanh c) => q.2) e
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal] at e2
    by_cases hjk : k = j
    · subst k
      have h0 : (w.2 : Real.Angle) = 0 := by simpa using e2
      have h3 := Real.Angle.toReal_coe_eq_self_iff.mpr
        ⟨(abs_lt.mp (show |w.2| < Real.pi by linarith [Real.pi_gt_three])).1,
          (abs_lt.mp (show |w.2| < Real.pi by linarith [Real.pi_gt_three])).2.le⟩
      rw [h0,Real.Angle.toReal_zero] at h3
      exact hw0 (Prod.ext (by simpa using e1) h3.symm)
    · have hd : centreDistance (boundaryCylinderPoint c (A.boundaryAngle j))
          (boundaryCylinderPoint c (A.boundaryAngle k)) ≤ 16*Real.sqrt τ := by
        rw [boundary_mark_distance hc hc1]
        have h4 : (show Real.Angle from A.boundaryAngle k) - (show Real.Angle from A.boundaryAngle j) =
            (w.2 : Real.Angle) := by
          rw [← e2]
          exact add_sub_cancel_left _ _
        rw [h4]
        have h5 := angleChord_coe_le_abs w.2
        have h6 : 0 ≤ angleChord (w.2 : Real.Angle) := norm_nonneg _
        nlinarith
      have hne : (Sum.inr j : U ⊕ V) ≠ .inr k := fun h => hjk (Sum.inr.inj h).symm
      have hk : centreDistance (boundaryCylinderPoint c (A.boundaryAngle k))
          (boundaryCylinderPoint c (A.boundaryAngle k)) ≤ 16*Real.sqrt τ := by
        unfold centreDistance
        rw [dist_self]
        positivity
      exact Set.disjoint_left.mp (hsep hne) hd hk

/-- The half gap field of the doubling over a half collar, in the horizontal chart. -/
def collarGapField {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (j : V)
    (P : Plane → ℝ) (v : ℂ → ℝ) : Prop :=
  let θ := Real.Angle.toReal (A.boundaryAngle j)
  ∀ x ∈ halfCollar (Real.sqrt τ), ContDiffAt ℝ 7 P x ∧ ∃ w : Plane, 0 ≤ w.1 ∧ ‖w‖ ≤ 4*‖x‖ ∧
    nativeBoundaryHorizontal c θ w = x ∧ nativeBoundaryChartHeight c θ w = P x ∧
    gapPlane v x = heightGraphAreaDensity (fun z : ℂ => P (z.re,z.im)) ⟨x.1,x.2⟩ *
      finiteDoublingVerticalHalfGapPullback θ τ d A w

theorem doubling_gap_regular :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < 1/2 → ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ ε →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      separateShells A τ → ∀ (j : V) (P : Plane → ℝ) (v : ℂ → ℝ), collarGapField A τ d j P v →
        collarRegular (Real.sqrt τ) (gapPlane v) := by
  obtain ⟨η,hη,I⟩ := criticalBranch_native_normalized_displacement 6
  refine ⟨min (η/32) (1/32),by positivity,?_⟩
  intro d hd hd1 τ ht hτ A hp hsep j P v hv x hx
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let θ := Real.Angle.toReal (A.boundaryAngle j)
  let H := nativeBoundaryHorizontal c θ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨s1,s2⟩ := le_min_iff.mp hτ
  change ρ ≤ _ at s1 s2
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact hd.ne'
  have nm (y : Plane) (hy : y ∈ halfCollar ρ) : ‖y‖ ≤ 4*ρ :=
    (physicalRadiusFlatDisplacement_norm_bounds y).1.trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,hy.2.2⟩)
  obtain ⟨_,hL,hs⟩ := I d hd hd1.le (A.boundaryAngle j)
  obtain ⟨hP,w₀,h0,hn0,e0,_,_⟩ := hv x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hx.2.1
    simp [articlePregluingRadiusSq] at this
    nlinarith
  have hw00 : w₀ ≠ 0 := by
    intro e
    have hz : nativeBoundaryHorizontal c θ 0 = 0 := by
      have := (I d hd hd1.le (A.boundaryAngle j)).1
      have h1 : c⁻¹ • nativeBoundaryHorizontal c θ 0 = 0 := by simpa only [sub_zero] using this
      exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hc.1.ne')
    apply hx0
    rw [← e0,e]
    exact hz
  have hn16 : ‖w₀‖ ≤ 16*ρ := by linarith [nm x hx]
  have hball (y : Plane) (hy : y ∈ halfCollar ρ) (w : Plane) (h : ‖w‖ ≤ 4*‖y‖) :
      w ∈ ball (0:Plane) η := by
    rw [mem_ball,dist_zero_right]
    linarith [nm y hy]
  obtain ⟨Ψ,hΨ,Ψ0,uniq⟩ := near_identity_inverse (n := 7) (H := H) hc.1 hL
    (fun w hw => (hs w hw).of_le (by norm_num)) (hball x hx w₀ hn0)
  rw [show H w₀ = x from e0] at hΨ Ψ0 uniq
  obtain ⟨G,hG,eG⟩ := doubling_lifts hc.1 hc.2 hcrit τ d A hp
    (t := Real.artanh c+w₀.1) (φ := θ+w₀.2) (le_add_of_nonneg_right h0)
    (chart_point_ne_pole hc.1 hc.2 hsep hp j h0 hw00 hn16 (by linarith)) 1
  have hΨ6 : ContDiffAt ℝ 6 Ψ x := hΨ.of_le (by norm_num)
  let Z : Plane → Plane := fun y => (Real.artanh c+(Ψ y).1,θ+(Ψ y).2)
  have hZ : ContDiffAt ℝ 6 Z x :=
    (contDiffAt_const.add hΨ6.fst).prodMk (contDiffAt_const.add hΨ6.snd)
  have Zx : Z x = (Real.artanh c+w₀.1,θ+w₀.2) := by simp only [Z,Ψ0]
  have t1 : ContDiffAt ℝ 6 (fun y => G (Z y)) x :=
    ContDiffAt.comp (g := G) (f := Z) x (by rw [Zx]; exact hG.of_le (by simp)) hZ
  have t2 : ContDiffAt ℝ 6 (fun y => nativeBoundaryVerticalDenom c θ (Ψ y)) x := by
    refine ContDiffAt.comp (g := nativeBoundaryVerticalDenom c θ) (f := Ψ) x ?_ hΨ6
    rw [Ψ0]
    exact verticalDenom_regular (by rw [e0]; exact hx0)
  refine ⟨_,(areaDensity_regular hP).mul (t2.mul t1),?_⟩
  have cZ : ∀ᶠ y in 𝓝 x, ∀ h : Real.artanh c ≤ (Z y).1,
      doublingSheets τ d A 1 (⟨(Z y).1,h⟩,((Z y).2 : AddCircle (2*Real.pi))) = G (Z y) := by
    have eG' : ∀ᶠ y in 𝓝 (Z x), ∀ h : Real.artanh c ≤ y.1,
        doublingSheets τ d A 1 (⟨y.1,h⟩,(y.2 : AddCircle (2*Real.pi))) = G y := by
      rw [Zx]
      exact eG
    exact hZ.continuousAt.eventually eG'
  filter_upwards [cZ.filter_mono nhdsWithin_le_nhds,uniq.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with y e1 e2 hy
  obtain ⟨_,w,h1,hn1,e3,_,e4⟩ := hv y hy
  have e5 := e2 w (hball y hy w hn1) e3
  subst e5
  rw [e4]
  congr 1
  have hT : Real.artanh c ≤ (Z y).1 := le_add_of_nonneg_right h1
  have k := e1 hT
  unfold finiteDoublingVerticalHalfGapPullback
  rw [dite_eq_left hT]
  dsimp only
  unfold nativeBoundaryVerticalDenom finiteDoublingBridgeUpperGraph finiteDoublingBridgeLowerGraph
  rw [← k]
  unfold doublingSheets
  rw [ite_eq_right (by decide)]
  congr 1
  ring

end SteklovLean.Realization.Finite.BridgeScale
