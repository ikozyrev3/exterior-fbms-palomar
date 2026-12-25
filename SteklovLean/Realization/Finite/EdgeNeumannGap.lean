module

public import SteklovLean.Realization.Finite.EdgeNeumann

@[expose] public section

/-!
# The Neumann condition of the gap at a half centre

The gap of a half centre is the area density of the middle graph times the chart factor times the field of the doubling. The
Robin condition of the field compensates the derivative of the chart factor, so the gap satisfies the Neumann condition.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale InitialError
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

theorem boundary_distance {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ φ : Real.Angle) :
    centreDistance (boundaryCylinderPoint c θ) (boundaryCylinderPoint c φ) = c*angleChord (φ-θ) := by
  have ha : 0 ≤ angleChord (φ-θ) := norm_nonneg _
  have h0 : 0 ≤ centreDistance (boundaryCylinderPoint c θ) (boundaryCylinderPoint c φ) := dist_nonneg
  apply (sq_eq_sq₀ h0 (by positivity)).mp
  unfold centreDistance
  rw [ambient_chord_identity]
  change (annulusRadius c (Real.artanh c)-annulusRadius c (Real.artanh c))^2+
    annulusRadius c (Real.artanh c)*annulusRadius c (Real.artanh c)*angleChord (φ-θ)^2+
      (neckScale c*(Real.artanh c-Real.artanh c))^2 = _
  rw [annulusRadius_boundary hc hc1]
  ring

/-- Points of the edge near a half centre are not centres. -/
theorem edge_separated {c τ : ℝ} {A : FiniteDoublingData c U V} (hc : 0 < c) (hc1 : c < 1) (hsep : separateShells A τ)
    (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/16) (j : V) {t : ℝ} (t0 : t ≠ 0) (ht : |t| ≤ 16*Real.sqrt τ) (l : V) :
    ((Real.Angle.toReal (A.boundaryAngle j)+t : ℝ) : AddCircle (2*Real.pi)) ≠ A.boundaryAngle l := by
  intro e
  let φ : Real.Angle := A.boundaryAngle j
  let ψ : Real.Angle := A.boundaryAngle l
  have e' : ψ = φ+(t : Real.Angle) := by
    have h : ((φ.toReal+t : ℝ) : Real.Angle) = ψ := e
    rw [← h,Real.Angle.coe_add,Real.Angle.coe_toReal]
  by_cases h : l = j
  · have h₀ : ψ = φ := congrArg A.boundaryAngle h
    have h₁ : (t : Real.Angle) = 0 := by
      rw [h₀] at e'
      exact left_eq_add.mp e'
    have h₂ : (t : Real.Angle).toReal = t := by
      rw [Real.Angle.toReal_coe_eq_self_iff]
      have := abs_le.mp ht
      have := Real.pi_gt_three
      constructor <;> linarith
    rw [h₁,Real.Angle.toReal_zero] at h₂
    exact t0 h₂.symm
  · refine (disjoint_left.mp (hsep (show (Sum.inr j : U ⊕ V) ≠ .inr l from fun h' => h (Sum.inr_injective h').symm)))
      (a := boundaryCylinderPoint c ψ) ?_ ?_
    · change centreDistance (boundaryCylinderPoint c φ) (boundaryCylinderPoint c ψ) ≤ _
      rw [boundary_distance hc hc1,e',add_sub_cancel_left]
      have h₁ := angleChord_coe_le_abs t
      have h₂ : 0 ≤ angleChord (t : Real.Angle) := norm_nonneg _
      nlinarith
    · change centreDistance (boundaryCylinderPoint c ψ) (boundaryCylinderPoint c ψ) ≤ _
      rw [centreDistance,dist_self]
      positivity

/-- **The gap of a half centre satisfies the Neumann condition** at the points of the edge between the radii `ρ` and `4ρ`. -/
theorem gap_neumann : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
    let c := realizationCriticalParameter d
    ∀ (A : FiniteDoublingData c U V) {τ : ℝ}, 0 < Real.sqrt τ → Real.sqrt τ ≤ ε → separateShells A τ → ∀ (j : V)
      {P : Plane → ℝ} {v : ℂ → ℝ}, markedGraph c (Real.Angle.toReal (A.boundaryAngle j)) (Real.sqrt τ) P →
      (∀ x ∈ halfCollar (Real.sqrt τ), ∃ w : Plane, 0 ≤ w.1 ∧ ‖w‖ ≤ 4*‖x‖ ∧
        nativeBoundaryHorizontal c (Real.Angle.toReal (A.boundaryAngle j)) w = x ∧
        gapPlane v x = heightGraphAreaDensity (fun z : ℂ => P (z.re,z.im)) ⟨x.1,x.2⟩ *
          finiteDoublingVerticalHalfGapPullback (Real.Angle.toReal (A.boundaryAngle j)) τ d A w) →
      ∀ y, Real.sqrt τ < |y| → |y| < 4*Real.sqrt τ → ∀ {G : Plane → ℝ}, ContDiffAt ℝ 2 G (0,y) →
        gapPlane v =ᶠ[𝓝[halfPlane] (0,y)] G → fderiv ℝ G (0,y) (1,0) = 0 := by
  obtain ⟨ε₁,hε₁,curve⟩ := edge_curve
  obtain ⟨ε₂,hε₂,middle⟩ := markedGraph_neumann
  refine ⟨min (min ε₁ ε₂) (1/16),by positivity,?_⟩
  intro d hd hd1 c A τ hρ hρε hsep j P v mk gap y y₁ y₂ G sG eG
  set θ := (Real.Angle.toReal (A.boundaryAngle j))
  set ρ := Real.sqrt τ
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  have crit : criticality c ≠ 0 := by
    rw [show criticality c = d from realizationCriticalParameter_criticality (by linarith)]
    exact hd.ne'
  have ny : ‖((0,y) : Plane)‖ = |y| := by simp [Prod.norm_def]
  have r₁ : ρ ≤ ε₁ := hρε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r₂ : ρ ≤ ε₂ := hρε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r₃ : ρ ≤ 1/16 := hρε.trans (min_le_right _ _)
  obtain ⟨w,w₁,w₂,_,w₄⟩ := mk (0,y) (by rw [ny]; exact y₂.le)
  rw [ny] at w₁
  obtain ⟨w0,hX,l,l0,D₁,g0,_,ev⟩ := curve d hd hd1 (A.boundaryAngle j) hρ r₁ y w y₂ w₁ w₂
  let γ : ℝ → Plane := fun s => nativeBoundaryHorizontal c θ (s,w.2)
  have w2 : w.2 ≠ 0 := by
    intro e
    have : w = 0 := Prod.ext w0 e
    rw [this] at w₂
    have z : nativeBoundaryHorizontal c θ 0 = 0 := by
      simp [nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
        articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc.1 hc.2]
    have := congrArg Prod.snd (z.symm.trans w₂)
    simp only [Prod.snd_zero] at this
    rw [← this,abs_zero] at y₁
    linarith
  have sep := edge_separated hc.1 hc.2 hsep hρ r₃ j w2 (by
    have := norm_snd_le w
    rw [Real.norm_eq_abs] at this
    linarith)
  -- the three factors along the curve
  let D := fun x : Plane => Real.sqrt (1+(fderiv ℝ P x (1,0))^2+(fderiv ℝ P x (0,1))^2)
  obtain ⟨sD,nD⟩ := density_neumann w₄ (by
    filter_upwards [(continuous_abs.continuousAt (x := y)).eventually_lt_const y₂] with z hz
    exact middle d hd hd1 _ hρ r₂ mk z hz)
  change ContDiffAt ℝ 2 D (0,y) at sD
  change fderiv ℝ D (0,y) (1,0) = 0 at nD
  have dD : HasDerivWithinAt (fun s => D (γ s)) 0 (Ici 0) 0 := by
    have h := (sD.differentiableAt (by simp)).hasFDerivAt
    rw [show ((0,y) : Plane) = γ 0 from g0.symm] at h
    have h' := (h.comp_hasDerivAt (0:ℝ) D₁).hasDerivWithinAt (s := Ici 0)
    refine h'.congr_deriv ?_
    rw [show γ 0 = (0,y) from g0,show ((l,0) : Plane) = l • (1,0) by ext <;> simp,map_smul,nD,smul_zero]
  have shift : HasDerivWithinAt (fun s : ℝ => Real.artanh c+s) 1 (Ici 0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add _).hasDerivWithinAt
  have maps : MapsTo (fun s : ℝ => Real.artanh c+s) (Ici 0) (Ici (Real.artanh c)) := fun s hs => by
    change Real.artanh c ≤ Real.artanh c+s
    exact le_add_of_nonneg_right hs
  let E := fun t : ℝ => sphereChartDenom (articleActualAnnulusChart c θ 0 t (θ+w.2))
  have dE : HasDerivWithinAt (fun s : ℝ => E (Real.artanh c+s)) (-c*E (Real.artanh c)) (Ici 0) 0 := by
    have h := (articleActualAnnulusChart_denom_boundary_time_derivative hc.1 hc.2 θ (θ+w.2) hX).hasDerivWithinAt
      (s := Ici (Real.artanh c))
    rw [show Real.artanh c = Real.artanh c+0 by rw [add_zero]] at h
    have := HasDerivWithinAt.scomp (0:ℝ) h shift (by simpa using maps)
    simpa [Function.comp_def,E,add_zero] using this
  let f := articleNativeFieldLift A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight (A.background/d)
  have dF : HasDerivWithinAt (fun s : ℝ => f (Real.artanh c+s,θ+w.2)) (c*f (Real.artanh c,θ+w.2)) (Ici 0) 0 := by
    have h0 : f (Real.artanh c,θ+w.2) = articleNativeFiniteField A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight
        (A.background/d) (boundaryCylinderPoint c ((θ+w.2 : ℝ) : AddCircle (2*Real.pi))) := by
      simp [f,articleNativeFieldLift,boundaryCylinderPoint]
    have h : HasDerivWithinAt (fun t => f (t,θ+w.2)) (c*f (Real.artanh c,θ+w.2)) (Ici (Real.artanh c)) (Real.artanh c) := by
      rw [h0]
      exact articleNativeFiniteField_robin hc2 hc.2 crit A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight
        (A.background/d) sep
    clear_value f
    rw [show Real.artanh c = Real.artanh c+0 by rw [add_zero]] at h
    have := HasDerivWithinAt.scomp (0:ℝ) h shift (by simpa using maps)
    simpa [Function.comp_def,add_zero] using this
  have prod : HasDerivWithinAt (fun s : ℝ => D (γ s)*(τ*(E (Real.artanh c+s)*f (Real.artanh c+s,θ+w.2)))) 0 (Ici 0) 0 := by
    refine (dD.mul ((dE.mul dF).const_mul τ)).congr_deriv ?_
    simp only [add_zero]
    ring
  -- the gap along the curve
  have val : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), G (γ s) = D (γ s)*(τ*(E (Real.artanh c+s)*f (Real.artanh c+s,θ+w.2))) := by
    have c₀ : ContinuousAt γ 0 := D₁.continuousAt
    have t₀ : Tendsto γ (𝓝[Ici 0] 0) (𝓝[halfPlane] (0,y)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by
        have := c₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
        rwa [show γ 0 = (0,y) from g0] at this,?_⟩
      filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
      exact h.2.1 hs
    have rad : ∀ᶠ x in 𝓝[halfPlane] ((0,y) : Plane), x ∈ halfCollar ρ := by
      have q : articlePregluingRadiusSq (0,y) = |y|^2 := by simp [articlePregluingRadiusSq]
      have cq : Continuous articlePregluingRadiusSq := by unfold articlePregluingRadiusSq; fun_prop
      have a₁ : ρ^2 < articlePregluingRadiusSq (0,y) := by rw [q]; exact pow_lt_pow_left₀ y₁ hρ.le two_ne_zero
      have a₂ : articlePregluingRadiusSq (0,y) < (4*ρ)^2 := by rw [q]; exact pow_lt_pow_left₀ y₂ (abs_nonneg _) two_ne_zero
      filter_upwards [self_mem_nhdsWithin,(cq.continuousAt.eventually_const_lt a₁).filter_mono nhdsWithin_le_nhds,
        (cq.continuousAt.eventually_lt_const a₂).filter_mono nhdsWithin_le_nhds] with x h h₁ h₂
      exact ⟨h,h₁.le,h₂.le⟩
    have sP : ∀ᶠ x in 𝓝[halfPlane] ((0,y) : Plane), DifferentiableAt ℝ P x := by
      have : ∀ᶠ x in 𝓝 ((0,y) : Plane), ‖x‖ < 4*ρ := continuous_norm.continuousAt.eventually_lt_const (by
        change ‖((0,y) : Plane)‖ < _; rw [ny]; exact y₂)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with x hx
      obtain ⟨_,_,_,_,h⟩ := mk x hx.le
      exact h.differentiableAt (by simp)
    filter_upwards [t₀.eventually eG,t₀.eventually rad,t₀.eventually sP,ev.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s h₁ h₂ h₃ h₄ hs
    obtain ⟨v',v₁,v₂,v₃,v₄⟩ := gap _ h₂
    have ev' : v' = (s,w.2) := h₄.2.2 v' v₂ v₃
    rw [← h₁,v₄,ev']
    congr 1
    · -- the density
      let x := γ s
      have h : HasFDerivAt (fun z : ℂ => P (z.re,z.im)) ((fderiv ℝ P x).comp
          (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane)) ⟨x.1,x.2⟩ := by
        have h' : HasFDerivAt P (fderiv ℝ P x) (Complex.equivRealProdCLM (⟨x.1,x.2⟩ : ℂ)) := h₃.hasFDerivAt
        exact h'.comp (⟨x.1,x.2⟩ : ℂ) Complex.equivRealProdCLM.hasFDerivAt
      change heightGraphAreaDensity (fun z : ℂ => P (z.re,z.im)) ⟨x.1,x.2⟩ = D x
      unfold heightGraphAreaDensity
      rw [h.fderiv]
      have o₁ : (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane) 1 = (1,0) := by
        change ((1:ℂ).re,(1:ℂ).im) = _; simp
      have o₂ : (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane) Complex.I = (0,1) := by
        change (Complex.I.re,Complex.I.im) = _; simp
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,o₁,o₂]
    · unfold finiteDoublingVerticalHalfGapPullback
      have h0 : Real.artanh c ≤ Real.artanh c+s := maps hs
      rw [dite_eq_left h0]
      unfold finiteDoublingBridgeUpperGraph finiteDoublingBridgeLowerGraph finiteDoublingField
      dsimp only
      rw [normalizedFiniteDoublingField_eq_nativeField]
      simp only [f,E,articleNativeFieldLift,dite_eq_left h0]
      ring
  have fin := neumann_of_curve (G := G) (γ := γ) l0 (by rw [show γ 0 = (0,y) from g0]; exact sG.differentiableAt (by simp))
    D₁.hasDerivWithinAt (prod.congr_of_eventuallyEq_of_mem val (self_mem_Ici))
  rwa [show γ 0 = (0,y) from g0] at fin

end SteklovLean.Realization.Finite.StackOuter
