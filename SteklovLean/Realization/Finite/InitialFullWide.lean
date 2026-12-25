module

public import SteklovLean.Realization.Finite.ArticleFullSheetRegular
public import SteklovLean.Realization.Finite.BridgeFullGapWideCenterCutoff
public import SteklovLean.Realization.Finite.BridgeFullLinearVertical
public import SteklovLean.Realization.Finite.BridgeFullWindowBound
public import SteklovLean.Realization.Finite.GapOnRing
public import SteklovLean.Realization.Finite.InitialHalfWide

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The full gap of the doubling on the wide annulus

The vertical gap at the full centres is defined on the annulus `ρ/8 ≤ |x| ≤ 16ρ`, `ρ = √τ`, and has
size `O(τ |log τ|)` in the scaled `C^{4,α}` norm there, uniformly on the force ball.
-/

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- The principal part of the full gap on one dyadic ring. -/
theorem full_principal_ring {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a u v r X : ℝ), 0 < a → |u| ≤ a → |v| ≤ a →
      0 < r → r ≤ 1/8 → 1+|Real.log r| ≤ X → |Real.log (2/a)| ≤ X →
      MemScaledHolder (tangentRing r) 4 α r (fullGapPrincipal a u v) ∧
      scaledHolderNorm (tangentRing r) 4 α r (fullGapPrincipal a u v) ≤ C*a*X := by
  obtain ⟨C,hC,H⟩ := fullGapPrincipal_patch ha ha1
  refine ⟨2^5*13*C,by positivity,fun a u v r X h₀ hu hv hr hr1 hX hX' => ?_⟩
  have hX0 : 0 ≤ X := (abs_nonneg _).trans hX'
  obtain ⟨hm,hn⟩ := scaledHolder_local_to_global (r := r/2) (u := fullGapPrincipal a u v) (k := 4)
    (tangentRing_uniqueDiffOn hr) ha ha1
    (by positivity : 0 < r/2) (by positivity : 0 ≤ C*a*X) fun x hx => by
      obtain ⟨m,n⟩ := H a u v r X h₀ hu hv hr hr1 hX hX' x hx
      rw [show r/2/4 = r/8 by ring]
      have hh := scaledHolderNorm_radius_le m (by positivity : 0 < r/2)
        (Λ := 1) le_rfl (by linarith only [hr] : r/2 ≤ 1*r)
      simp only [one_pow,one_mul] at hh
      exact ⟨m.change_radius (by positivity),hh.trans n⟩
  have hh := scaledHolderNorm_radius_le hm hr (Λ := 2) (by norm_num) (by linarith only : r ≤ 2*(r/2))
  refine ⟨hm.change_radius hr,(hh.trans (mul_le_mul_of_nonneg_left hn (by positivity))).trans_eq ?_⟩
  push_cast
  ring

theorem flat_norm (z : ℂ) : physicalRadiusFlatDisplacement (z.re,z.im) = ‖z‖ := by
  rw [Complex.norm_def,Complex.normSq_apply]
  simp [physicalRadiusFlatDisplacement,sq]

/-- **The full gap of the doubling on the wide annulus.** For the preimage `q x` of the point `x` of
the tangent plane at a full centre and every middle graph `B` of the critical annulus over this
plane, the vertical scalar `√(1+|∇B|²) f(q)` has size `C τ |log τ|` in `C^{4,α}` on
`ρ/8 < |x| < 16ρ`. -/
theorem wide_full_gap (γ b : ℕ) [NeZero γ] [NeZero b] {α ε₀ r₀ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hε₀ : 0 < ε₀) (hr₀ : 0 < r₀) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let ρ := Real.sqrt τ
      ∀ i : ZMod γ, let p := (A.fullPole i).val
      ∀ q : ℂ → HalfCylinder (Real.artanh c),
        (∀ x : ℂ, ‖x‖ < 32*ρ → physicalProjectedCoordinates p (q x) = (x.re,x.im) ∧
          ‖cylinderPoleCoordinates p (q x)‖ ≤ δ) →
        ∀ B : Plane → ℝ, (∀ w ∈ ball (0 : Plane) ε₀,
            tangentProjection c p (extChartAt (𝓡∂ 2) p p + increment w) ∈ ball (0 : Plane) r₀ →
            B (tangentProjection c p (extChartAt (𝓡∂ 2) p p + increment w)) =
              height c p (extChartAt (𝓡∂ 2) p p + increment w)) →
          let u := fun x : ℂ => fullBaseDensity B (x.re,x.im)*finiteDoublingField τ d A (q x)
          let v := fun x : EuclideanSpace ℝ (Fin 2) => u (complexPlaneIsometry.symm x)
          MemScaledHolder (AuxGraph.domain false ρ) 4 α ρ v ∧
          scaledHolderNorm (AuxGraph.domain false ρ) 4 α ρ v ≤ C*(τ*|Real.log τ|) := by
  obtain ⟨_,D,K₀,_,rfl,hD,hK₀,_,hfull⟩ :=
    forceBall_full_gap_wide_center_source_cutoff γ b 4 1 le_rfl hα hα1 (by norm_num)
  obtain ⟨η,J,hη,hJ,harea⟩ := fullBaseDensity_moving hα hα1
  obtain ⟨E,hE,hbound⟩ := fullGap_window_bound (H := 2) hα hα1 hJ hD
  obtain ⟨P₀,hP₀,princ⟩ := full_principal_ring hα hα1
  obtain ⟨δ₁,h₁,near⟩ := normalizedCoordinates_near
  obtain ⟨δ₂,h₂,chart⟩ := cylinder_tangent_chart_unique
  let K := 2*K₀
  have hK : 0 < K := by unfold K; positivity
  have l20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  let E' := E*(4+2*Real.log 20)
  have hE' : 0 < E' := by unfold E'; positivity
  let C' := 26*P₀+128*E'
  have hC' : 0 < C' := by unfold C'; positivity
  refine ⟨8^5*(7*(7*C')),δ₁,by positivity,h₁,?_⟩
  let m₀ := min (min η (1/8)) (min (min (δ₁/32) (δ₂/32)) (min (r₀/4) (min (ε₀/32) (1/32))))
  have hm₀ : 0 < m₀ := by unfold m₀; positivity
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, |Real.log t| *t ≤ 1 := by
    have : Tendsto (fun t => Real.log t*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
    filter_upwards [this.abs.eventually_lt_const (show |(0:ℝ)| < 1 by simp),self_mem_nhdsWithin]
      with t h h0
    rw [abs_mul,abs_of_pos (show 0 < t from h0)] at h
    exact h.le
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨_,_,window⟩ := referenceData_window γ b
  filter_upwards [high_centres hη,hfull,reference_weights γ b,reference_log γ b,harea,window,
    waist_eventually gp (articleMatchingRadius_window 1 one_pos (show (1:ℝ) ≤ 20 by norm_num) hK hm₀),
    waist_eventually gp hlt,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d high hf hW hlogs hbase win hwindow hlt hd hd1 F hF z hz
  change 0 < d at hd
  obtain ⟨z',hz',hres,_,hℓ,_,hpos,hinterior⟩ := hf F hF
  have ez : z' = z := Subtype.ext (hz'.trans hz.symm)
  subst z'
  intro c A τ ρ i p q hq B hB u v
  have hτ : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hτ
  have ρ2 : ρ^2 = τ := Real.sq_sqrt hτ.le
  obtain ⟨_,_,hs,_,hloR,hsmall⟩ := hwindow _ win.1
  have hlτ : |Real.log τ| *τ ≤ 1 := hlt _ win.1
  let R := articleInitialErrorMatchingRadius τ
  have hR : R = 5/2*ρ := rfl
  change 1 ≤ |Real.log τ| at hs
  change 20*R ≤ (|Real.log τ|^1)⁻¹/K at hloR
  have hm : 50*ρ < m₀ := by
    have := hloR.trans_lt (hsmall.trans_le (min_le_left _ _))
    rw [hR] at this; linarith only [this]
  obtain ⟨⟨s₁,s₂⟩,⟨s₃,s₄⟩,s₅,s₆,s₇⟩ :
      (50*ρ < η ∧ 50*ρ < 1/8) ∧ (50*ρ < δ₁/32 ∧ 50*ρ < δ₂/32) ∧ 50*ρ < r₀/4 ∧ 50*ρ < ε₀/32 ∧
        50*ρ < 1/32 := by simpa only [m₀,lt_min_iff] using hm
  unfold waist scale at hinterior
  rw [← hz] at hinterior
  simp only [reference_fullWaist,reference_chartLift,reference_radialForce,
    reference_angularForce,reference_fullPole,← referenceData_field] at hinterior
  have hw := (hW F hF z hz).1 i
  have hlogF := hlogs F hF
  unfold waist at hlogF
  rw [← hz] at hlogF
  have href := criticalFiniteDoublingData_reflected d z.1 z.2.2.2 z.2.2.1.2.2.1
  have he : independentFiniteDoublingForces d
      (criticalFiniteDoublingData d z.val z.property.2.2) = F := congrArg (fun v => v.2.2) hres
  have hforces := reflected_full_forces_le_independent_norm _ href F he (d^2) hF
  simp only [reference_radialForce,reference_angularForce] at hforces
  have hd2 : d^2 ≤ 1 := pow_le_one₀ hd.le (by linarith only [hd1])
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith only [hd1]⟩
  obtain ⟨hu,_,_⟩ := high p.1 (hpos i)
  let a := τ*A.fullWeight i
  let bs := annulusRadius c p.1
  let fr := finiteDoublingFullRadialForce d A i
  let fa := finiteDoublingFullAngularForce d A i
  let P := fullGapPrincipal a (a/bs*fr) (a/bs*fa)
  obtain ⟨hbs,Q,_,_,_,hgraph⟩ := hbase p (hpos i)
  let Y := fun x => extChartAt (𝓡∂ 2) p p + increment (Q x)
  let B₁ := fun x => height c p (Y x)
  let θ := Real.Angle.toReal p.2
  let G := physicalForceGradient c p.1 θ a fr fa
  have ha : 0 < a := mul_pos hτ (by linarith only [hw.1])
  have ha2 : a ≤ 2*τ := by
    have := mul_le_mul_of_nonneg_left hw.2 hτ.le
    change τ*A.fullWeight i ≤ _; linarith only [this]
  have hbs0 : 0 < bs := zero_lt_one.trans_le hbs
  have hlin (y : ℝ) (hy : |y| ≤ d^2) : |a/bs*y| ≤ a := by
    rw [abs_mul,abs_of_pos (div_pos ha hbs0)]
    exact (mul_le_of_le_one_right (by positivity) (hy.trans hd2)).trans (div_le_self ha.le hbs)
  refine BridgeTail.wide_domain false (k := 4) (A := 7*C'*(τ*|Real.log τ|)) hα hα1 hρ
    (by positivity) (fun r hr => ?_) |>.imp id fun n => n.trans (le_of_eq (by push_cast; ring))
  have hr0 : 0 < r := (by positivity : 0 < ρ/8).trans_le hr.1
  have hr8 : r ≤ 1/8 := by linarith only [hr.2,s₂,hρ]
  have hrR : r ≤ 20*R := by rw [hR]; linarith only [hr.2,hρ]
  have hcut' : r ≤ (|Real.log (finiteDoublingWaistScale (doublingVarsigma z.val) d)|⁻¹)^1/K₀ := by
    have hp : 0 < |Real.log (finiteDoublingWaistScale (doublingVarsigma z.val) d)| := by
      have h := hℓ
      unfold scale at h
      rw [← hz] at h
      linarith only [h]
    have hq : 0 < |Real.log τ| := by linarith only [hs]
    refine (hrR.trans hloR).trans ?_
    rw [pow_one,pow_one,div_le_div_iff₀ hK hK₀,inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ hq hp]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hlogF hK₀.le]
  have hlo : R/20 ≤ r := by rw [hR]; linarith only [hr.1,hρ]
  obtain ⟨hg,hmem,hn,_⟩ := hgraph r hr0 (by linarith only [hr.2,s₁,hρ])
  let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(r/bs)))
  let cp := (((p.1 : ℝ)-realizationCriticalHeight d),doublingAngle z.1 i)
  let f := fun y : ℝ × ℝ => τ*finiteDoublingFullRegularPartChartLift d A i y
  let w := fun x : EuclideanSpace ℝ (Fin 2) =>
    let h := polePlaneCoordinates x
    let Z := annulusPosition c (p.1+h.1) (θ+h.2)-annulusPosition c p.1 θ
    f (cp+h)-f cp-inner ℝ G (physicalRadiusProjection c p.1 θ Z)-
      a*(Real.log (1+physicalRadiusLogIncrement p.1 h)/2)
  let V := fun x : ℝ × ℝ => (w ∘ inversePoleCoordinatesCLM ∘ g) (bs⁻¹ • x)
  have hpatch (x) (hx : x ∈ tangentRing r) :=
    hinterior i r hr0 hcut' x
      (by linarith only [hx.1,(physicalRadiusFlatDisplacement_norm_bounds x).2])
      ((physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx.2)
  have hloc (x) (hx : x ∈ tangentRing r) :
      MemScaledHolder (ball x (r/8)) 4 α r V ∧
      scaledHolderNorm (ball x (r/8)) 4 α r V ≤ D*a*(1+|Real.log r|)*r^2 := by
    obtain ⟨hp,_,hV,hVn,_⟩ := hpatch x hx
    rw [hp] at hV hVn
    exact ⟨hV,hVn⟩
  obtain ⟨mQ,nQ⟩ := hbound τ τ (A.fullWeight i) fr fa bs 20 r B₁ V hτ hs hτ
    (by linarith only [abs_nonneg (Real.log τ)]) hw.1 hw.2
    ((hforces.1 i).trans hd2) ((hforces.2.1 i).trans hd2) hbs (by norm_num) hlo hr0 hr8 hmem hn hloc
  have log4 : |Real.log 4| ≤ 3/2 := by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num)),show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith only [this]
  have hr3 : |Real.log r| ≤ |Real.log τ|/2+9/4 := by
    have h8 : Real.log 8 ≤ 9/4 := by
      rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith only [this]
    rw [abs_of_nonpos (Real.log_nonpos hr0.le (by linarith only [hr8]))]
    have := Real.log_le_log (by positivity) hr.1
    rw [Real.log_div hρ.ne' (by norm_num),Real.log_sqrt hτ.le] at this
    linarith only [this,neg_abs_le (Real.log τ),h8]
  obtain ⟨mP,nP⟩ := princ a (a/bs*fr) (a/bs*fa) r (1+(6*|Real.log τ|-1)) ha (hlin fr (hforces.1 i))
    (hlin fa (hforces.2.1 i)) hr0 hr8 (by linarith only [hr3,hs]) (by
      have h := fullWaist_log_bound (H := 2) hτ hw.1 hw.2 hs (by linarith only [abs_nonneg (Real.log τ)])
      rw [div_self (two_ne_zero),Real.log_one,abs_zero,add_zero] at h
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_right log4 (abs_nonneg (Real.log τ))
      linarith only [this,abs_nonneg (Real.log τ)])
  have hS := tangentRing_uniqueDiffOn hr0
  have ms := mQ.add mP hS
  have ns := (scaledHolderNorm_add_le hS mQ mP).trans (add_le_add nQ nP)
  have hr2 : r^2 ≤ 64*τ := by
    have := pow_le_pow_left₀ hr0.le hr.2 2
    rwa [mul_pow,ρ2,show (8:ℝ)^2 = 64 by norm_num] at this
  have size := wide_size (E := E') (β := 0) hτ hP₀.le hE'.le hs hlτ ha ha2 (by simp [ha.le]) hr0
    (by linarith only [hr8]) hr2 (show 6*|Real.log τ|-1 ≤ 10*|Real.log τ| by linarith only [hs])
  have nt := ns.trans (show _ ≤ C'*(τ*|Real.log τ|) from le_trans (le_of_eq (by
    simp only [E',a,abs_zero]; ring)) size)
  -- the smallness of the parameter
  have small (x : Plane) (hx : ‖x‖ < 4*r) : ‖g (bs⁻¹ • x)‖ < 16*(r/bs) := by
    have hm : bs⁻¹ • x ∈ ball (0:Plane) (16*(r/bs)/4) := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hbs0),
        inv_mul_lt_iff₀ hbs0]
      have : bs*(16*(r/bs)/4) = 4*r := by field_simp; ring
      rw [this]; exact hx
    have hrb : r/bs ≤ r := div_le_self hr0.le hbs
    obtain ⟨q,⟨h1,h2,_,_⟩,_⟩ := chart c hc.1 hc.2 p (16*(r/bs))
      (mul_pos (by norm_num) (div_pos hr0 hbs0)) (by linarith only [hrb,hr.2,s₄,hρ]) (by
        have h5 : Real.artanh c + 1 < (p.1 : ℝ) := hu
        linarith only [h5,hrb,hr.2,s₇,hρ]) _ hm
    rw [h2] at h1
    exact h1
  have hrb : r/bs ≤ r := div_le_self hr0.le hbs
  have eB (x : Plane) (hx : x ∈ ball (0:Plane) (3*r)) : B x = B₁ x := by
    obtain ⟨e₁,e₂,_⟩ := hg x hx
    rw [mem_ball_zero_iff] at hx
    have h := hB (Q x) (by
      rw [mem_ball_zero_iff,e₂]
      linarith only [small x (by linarith only [hx,hr0]),hrb,hr.2,s₆,hρ]) (by
        change tangentProjection c p (Y x) ∈ _
        rw [e₁,mem_ball_zero_iff]; linarith only [hx,hr.2,s₅,hρ])
    change B (tangentProjection c p (Y x)) = _ at h
    rw [e₁] at h
    exact h
  have key : EqOn (fun x : Plane => fullBaseDensity B x*finiteDoublingField τ d A (q ⟨x.1,x.2⟩))
      (fun x => (fullBaseDensity B₁ x*(P x+V x)-P x)+P x) (tangentRing r) := by
    intro x hx
    have nx := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx.2
    have hx' : x ∈ ball (0:Plane) (3*r) := by
      rw [mem_ball_zero_iff]; linarith only [nx,hr0]
    have ed : fullBaseDensity B x = fullBaseDensity B₁ x := by
      have e : fderiv ℝ B x = fderiv ℝ B₁ x := by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [isOpen_ball.mem_nhds hx'] with y hy using eB y hy
      unfold fullBaseDensity; rw [e]
    obtain ⟨hp,_,_,_,hpt⟩ := hpatch x hx
    rw [hp] at hpt
    obtain ⟨q₁,⟨hne,hcoord,hproj,hrad,hv⟩,_⟩ := hpt x (mem_ball_self (by positivity))
    have nz : ‖(⟨x.1,x.2⟩ : ℂ)‖ < 32*ρ := by
      rw [← flat_norm]; exact hx.2.trans_lt (by linarith only [hr.2,hρ])
    obtain ⟨j₁,j₂⟩ := hq ⟨x.1,x.2⟩ nz
    have eq : q ⟨x.1,x.2⟩ = q₁ := by
      apply cylinderPoleCoordinates_injective p
      have b₁ : ‖cylinderPoleCoordinates p q₁‖ ≤ δ₁ := by
        rw [hcoord]
        have := small x (by linarith only [nx,hr0])
        change ‖g (bs⁻¹ • x)‖ ≤ _
        linarith only [this,hrb,hr.2,s₃,hρ]
      have e : physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p (q ⟨x.1,x.2⟩)) =
          physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q₁) :=
        smul_right_injective _ hbs0.ne' (j₁.trans hproj.symm)
      have h := near p.1 _ _ j₂ b₁
      rw [e,sub_self,zero_sub,norm_neg] at h
      have h' := norm_nonneg
        (cylinderPoleCoordinates p (q ⟨x.1,x.2⟩)-cylinderPoleCoordinates p q₁)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [h,h']))
    let h := cylinderPoleCoordinates p q₁
    let Z := annulusPosition c (p.1+h.1) (θ+h.2)-annulusPosition c p.1 θ
    have hpair : inner ℝ G (physicalRadiusProjection c p.1 θ Z) = (a/bs*fr)*x.1+(a/bs*fa)*x.2 := by
      have hpair := physical_force_gradient_pairing hc.1 hc.2 p q₁ a fr fa
      dsimp only at hpair
      rw [hproj] at hpair
      exact hpair
    change V x = finiteDoublingField τ d A q₁-articleCatenoidLogTail a (projectedRadius p q₁)-
      inner ℝ G (physicalRadiusProjection c p.1 θ Z) at hv
    change fullBaseDensity B x*finiteDoublingField τ d A (q ⟨x.1,x.2⟩) = _
    rw [ed,eq]
    simp only [P,fullGapPrincipal]
    rw [hv,hpair,hrad]
    ring
  have mt := ms.congr key.symm
  have nt' : scaledHolderNorm (tangentRing r) 4 α r
      (fun x : Plane => fullBaseDensity B x*finiteDoublingField τ d A (q ⟨x.1,x.2⟩)) ≤
        C'*(τ*|Real.log τ|) := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr _ _ _ _ key]
    exact nt
  have eS : {z : ℂ | (z.re,z.im) ∈ tangentRing r} = BridgeTail.dyadicRing false r := by
    ext z
    change r ≤ physicalRadiusFlatDisplacement _ ∧ physicalRadiusFlatDisplacement _ ≤ 2*r ↔ _
    rw [flat_norm,BridgeTail.mem_dyadicRing]
    simp
  have fin := BridgeTail.pull_norm hS mt nt'
  rw [eS] at fin
  exact ⟨fin.1,fin.2.trans (le_of_eq (by push_cast; ring))⟩

end SteklovLean.Realization.Finite.InitialError
