module

public import SteklovLean.Realization.Analytic.ArticleSphereGraphHalfDiskFlux
public import SteklovLean.Realization.Flux.HalfPair

@[expose] public section

/-!
# The flux of the middle graph at a half centre

`halfDensity_current`: the exact flux density is the radial component of the conformal graph current.
`trace_factor`: the curvature `graphCurv true` is `d` times the conformal mean curvature factor of that current.
`middle_flux`: the flux of a rotation field through the cut of a middle graph with curvature defect `η` is at most `C η R²`.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-- The pulled back rotation field `X ↦ a × X`, as a vector. -/
def pulled (ax : E3) (x y z : ℝ) : E3 :=
  let V := articleSphereAxisRotationPullbackCoord (ax.ofLp 0) (ax.ofLp 1) (ax.ofLp 2) x y z
  vec3 V.1 V.2.1 V.2.2

theorem denom_vec (x y z : ℝ) : sphereChartDenom (vec3 x y z) = articleSphereDenominatorCoord x y z := by
  unfold sphereChartDenom articleSphereDenominatorCoord
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem dXi_pulled (ax : E3) {x y z : ℝ} (h : articleSphereDenominatorCoord x y z ≠ 0) :
    dXi (vec3 x y z) (pulled ax x y z) = cross ax (sphereChart (vec3 x y z)) := by
  have n : ‖vec3 x y z‖^2 = x^2+y^2+z^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  unfold dXi
  rw [sphereChartDerivative_apply,cross_eq]
  unfold sphereChart sphereChartNumerator
  rw [denom_vec,n,inner_eq]
  ext i
  fin_cases i <;>
    simp [pulled,articleSphereAxisRotationPullbackCoord,sphereChartXAxis,PiLp.single_apply] <;> field_simp <;>
    unfold articleSphereDenominatorCoord <;> ring

theorem cross_triple (A B C D : E3) : ⟪A,cross B (cross C D)⟫ = ⟪A,C⟫*⟪B,D⟫-⟪A,D⟫*⟪B,C⟫ := by
  simp only [cross_eq,inner_eq,vec3_0,vec3_1,vec3_2]
  ring

/-- **The flux density is the radial component of the conformal graph current.** -/
theorem halfDensity_current (n p : Plane) (ax : E3) {x y z : ℝ} (h : articleSphereDenominatorCoord x y z ≠ 0) :
    let V := articleSphereAxisRotationPullbackCoord (ax.ofLp 0) (ax.ofLp 1) (ax.ofLp 2) x y z
    let w := flatGraphW p
    let q := flatGraphKillingQ p.1 p.2 V.1 V.2.1 V.2.2
    halfDensity (n,ax,(x,y),z,p) = n.1*(articleSphereConformalDensityCoord x y z*(w*V.1-p.1*q/w))+
      n.2*(articleSphereConformalDensityCoord x y z*(w*V.2.1-p.2*q/w)) := by
  intro V w q
  have hd : sphereChartDenom (vec3 x y z) ≠ 0 := by rwa [denom_vec]
  set d := articleSphereDenominatorCoord x y z with hdd
  have w0 : 0 < w := flatGraphW_pos p
  have w2 : w^2 = 1+p.1^2+p.2^2 := flatGraphW_sq p
  have cf (u v : E3) : ⟪dXi (vec3 x y z) u,dXi (vec3 x y z) v⟫ = ⟪u,v⟫/d^2 := by
    have := sphereChartDerivative_inner (vec3 x y z) u v hd
    rw [denom_vec] at this
    exact this
  let t₁ := vec3 1 0 p.1
  let t₂ := vec3 0 1 p.2
  have nn : ‖cross (dXi (vec3 x y z) t₁) (dXi (vec3 x y z) t₂)‖ = w/d^2 := by
    have : ‖cross (dXi (vec3 x y z) t₁) (dXi (vec3 x y z) t₂)‖^2 = (w/d^2)^2 := by
      rw [cross_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,cf,cf,cf]
      simp only [t₁,t₂,inner_eq,vec3_0,vec3_1,vec3_2]
      field_simp
      rw [w2]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
  change ⟪cross ax (sphereChart (vec3 x y z)),cross ((-n.2) • dXi (vec3 x y z) t₁+n.1 • dXi (vec3 x y z) t₂)
    (‖cross (dXi (vec3 x y z) t₁) (dXi (vec3 x y z) t₂)‖⁻¹ • cross (dXi (vec3 x y z) t₁) (dXi (vec3 x y z) t₂))⟫ = _
  rw [← dXi_pulled ax h,cross_smul_right,inner_smul_right,cross_triple,nn,dXi_linear,cf,cf,cf,cf]
  unfold articleSphereConformalDensityCoord
  rw [← hdd]
  have e : pulled ax x y z = vec3 V.1 V.2.1 V.2.2 := rfl
  rw [e]
  simp only [t₁,t₂,q,flatGraphKillingQ,inner_eq,vec3_0,vec3_1,vec3_2,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  rw [w2]
  ring

/-! ### The curvature -/

theorem pull_jet {f : Plane → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f (z.re,z.im)) :
    fderiv ℝ (pull f) z 1 = flatGraphHeightPx f (z.re,z.im) ∧
      fderiv ℝ (pull f) z Complex.I = flatGraphHeightPy f (z.re,z.im) ∧
      fderiv ℝ (fderiv ℝ (pull f)) z 1 1 = flatGraphHeightFxx f (z.re,z.im) ∧
      fderiv ℝ (fderiv ℝ (pull f)) z 1 Complex.I = flatGraphHeightFxy f (z.re,z.im) ∧
      fderiv ℝ (fderiv ℝ (pull f)) z Complex.I Complex.I = flatGraphHeightFyy f (z.re,z.im) := by
  let L : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  have L1 : L 1 = (1,0) := by simp [L]
  have LI : L Complex.I = (0,1) := by simp [L]
  have near : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (L w) := by
    have : ∀ᶠ y in 𝓝 (L z), DifferentiableAt ℝ f y :=
      (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
    exact L.continuous.continuousAt.eventually this
  have d₁ (w : ℂ) (hw : DifferentiableAt ℝ f (L w)) : fderiv ℝ (pull f) w = (fderiv ℝ f (L w)).comp L :=
    (hw.hasFDerivAt.comp w L.hasFDerivAt).fderiv
  have dd : DifferentiableAt ℝ (fderiv ℝ f) (L z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e : fderiv ℝ (pull f) =ᶠ[𝓝 z] fun w => (fderiv ℝ f (L w)).comp L := near.mono d₁
  have d₂ (u v : ℂ) : fderiv ℝ (fderiv ℝ (pull f)) z u v = fderiv ℝ (fderiv ℝ f) (L z) (L u) (L v) := by
    rw [e.fderiv_eq]
    have h := (((ContinuousLinearMap.compL ℝ ℂ Plane ℝ).flip L).hasFDerivAt (x := fderiv ℝ f (L z))).comp z
      (dd.hasFDerivAt.comp z L.hasFDerivAt)
    have := h.fderiv
    change fderiv ℝ (fun w => (fderiv ℝ f (L w)).comp L) z = _ at this
    rw [this]
    rfl
  have s (u v : Plane) : fderiv ℝ (fun y => fderiv ℝ f y v) (L z) u = fderiv ℝ (fderiv ℝ f) (L z) u v := by
    have := (dd.hasFDerivAt.clm_apply (hasFDerivAt_const v (L z))).fderiv
    rw [this]
    simp
  have sy := (hf.isSymmSndFDerivAt (by simp)).eq
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [d₁ z near.self_of_nhds]; change fderiv ℝ f (L z) (L 1) = _; rw [L1]; rfl
  · rw [d₁ z near.self_of_nhds]; change fderiv ℝ f (L z) (L Complex.I) = _; rw [LI]; rfl
  · rw [d₂,L1]; exact (s _ _).symm
  · rw [d₂,L1,LI]; exact (sy _ _).trans (s _ _).symm
  · rw [d₂,LI]; exact (s _ _).symm

/-- **The curvature of the image of a graph under the sphere chart** in terms of the conformal factor. -/
theorem trace_factor {f : Plane → ℝ} {r : ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 r)) {z : ℂ}
    (hz : (z.re,z.im) ∈ ball (0:Plane) r) (hY : ‖horizontalEndGraphPoint (pull f) z‖ < 1/4) :
    BridgeTail.graphCurv true (pull f) z = articleSphereDenominatorCoord z.re z.im (f (z.re,z.im))*
      articleSphereGraphChartConformalMeanCurvatureFactor f z.re z.im := by
  let L : ℂ →L[ℝ] Plane := Complex.reCLM.prod Complex.imCLM
  have op : IsOpen (L ⁻¹' ball 0 r) := isOpen_ball.preimage L.continuous
  have sm : ContDiffOn ℝ (⊤ : ℕ∞) (pull f) (L ⁻¹' ball 0 r) := hf.comp L.contDiff.contDiffOn fun _ h => h
  have at' : ContDiffAt ℝ 2 f (z.re,z.im) := (hf.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
  obtain ⟨j₁,j₂,j₃,j₄,j₅⟩ := pull_jet at'
  have hd : sphereChartDenom (horizontalEndGraphPoint (pull f) z) =
      articleSphereDenominatorCoord z.re z.im (f (z.re,z.im)) := by
    rw [← denom_vec]
    congr 1
  have d0 : articleSphereDenominatorCoord z.re z.im (f (z.re,z.im)) ≠ 0 := by
    rw [← hd]
    exact (sphereChartDenom_pos_of_norm_lt_one _ (by linarith)).ne'
  set p := flatGraphHeightPx f (z.re,z.im)
  set q := flatGraphHeightPy f (z.re,z.im)
  have w0 := flatGraphW_pos (p,q)
  have w2 : flatGraphW (p,q)^2 = 1+p^2+q^2 := flatGraphW_sq (p,q)
  have hW : ‖heightGraphNormal (fderiv ℝ (pull f) z)‖ = flatGraphW (p,q) := by
    refine (pow_left_inj₀ (norm_nonneg _) w0.le two_ne_zero).mp ?_
    rw [w2,heightGraphNormal_norm_sq,j₁,j₂]
  change articleSphereChartGraphEuclideanTrace (pull f) z = _
  rw [articleSphereChartGraphEuclideanTrace_eq op sm hz hY,heightGraphMeanCurvatureTrace_formula op sm hz,hW,hd]
  unfold heightGraphMinimalNumerator articleBridgeHalfChartPotential articleBridgeHalfChartNumerator
    articleSphereGraphChartConformalMeanCurvatureFactor flatGraphMeanCurvatureTrace articleSphereGraphChartAreaWeight
    flatGraphKillingHeightW flatGraphUnitNormalWithWeight articleSphereConformalPotentialGradientCoord
  rw [j₁,j₂,j₃,j₄,j₅]
  have dd : articleBridgeHalfChartDenominator z.re z.im (pull f z) =
    articleSphereDenominatorCoord z.re z.im (f (z.re,z.im)) := rfl
  rw [dd]
  have pf : pull f z = f (z.re,z.im) := rfl
  rw [pf]
  simp only [SteklovLean.CatenoidHarmonicEndData.dot3]
  set w := flatGraphW (p,q)
  set d := articleSphereDenominatorCoord z.re z.im (f (z.re,z.im))
  set A := flatGraphHeightFxx f (z.re,z.im)
  set B := flatGraphHeightFxy f (z.re,z.im)
  set C := flatGraphHeightFyy f (z.re,z.im)
  have key : ((1+q^2)*A-2*p*q*B+(1+p^2)*C)/w^3 = A/w+C/w-(p^2*A+2*p*q*B+q^2*C)/w^3 := by
    field_simp
    linear_combination (-(A+C))*w2
  rw [key]
  change _ = d*(A/w+C/w-(p^2*A+2*p*q*B+q^2*C)/w^3-
    2*(-p/w*((1-z.re/2)/d)+-q/w*(-(z.im/2)/d)+1/w*(-(f (z.re,z.im)/2)/d)))
  generalize A/w+C/w-(p^2*A+2*p*q*B+q^2*C)/w^3 = H
  field_simp
  ring

/-! ### The flux -/

/-- A cutoff that is one on the ball of radius `2R` and vanishes outside the ball of radius `3R`. -/
def cut (R : ℝ) (y : Plane) : ℝ := Real.smoothTransition (2-articlePregluingRadiusSq y/(4*R^2))

theorem cut_smooth (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cut R) := by
  unfold cut articlePregluingRadiusSq
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem factor_germ {f g : Plane → ℝ} {p : Plane} (h : f =ᶠ[𝓝 p] g) :
    articleSphereGraphChartConformalMeanCurvatureFactor f p.1 p.2 =
      articleSphereGraphChartConformalMeanCurvatureFactor g p.1 p.2 := by
  have hx : flatGraphHeightPx f =ᶠ[𝓝 p] flatGraphHeightPx g :=
    h.fderiv.mono fun y e => by unfold flatGraphHeightPx; rw [e]
  have hy : flatGraphHeightPy f =ᶠ[𝓝 p] flatGraphHeightPy g :=
    h.fderiv.mono fun y e => by unfold flatGraphHeightPy; rw [e]
  unfold articleSphereGraphChartConformalMeanCurvatureFactor articleSphereGraphChartAreaWeight flatGraphKillingHeightW
    flatGraphHeightFxx flatGraphHeightFxy flatGraphHeightFyy
  rw [Prod.mk.eta,hx.fderiv_eq,hy.fderiv_eq,hx.self_of_nhds,hy.self_of_nhds,h.self_of_nhds]

theorem polar_eq (s θ : ℝ) : realPolarPoint s θ = s • cutNormal θ := by simp [realPolarPoint,cutNormal]

/-- **The flux through the cut of a graph over the half plane** with small curvature and Neumann condition on the edge. -/
theorem graph_flux {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 < C ∧ ∀ {f : Plane → ℝ} {r R η : ℝ} {ax : E3}, 0 < R → R ≤ 1/2 → 4*R ≤ r →
    ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 r) → 0 ≤ η → ‖ax‖ ≤ 8 →
    (∀ y ∈ ball (0:Plane) r, |f y| ≤ M ∧ ‖fderiv ℝ f y‖ ≤ M) →
    (∀ t : ℝ, |t| < r → fderiv ℝ f (0,t) (1,0) = 0) →
    (∀ y ∈ halfPlane, ‖y‖ ≤ R → |articleSphereGraphChartConformalMeanCurvatureFactor f y.1 y.2| ≤ η) →
    |R*∫ θ in -(Real.pi/2)..(Real.pi/2), halfDensity (cutJet R ax (heightJet f halfPlane (R • cutNormal θ)) θ)| ≤ C*η*R^2 := by
  obtain ⟨CV,hCV⟩ : ∃ CV, CV = 8*M+8+(8*(1+(2+M^2)/4)+8*M+8*M)+(8+8*(1+(2+M^2)/4)+8*M) := ⟨_,rfl⟩
  have CV0 : 0 < CV := by rw [hCV]; positivity
  refine ⟨4*Real.sqrt (1+(2*M)^2)*CV*Real.pi,by positivity,?_⟩
  intro f r R η ax R0 R1 hr sf hη hax bd neu cur
  have r0 : 0 < r := by linarith
  let g : Plane → ℝ := fun y => cut R y*f y
  have radii (y : Plane) (hy : r ≤ ‖y‖) : 16*R^2 ≤ articlePregluingRadiusSq y := by
    have h : ‖y‖^2 ≤ articlePregluingRadiusSq y := by
      change (max |y.1| |y.2|)^2 ≤ y.1^2+y.2^2
      rcases max_choice |y.1| |y.2| with e | e <;> rw [e,sq_abs] <;> nlinarith [sq_nonneg y.1,sq_nonneg y.2]
    have : (4*R)^2 ≤ ‖y‖^2 := pow_le_pow_left₀ (by positivity) (hr.trans hy) 2
    linarith
  have rc : Continuous articlePregluingRadiusSq := by unfold articlePregluingRadiusSq; fun_prop
  have near (y : Plane) (hy : articlePregluingRadiusSq y ≤ R^2) : g =ᶠ[𝓝 y] f := by
    filter_upwards [rc.continuousAt.eventually_lt_const (show articlePregluingRadiusSq y < 4*R^2 by nlinarith)] with x hx
    have : cut R x = 1 := Real.smoothTransition.one_of_one_le (by
      have : articlePregluingRadiusSq x/(4*R^2) ≤ 1 := (div_le_one (by positivity)).mpr hx.le
      linarith)
    change cut R x*f x = f x
    rw [this,one_mul]
  have pr (s θ : ℝ) : articlePregluingRadiusSq (realPolarPoint s θ) = s^2 := by
    change (s*Real.cos θ)^2+(s*Real.sin θ)^2 = _
    linear_combination s^2*Real.sin_sq_add_cos_sq θ
  have pn (s θ : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ R) : ‖realPolarPoint s θ‖ ≤ R := by
    rw [polar_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_right h₀ (cutNormal_norm θ)).trans h₁
  have pb (s θ : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ R) : realPolarPoint s θ ∈ ball (0:Plane) r :=
    mem_ball_zero_iff.mpr ((pn s θ h₀ h₁).trans_lt (by linarith))
  have pg (s θ : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ R) : g =ᶠ[𝓝 (realPolarPoint s θ)] f :=
    near _ (by rw [pr]; exact pow_le_pow_left₀ h₀ h₁ 2)
  have sf' (y : Plane) (hy : y ∈ ball (0:Plane) r) : ContDiffAt ℝ 2 f y :=
    (sf.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  have ang : -(Real.pi/2) ≤ Real.pi/2 := by linarith [Real.pi_pos]
  have ab (i : Fin 3) : |ax.ofLp i| ≤ 8 := (PiLp.norm_apply_le ax i).trans hax
  have R2 : R^2 ≤ 1 := by nlinarith
  have main := articleSphereGraphChart_halfDisk_outerFlux_bound (ax.ofLp 0) (ax.ofLp 1) (ax.ofLp 2) R (-(Real.pi/2)) (Real.pi/2)
    1 4 (Real.sqrt (1+(2*M)^2)) η CV (2*M) M g R0.le (by linarith) ang (by rw [Real.cos_neg,Real.cos_pi_div_two])
    Real.cos_pi_div_two (by
      have : (1-R)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc (1-R)⁻¹^2 ≤ 2^2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) this 2
        _ = 4 := by norm_num) (by positivity) le_rfl hη CV0.le
    (fun s θ h₀ h₁ _ => (sf' _ (pb s θ h₀ h₁)).congr_of_eventuallyEq (pg s θ h₀ h₁))
    (fun s θ h₀ h₁ _ => by
      have e : fderiv ℝ g (realPolarPoint s θ) = fderiv ℝ f (realPolarPoint s θ) := (pg s θ h₀ h₁).fderiv_eq
      unfold articleSphereGraphChartSlopeX articleSphereGraphChartSlopeY flatGraphHeightPx flatGraphHeightPy
      rw [e]
      have b := (bd _ (pb s θ h₀ h₁)).2
      have b₁ : ‖fderiv ℝ f (realPolarPoint s θ) (1,0)‖ ≤ M :=
        ((fderiv ℝ f (realPolarPoint s θ)).le_opNorm (1,0)).trans (by simpa [Prod.norm_def] using b)
      have b₂ : ‖fderiv ℝ f (realPolarPoint s θ) (0,1)‖ ≤ M :=
        ((fderiv ℝ f (realPolarPoint s θ)).le_opNorm (0,1)).trans (by simpa [Prod.norm_def] using b)
      exact pair_norm_le (p := (fderiv ℝ f (realPolarPoint s θ) (1,0),fderiv ℝ f (realPolarPoint s θ) (0,1)))
        (norm_prod_le_iff.mpr ⟨b₁,b₂⟩))
    (fun s θ h₀ h₁ hθ => by
      rw [factor_germ (pg s θ h₀ h₁),one_pow,mul_one]
      refine cur _ ?_ (pn s θ h₀ h₁)
      rw [polar_eq]
      exact cut_mem h₀ hθ)
    (fun s θ h₀ h₁ _ => by rw [(pg s θ h₀ h₁).self_of_nhds]; exact (bd _ (pb s θ h₀ h₁)).1)
    (by
      have a₀ := ab 0
      have a₁ := ab 1
      have a₂ := ab 2
      have z₀ := abs_nonneg (ax.ofLp 0)
      have z₁ := abs_nonneg (ax.ofLp 1)
      have z₂ := abs_nonneg (ax.ofLp 2)
      have e₁ : |ax.ofLp 1| *R*M/2 ≤ 8*M := by
        calc |ax.ofLp 1| *R*M/2 ≤ 8*1*M/2 := by gcongr; linarith
          _ ≤ 8*M := by linarith
      have e₂ : |ax.ofLp 2| *R*M/2 ≤ 8*M := by
        calc |ax.ofLp 2| *R*M/2 ≤ 8*1*M/2 := by gcongr; linarith
          _ ≤ 8*M := by linarith
      have e₃ : |ax.ofLp 2| *R^2/2 ≤ 8 := by
        calc |ax.ofLp 2| *R^2/2 ≤ 8*1/2 := by gcongr
          _ ≤ 8 := by norm_num
      have q : 1+(2*R^2+M^2)/4 ≤ 1+(2+M^2)/4 := by linarith
      have q0 : 0 ≤ 1+(2*R^2+M^2)/4 := by positivity
      have e₄ : |ax.ofLp 2| *(1+(2*R^2+M^2)/4) ≤ 8*(1+(2+M^2)/4) := mul_le_mul a₂ q q0 (by norm_num)
      have e₅ : |ax.ofLp 1| *(1+(2*R^2+M^2)/4) ≤ 8*(1+(2+M^2)/4) := mul_le_mul a₁ q q0 (by norm_num)
      have e₆ : |ax.ofLp 0| *M ≤ 8*M := mul_le_mul_of_nonneg_right a₀ hM
      have e₇ : |ax.ofLp 0| *R ≤ 8 := by
        calc |ax.ofLp 0| *R ≤ 8*1 := by gcongr; linarith
          _ = 8 := by norm_num
      rw [hCV]
      linarith)
    (fun t => by
      unfold flatGraphHeightPx flatGraphCoordinateX
      by_cases ht : |t| < r
      · have m : ((0:ℝ),t) ∈ ball (0:Plane) r := by
          rw [mem_ball_zero_iff]
          simpa [Prod.norm_def] using ht
        have df := (sf' _ m).differentiableAt two_ne_zero
        have dc := (cut_smooth R).differentiable (by simp) ((0:ℝ),t)
        have c0 : fderiv ℝ (cut R) ((0:ℝ),t) (1,0) = 0 := by
          have l : HasDerivAt (fun s : ℝ => ((s,t) : Plane)) (1,0) 0 := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 t)
          have h₁ : HasDerivAt (fun s : ℝ => cut R (s,t)) (fderiv ℝ (cut R) ((0:ℝ),t) (1,0)) 0 :=
            HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s,t) : Plane)) 0 dc.hasFDerivAt l
          have ev : (fun s : ℝ => cut R (-s,t)) = fun s : ℝ => cut R (s,t) := by
            funext s
            simp [cut,articlePregluingRadiusSq]
          have h₃ := HasDerivAt.comp (h₂ := fun s : ℝ => cut R (s,t)) (0:ℝ) (by rw [neg_zero]; exact h₁) (hasDerivAt_neg (0:ℝ))
          have : (fun s : ℝ => cut R (s,t)) ∘ Neg.neg = fun s : ℝ => cut R (s,t) := ev
          rw [this] at h₃
          have := h₁.unique h₃
          linarith
        have := (dc.hasFDerivAt.mul df.hasFDerivAt).fderiv
        change fderiv ℝ g _ = _ at this
        rw [this]
        simp [c0,neu t ht]
      · have : g =ᶠ[𝓝 ((0:ℝ),t)] fun _ => 0 := by
          have h := radii ((0:ℝ),t) (by simpa [Prod.norm_def] using not_lt.mp ht)
          filter_upwards [rc.continuousAt.eventually_const_lt (show 8*R^2 < articlePregluingRadiusSq ((0:ℝ),t) by nlinarith)]
            with x hx
          have : cut R x = 0 := Real.smoothTransition.zero_of_nonpos (by
            have : 2 ≤ articlePregluingRadiusSq x/(4*R^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
            linarith)
          change cut R x*f x = 0
          rw [this,zero_mul]
        rw [this.fderiv_eq]
        simp)
  have ce : ∫ θ in -(Real.pi/2)..(Real.pi/2), halfDensity (cutJet R ax (heightJet f halfPlane (R • cutNormal θ)) θ) =
      ∫ θ in -(Real.pi/2)..(Real.pi/2),
        articleSphereGraphChartPolarRadialCurrent (ax.ofLp 0) (ax.ofLp 1) (ax.ofLp 2) g R θ := by
    refine integral_congr fun θ hθ => ?_
    rw [uIcc_of_le ang] at hθ
    have gp := pg R θ R0.le le_rfl
    have m := cut_mem R0.le hθ
    have fw : fderivWithin ℝ f halfPlane (R • cutNormal θ) = fderiv ℝ f (R • cutNormal θ) :=
      ((sf' _ (by rw [← polar_eq]; exact pb R θ R0.le le_rfl)).differentiableAt two_ne_zero).fderivWithin
        (halfPlane_unique _ m)
    have hd := cut_denom R0.le (by linarith : R < 1) f (θ := θ)
    beta_reduce
    unfold cutJet heightJet articleSphereGraphChartPolarRadialCurrent planarCurrentPolarRadial
      articleSphereGraphChartCurrentX articleSphereGraphChartCurrentY articleSphereConformalGraphCurrent
      articleSphereGraphChartDensity articleSphereGraphChartSlopeX articleSphereGraphChartSlopeY
      articleSphereGraphChartAxisRotationX articleSphereGraphChartAxisRotationY articleSphereGraphChartAxisRotationZ
      articleSphereGraphChartAxisRotation articleSphereGraphChartAreaWeight flatGraphKillingHeightW flatGraphHeightPx flatGraphHeightPy
    rw [gp.fderiv_eq,gp.self_of_nhds,fw,polar_eq]
    rw [graphPoint_eq,denom_vec] at hd
    exact halfDensity_current (cutNormal θ) _ ax hd
  rw [ce]
  refine main.trans (le_of_eq ?_)
  ring

theorem factor_continuous {f : Plane → ℝ} {y : Plane} (hf : ContDiffAt ℝ 3 f y)
    (hd : articleSphereDenominatorCoord y.1 y.2 (f y) ≠ 0) :
    ContinuousAt (fun y : Plane => articleSphereGraphChartConformalMeanCurvatureFactor f y.1 y.2) y := by
  have g := hf.fderiv_right (m := 2) (by norm_num)
  have hx : ContDiffAt ℝ 2 (flatGraphHeightPx f) y := g.clm_apply contDiffAt_const
  have hy : ContDiffAt ℝ 2 (flatGraphHeightPy f) y := g.clm_apply contDiffAt_const
  have sec {h : Plane → ℝ} (hh : ContDiffAt ℝ 2 h y) (v : Plane) : ContinuousAt (fun y => fderiv ℝ h y v) y :=
    ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have c₀ := hf.continuousAt
  have c₁ := hx.continuousAt
  have c₂ := hy.continuousAt
  have c₃ : ContinuousAt (flatGraphHeightFxx f) y := sec hx _
  have c₄ : ContinuousAt (flatGraphHeightFxy f) y := sec hx _
  have c₅ : ContinuousAt (flatGraphHeightFyy f) y := sec hy _
  have cw : ContinuousAt (articleSphereGraphChartAreaWeight f) y := by
    change ContinuousAt (fun y => Real.sqrt (1+flatGraphHeightPx f y^2+flatGraphHeightPy f y^2)) y
    fun_prop
  have w0 : articleSphereGraphChartAreaWeight f y ≠ 0 := (flatGraphW_pos _).ne'
  have cd : ContinuousAt (fun y : Plane => articleSphereDenominatorCoord y.1 y.2 (f y)) y := by
    unfold articleSphereDenominatorCoord
    fun_prop
  have w3 : articleSphereGraphChartAreaWeight f y^3 ≠ 0 := pow_ne_zero 3 w0
  unfold articleSphereGraphChartConformalMeanCurvatureFactor flatGraphMeanCurvatureTrace flatGraphUnitNormalWithWeight
    articleSphereConformalPotentialGradientCoord SteklovLean.CatenoidHarmonicEndData.dot3
  simp only [Prod.mk.eta]
  fun_prop (disch := assumption)

/-- **The flux of the middle graph.** -/
theorem middle_flux {A r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ {α k t η R : ℝ} {B : Plane → ℝ} {K : E3 → E3} {L : E3 ≃ₗᵢ[ℝ] E3} {ax : E3}, (∀ X, K (L X) = L (cross ax X)) → ‖ax‖ ≤ 8 →
    BridgeTail.MiddleGraph true α A r₀ k t η B → 0 ≤ η → (∀ t : ℝ, |t| < r₀ → fderiv ℝ B (0,t) (1,0) = 0) → 0 < R → R ≤ ε →
    |cutFlux K (fun y => L (chartGraph B y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)| ≤ C*η*R^2 := by
  by_cases hA : 0 ≤ A
  swap
  · refine ⟨1,1,one_pos,one_pos,fun _ _ h _ _ _ _ => absurd ?_ hA⟩
    exact (norm_nonneg _).trans (h.jets (j := 0) (by norm_num) (mem_ball_self hr₀))
  obtain ⟨C,hC,flux⟩ := graph_flux hA
  refine ⟨C*2,min (r₀/32) (1/(16*(A+2))),by positivity,by positivity,?_⟩
  intro α k t η R B K L ax hK hax mg hη neu R0 hR
  have R1 : 32*R ≤ r₀ := by linarith [hR.trans (min_le_left _ _)]
  have R2 : R*(16*(A+2)) ≤ 1 := by
    have := hR.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have RA : 0 ≤ R*A := by positivity
  have R3 : R ≤ 1/32 := by linarith
  have d₁ (y) (hy : y ∈ ball (0:Plane) r₀) : ‖fderiv ℝ B y‖ ≤ A := by
    have := mg.jets (j := 1) (by norm_num) hy
    rwa [norm_iteratedFDeriv_one] at this
  have d₀ (y) (hy : y ∈ ball (0:Plane) r₀) : |B y| ≤ A := by
    have := mg.jets (j := 0) (by norm_num) hy
    rwa [norm_iteratedFDeriv_zero] at this
  have sB (y) (hy : y ∈ ball (0:Plane) r₀) := mg.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  have small (y : Plane) (hy : ‖y‖ ≤ 2*R) : |B y| ≤ A*(2*R) := by
    have := (convex_ball (0:Plane) r₀).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (sB x hx).differentiableAt (by simp)) d₁ (mem_ball_self hr₀)
      (mem_ball_zero_iff.mpr (by linarith : ‖y‖ < r₀))
    rw [mg.value,sub_zero,sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hy hA)
  have den (y : Plane) (hy : ‖y‖ ≤ 2*R) : 1/2 ≤ articleSphereDenominatorCoord y.1 y.2 (B y) := by
    have : |y.1| ≤ 2*R := (norm_fst_le y).trans hy
    unfold articleSphereDenominatorCoord
    nlinarith [le_abs_self y.1,sq_nonneg y.1,sq_nonneg y.2,sq_nonneg (B y)]
  have inner (y : Plane) (h₀ : 0 < y.1) (hy : ‖y‖ ≤ 2*R) :
      |articleSphereGraphChartConformalMeanCurvatureFactor B y.1 y.2| ≤ 2*η := by
    let z : ℂ := ⟨y.1,y.2⟩
    have z₁ : |z.re| ≤ 2*R := (norm_fst_le y).trans hy
    have z₂ : |z.im| ≤ 2*R := (norm_snd_le y).trans hy
    have zn : ‖z‖ ≤ 4*R := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
    have z0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h => h₀.ne' (congrArg Complex.re h)
    have def' := (mg.defect (‖z‖/2) (by positivity) (by linarith) z
      ⟨by linarith,by linarith,fun _ => h₀⟩).1
    rw [abs_mul,abs_of_pos (by positivity : 0 < (‖z‖/2)^2),mul_comm η] at def'
    have cur := le_of_mul_le_mul_left def' (by positivity)
    have hY : ‖horizontalEndGraphPoint (pull B) z‖ < 1/4 := by
      have e : ‖horizontalEndGraphPoint (pull B) z‖^2 = z.re^2+z.im^2+(B y)^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [horizontalEndGraphPoint,Fin.sum_univ_succ,pull,z]
        ring
      have b := small y hy
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [e,← sq_abs z.re,← sq_abs z.im,← sq_abs (B y)]
      have q₁ : |z.re|^2 ≤ (1/16)^2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have q₂ : |z.im|^2 ≤ (1/16)^2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have q₃ : |B y|^2 ≤ (1/8)^2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      linarith
    rw [trace_factor mg.smooth (mem_ball_zero_iff.mpr (by linarith : ‖y‖ < r₀)) hY,abs_mul] at cur
    have d := den y hy
    change |articleSphereDenominatorCoord y.1 y.2 (B y)| * _ ≤ η at cur
    rw [abs_of_pos (by linarith)] at cur
    have := mul_le_mul_of_nonneg_right d
      (abs_nonneg (articleSphereGraphChartConformalMeanCurvatureFactor B y.1 y.2))
    linarith
  have closed (y : Plane) (h₀ : y ∈ halfPlane) (hy : ‖y‖ ≤ R) :
      |articleSphereGraphChartConformalMeanCurvatureFactor B y.1 y.2| ≤ 2*η := by
    have my : y ∈ ball (0:Plane) r₀ := mem_ball_zero_iff.mpr (by linarith)
    have ct := factor_continuous ((sB y my).of_le (by simp)) (by linarith [den y (by linarith)] :
      0 < articleSphereDenominatorCoord y.1 y.2 (B y)).ne'
    have l : Tendsto (fun s : ℝ => ((y.1+s,y.2) : Plane)) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun s : ℝ => ((y.1+s,y.2) : Plane) := by fun_prop
      have h := this.tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (ct.abs.tendsto.comp l) ?_
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds R0).filter_mono nhdsWithin_le_nhds] with s hs hs1
    have s0 : 0 < s := hs
    have y0 : 0 ≤ y.1 := h₀
    refine inner (y.1+s,y.2) (by change 0 < y.1+s; linarith) (norm_prod_le_iff.mpr ⟨?_,(norm_snd_le y).trans (by linarith)⟩)
    have := (norm_fst_le y).trans hy
    rw [Real.norm_eq_abs,abs_of_nonneg y0] at this
    change |y.1+s| ≤ 2*R
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [cutFlux_half hK (f := B) fun θ hθ => ⟨((sB _ (mem_ball_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos R0]
      exact (mul_le_of_le_one_right R0.le (cutNormal_norm θ)).trans_lt (by linarith)))).differentiableAt
        (by simp)).differentiableWithinAt,halfPlane_unique _ (cut_mem R0.le hθ),cut_denom R0.le (by linarith) _⟩]
  refine (flux R0 (by linarith) (by linarith : 4*R ≤ r₀) mg.smooth (by positivity : 0 ≤ 2*η) hax
    (fun y hy => ⟨d₀ y hy,d₁ y hy⟩) neu closed).trans (le_of_eq ?_)
  ring

end SteklovLean.Realization.Flux
