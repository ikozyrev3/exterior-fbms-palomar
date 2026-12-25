module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Flux.CapPerturb
public import SteklovLean.Realization.Flux.MiddleFlux

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# lem:flux at the half centres of the stacking

The frame of a half centre is recentred by `(b,p)`, so that the axis of the rotation field differs from the one of the symmetric
case by `O(|b|+|p|) = O(τ |log τ|)`; the middle graph is even up to third order; and its own flux is `O(τ² |log τ|² R²)`.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
  SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
  SteklovLean.Realization.Finite.InitialError
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-! ### The frame -/

/-- The recentring rotation. -/
def recentre (b p : ℝ) : E3 ≃ₗᵢ[ℝ] E3 := (articleHalfRecenteringQTransposeLinearIsometryEquiv b p).symm

theorem recentre_apply (b p : ℝ) (X : E3) : recentre b p X =
    let C := articleHalfRecenteringCandidateFirst b
    let S := articleHalfRecenteringCandidateSine b
    let w := Real.sqrt (1+p^2)
    vec3 (X.ofLp 0*C-X.ofLp 1*(p/w*S)-X.ofLp 2*(1/w*S)) (X.ofLp 1*(1/w)-X.ofLp 2*(p/w))
      (X.ofLp 0*S+X.ofLp 1*(p/w*C)+X.ofLp 2*(1/w*C)) := by
  unfold recentre
  rw [frame_columns]
  ext i
  fin_cases i <;> simp [vec3,articleHalfRecenteringQColumn0,articleHalfRecenteringQColumn1,articleHalfRecenteringQColumn2,
      articleHalfRecenteringQMeridian,sphereChartXAxis,PiLp.single_apply] <;> ring

theorem recentre_cross (b p : ℝ) (u v : E3) : cross (recentre b p u) (recentre b p v) = recentre b p (cross u v) := by
  obtain ⟨s,-,hs⟩ := cross_isometry (recentre b p)
  have w0 : 0 < Real.sqrt (1+p^2) := Real.sqrt_pos.mpr (by positivity)
  have one : s = 1 := by
    have h := hs (vec3 1 0 0) (vec3 0 1 0)
    have e : cross (vec3 1 0 0) (vec3 0 1 0) = vec3 0 0 1 := by rw [cross_eq]; ext i; fin_cases i <;> simp [vec3]
    rw [e,recentre_apply,recentre_apply,recentre_apply,cross_eq] at h
    have h₀ := congrArg (fun X : E3 => X.ofLp 0) h
    have h₂ := congrArg (fun X : E3 => X.ofLp 2) h
    simp only [vec3_0,vec3_1,vec3_2,PiLp.smul_apply,smul_eq_mul] at h₀ h₂
    have cs : articleHalfRecenteringCandidateFirst b^2+articleHalfRecenteringCandidateSine b^2 = 1 := by
      unfold articleHalfRecenteringCandidateFirst articleHalfRecenteringCandidateSine
      field_simp
      ring
    have iw : 1/Real.sqrt (1+p^2) ≠ 0 := by positivity
    have : (1/Real.sqrt (1+p^2))*(s-1) = 0 := by
      linear_combination (-(1/Real.sqrt (1+p^2))*(s-1))*cs-articleHalfRecenteringCandidateFirst b*h₂+
        articleHalfRecenteringCandidateSine b*h₀
    have := (mul_eq_zero.mp this).resolve_left iw
    linarith
  rw [hs,one,one_smul]

/-- The axis of the rotation field in the frame of a half centre of the stacking. -/
def stackAxis (b p : ℝ) : E3 := (recentre b p).symm (vec3 (3/4) 0 1)

theorem rotation_stackFrame (θ : Real.Angle) (b p : ℝ) (X : E3) :
    rotationField (4/5) (stackFrame θ b p X) = stackFrame θ b p (cross (stackAxis b p) X) := by
  have e (Y : E3) : stackFrame θ b p Y = halfFrame (4/5) θ (recentre b p Y) := by
    unfold halfFrame
    rw [Real.Angle.coe_toReal]
    rfl
  have q : Real.sqrt (1-(4/5:ℝ)^2)/(4/5) = 3/4 := by
    rw [show 1-(4/5:ℝ)^2 = (3/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num
  rw [e,e,rotation_halfFrame (by norm_num) (by norm_num),q,← recentre_cross]
  unfold stackAxis
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem stackAxis_near {b p : ℝ} (hb : |b| ≤ 1) (hp : |p| ≤ 1) : ‖stackAxis b p-vec3 (3/4) 0 1‖ ≤ 8*(|b|+|p|) := by
  have e : ‖stackAxis b p-vec3 (3/4) 0 1‖ = ‖vec3 (3/4) 0 1-recentre b p (vec3 (3/4) 0 1)‖ := by
    rw [← (recentre b p).norm_map (stackAxis b p-_),map_sub]
    unfold stackAxis
    rw [LinearIsometryEquiv.apply_symm_apply]
  have w1 : 1 ≤ Real.sqrt (1+p^2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p])
  have w2 : Real.sqrt (1+p^2) ≤ 1+|p| := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_abs p,abs_nonneg p]⟩
  have w0 : 0 < Real.sqrt (1+p^2) := by linarith
  have i₁ : 0 ≤ 1/Real.sqrt (1+p^2) := by positivity
  have i₂ : 1/Real.sqrt (1+p^2) ≤ 1 := (div_le_one w0).mpr w1
  have i₃ : 1-|p| ≤ 1/Real.sqrt (1+p^2) := by
    rw [le_div_iff₀ w0]
    nlinarith [abs_nonneg p]
  have b2 : b^2 ≤ |b| := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have m0 : 0 < 1+b^2/4 := by positivity
  have C₁ : |articleHalfRecenteringCandidateFirst b-1| ≤ |b| := by
    have : articleHalfRecenteringCandidateFirst b-1 = -((b^2/2)/(1+b^2/4)) := by
      unfold articleHalfRecenteringCandidateFirst
      field_simp
      ring
    rw [this,abs_neg,abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by linarith [sq_nonneg b])).trans (by linarith [sq_nonneg b])
  have S₁ : |articleHalfRecenteringCandidateSine b| ≤ |b| := by
    unfold articleHalfRecenteringCandidateSine
    rw [abs_div,abs_of_pos m0]
    exact div_le_self (abs_nonneg _) (by linarith [sq_nonneg b])
  set C := articleHalfRecenteringCandidateFirst b
  set S := articleHalfRecenteringCandidateSine b
  set w := Real.sqrt (1+p^2)
  have q₁ : |1/w*S| ≤ |b| := by
    rw [abs_mul,abs_of_nonneg i₁]
    exact (mul_le_of_le_one_left (abs_nonneg _) i₂).trans S₁
  have q₂ : |p/w| ≤ |p| := by
    rw [abs_div,abs_of_pos w0]
    exact div_le_self (abs_nonneg _) w1
  have q₃ : |1/w*(C-1)| ≤ |b| := by
    rw [abs_mul,abs_of_nonneg i₁]
    exact (mul_le_of_le_one_left (abs_nonneg _) i₂).trans C₁
  rw [e,recentre_apply]
  have b0 := abs_nonneg b
  have p0 := abs_nonneg p
  have n (x y z : ℝ) : ‖vec3 x y z‖ ≤ |x|+|y|+|z| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three,vec3_0,vec3_1,vec3_2]
    nlinarith [sq_abs x,sq_abs y,sq_abs z,abs_nonneg x,abs_nonneg y,abs_nonneg z,mul_nonneg (abs_nonneg x) (abs_nonneg y),
      mul_nonneg (abs_nonneg x) (abs_nonneg z),mul_nonneg (abs_nonneg y) (abs_nonneg z)]
  have ev : vec3 (3/4) 0 1-vec3 (3/4*C-0*(p/w*S)-1*(1/w*S)) (0*(1/w)-1*(p/w)) (3/4*S+0*(p/w*C)+1*(1/w*C)) =
      vec3 (-(3/4)*(C-1)+1/w*S) (p/w) (-(3/4)*S+(-(1/w*(C-1))+(1-1/w))) := by
    ext i
    fin_cases i <;> simp [vec3] <;> ring
  change ‖vec3 (3/4) 0 1-vec3 (3/4*C-0*(p/w*S)-1*(1/w*S)) (0*(1/w)-1*(p/w)) (3/4*S+0*(p/w*C)+1*(1/w*C))‖ ≤ _
  rw [ev]
  refine (n _ _ _).trans ?_
  have t₁ := abs_add_le (-(3/4)*(C-1)) (1/w*S)
  have t₂ := abs_add_le (-(3/4)*S) (-(1/w*(C-1))+(1-1/w))
  have t₃ := abs_add_le (-(1/w*(C-1))) (1-1/w)
  have t₄ : |1-1/w| ≤ |p| := by rw [abs_of_nonneg (by linarith)]; linarith
  have a₁ : |-(3/4)*(C-1)| = 3/4*|C-1| := by rw [abs_mul]; norm_num
  have a₂ : |-(3/4)*S| = 3/4*|S| := by rw [abs_mul]; norm_num
  rw [abs_neg] at t₃
  linarith

/-! ### The slope of the recentring -/

/-- The slope of the midpoint field at the marks is `O(τ)`. -/
theorem stack_slope_linear (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) : ∃ A : ℝ, 0 < A ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ i, 0 < i ∧ i < m+2 → ∀ j, |stackMiddleSlope a u i j| ≤ A*τ := by
  obtain ⟨K,hK,bound⟩ := stack_kernel_deriv_bound (by positivity : 0 < d/3)
  have hN := stackSize_pos n m
  refine ⟨2*(stackSize n m*Real.exp 1*K),by positivity,?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one] with τ ht ht1
  change 0 < τ at ht
  intro v q z hq hq1 hs sep data α a u i hi j
  obtain ⟨mass,_⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  obtain ⟨hm,hp⟩ := stack_mark_away sep (by linarith : 3*(d/3) ≤ d) i hi j
  obtain ⟨r,br,dr⟩ := stack_interface_slope (by positivity) (by positivity) hK bound mass (a i j) hm
  obtain ⟨s,bs,ds⟩ := stack_interface_slope (by positivity) (by positivity) hK bound mass (a i j) hp
  have der : HasDerivAt (stackMiddleTrace a u i j) ((r-s)/2) 0 := by
    have H := (((hasDerivAt_const (0:ℝ) ((α i+α (i+1))*upsilon (4/5) (Real.artanh (4/5)))).add
      dr).sub ds).div_const 2
    rw [zero_add] at H
    apply H.congr_of_eventuallyEq
    filter_upwards with t
    simp only [stackMiddleTrace,u,stackingSheetField,Nat.add_sub_cancel,Pi.sub_apply,
      Pi.add_apply,boundaryCylinderPoint]
    ring
  unfold stackMiddleSlope
  rw [der.deriv,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 4/5)]
  have : 0 ≤ stackSize n m*Real.exp 1*K*τ := by positivity
  linarith [abs_sub r s]

/-! ### The even approximation of the middle graph -/

/-- The jet of the quadratic part. -/
def quadJet (k t : ℝ) (w : Plane) : ℝ × Plane := (middleQuad k t w,((k+t/2)*w.1,(-k+t/2)*w.2))

theorem quadJet_near {α A r₀ k t η : ℝ} {B : Plane → ℝ} (mg : BridgeTail.MiddleGraph true α A r₀ k t η B) (hr₀ : 0 < r₀)
    {w : Plane} (hw : w ∈ halfPlane) (h₁ : ‖w‖ < r₀) (h₂ : ‖w‖ ≤ 1) :
    ‖heightJet B halfPlane w-quadJet k t w‖ ≤ A*‖w‖^2 := by
  have A0 : 0 ≤ A := (norm_nonneg _).trans (mg.jets (j := 0) (by norm_num) (mem_ball_self hr₀))
  have m : w ∈ ball (0:Plane) r₀ := mem_ball_zero_iff.mpr h₁
  obtain ⟨-,rem⟩ := (mg.middleJet hr₀ le_rfl).remainder w m
  have r₀' := rem 0 (by norm_num)
  have r₁ := rem 1 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at r₀'
  rw [norm_iteratedFDeriv_one] at r₁
  have dB := (mg.smooth.contDiffAt (isOpen_ball.mem_nhds m)).differentiableAt (by simp)
  have dQ : DifferentiableAt ℝ (middleQuad k t) w := (middleQuad_smooth k t).differentiable (by simp) w
  have fd : fderiv ℝ (fun w => B w-middleQuad k t w) w = fderiv ℝ B w-middleHessian k t w := by
    rw [fderiv_fun_sub dB dQ,middleQuad_fderiv]
  rw [fd] at r₁
  have b (v : Plane) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ B w v-middleHessian k t w v‖ ≤ A*‖w‖^2 := by
    have := (fderiv ℝ B w-middleHessian k t w).le_opNorm v
    exact this.trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans r₁)
  have b₁ := b (1,0) (by simp [Prod.norm_def])
  have b₂ := b (0,1) (by simp [Prod.norm_def])
  have e₁ : middleHessian k t w (1,0) = (k+t/2)*w.1 := by simp [middleHessian]
  have e₂ : middleHessian k t w (0,1) = (-k+t/2)*w.2 := by simp [middleHessian]
  rw [e₁] at b₁
  rw [e₂] at b₂
  unfold heightJet quadJet
  rw [dB.fderivWithin (halfPlane_unique w hw)]
  refine norm_prod_le_iff.mpr ⟨r₀'.trans ?_,norm_prod_le_iff.mpr ⟨b₁,b₂⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h₂ (by norm_num)) A0

theorem quadJet_bound {k t A : ℝ} (hk : |k| ≤ A) (ht : |t| ≤ 2*A) {w : Plane} {R : ℝ} (hw : ‖w‖ ≤ R) (hR : R ≤ 1) :
    ‖quadJet k t w‖ ≤ 2*A*R := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans hk
  have R0 : 0 ≤ R := (norm_nonneg _).trans hw
  have w₁ : |w.1| ≤ R := (norm_fst_le w).trans hw
  have w₂ : |w.2| ≤ R := (norm_snd_le w).trans hw
  obtain ⟨k₁,k₂⟩ := abs_le.mp hk
  obtain ⟨t₁,t₂⟩ := abs_le.mp ht
  have c₁ : |k+t/2| ≤ 2*A := abs_le.mpr ⟨by linarith,by linarith⟩
  have c₂ : |-k+t/2| ≤ 2*A := abs_le.mpr ⟨by linarith,by linarith⟩
  refine norm_prod_le_iff.mpr ⟨?_,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · have e : middleQuad k t w = 1/2*((k+t/2)*w.1*w.1+(-k+t/2)*w.2*w.2) := by unfold middleQuad; ring
    change |middleQuad k t w| ≤ _
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have u₁ : |(k+t/2)*w.1*w.1| ≤ 2*A*R*1 := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul c₁ w₁ (abs_nonneg _) (by positivity)) (w₁.trans hR) (abs_nonneg _) (by positivity)
    have u₂ : |(-k+t/2)*w.2*w.2| ≤ 2*A*R*1 := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul c₂ w₂ (abs_nonneg _) (by positivity)) (w₂.trans hR) (abs_nonneg _) (by positivity)
    linarith [abs_add_le ((k+t/2)*w.1*w.1) ((-k+t/2)*w.2*w.2)]
  · change |(k+t/2)*w.1| ≤ _
    rw [abs_mul]
    exact mul_le_mul c₁ w₁ (abs_nonneg _) (by positivity)
  · change |(-k+t/2)*w.2| ≤ _
    rw [abs_mul]
    exact mul_le_mul c₂ w₂ (abs_nonneg _) (by positivity)

/-! ### The flux -/

/-- **Cap fluxes, half centre of the stacking**, uniformly in the data of the bridge. -/
theorem stack_cap_flux {A r₀ : ℝ} (hA : 0 < A) (hr₀ : 0 < r₀) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ (θ : Real.Angle) (b p : ℝ) (T : StackHalfBridge) (v : ℂ → ℝ) (α : ℝ), T.gap = gapPlane v →
      |b|+|p| ≤ A*(τ*|Real.log τ|) →
      (∃ k t : ℝ, BridgeTail.MiddleGraph true α A r₀ k t (A*(τ*|Real.log τ|)^2) (uncurry T.B)) →
      (∀ t : ℝ, |t| < r₀ → fderiv ℝ (uncurry T.B) (0,t) (1,0) = 0) →
      0 < T.a → τ ≤ A*T.a → T.a ≤ A*τ → |T.c| ≤ A*T.a → halfGapEstimate A τ T.a T.c α v →
      ∀ R : ℝ, 2*Real.sqrt τ < R → R ≤ articleInitialErrorMatchingRadius τ →
        |halfCapFlux (rotationField (4/5)) (stackFrame θ b p) T (Real.sqrt τ) R+2*Real.pi*T.a*T.c| ≤
          C*|Real.log τ|^9*(T.a^2*R+T.a^4/R^3+τ*T.a^2/R+τ^2*R^2) ∧
        halfStable (rotationField (4/5)) (stackFrame θ b p) T (Real.sqrt τ) R (C*|Real.log τ|^2) := by
  let K := 8*A+1
  have K1 : 1 ≤ K := by unfold K; linarith
  have AK : A ≤ K := by unfold K; linarith
  obtain ⟨C₁,hC₁,pair⟩ := half_pair K1
  obtain ⟨C₂,ε,hC₂,hε,base⟩ := middle_flux (A := A) hr₀
  obtain ⟨C₃,hC₃,pert⟩ := half_cap_perturb K1
  let D := 15*A
  have D0 : 0 < D := by unfold D; positivity
  refine ⟨C₁*(1+D)+2*(C₂*A)+C₃,by positivity,?_⟩
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [pair,pert,hs.eventually (eventually_le_nhds (show 0 < min (ε/3) (min (r₀/6) (1/100)) by positivity)),
    log_small D one_pos,log_small A one_pos,self_mem_nhdsWithin,
    (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds]
    with τ pair pert small logs logA hτ hτ1 θ b p T v α hgap hbp mg neu ha ha₁ ha₂ hc hv R hR₁ hR₂
  obtain ⟨k,t,mg⟩ := mg
  have τ0 : 0 < τ := hτ
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr τ0
  have ss : Real.sqrt τ*Real.sqrt τ = τ := Real.mul_self_sqrt τ0.le
  have ℓ1 : 1 ≤ |Real.log τ| := by
    have := Real.log_lt_log τ0 hτ1
    rw [Real.log_exp] at this
    rw [abs_of_neg (by linarith)]
    linarith
  have small₁ := small.trans (min_le_left _ _)
  have small₂ := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have small₃ := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have mr : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  have R0 : 0 < R := by linarith
  have hR₂' : R ≤ 5/2*Real.sqrt τ := hR₂
  have lin {M : ℝ} (hM : 0 < M) (h : M*|Real.log τ|^2*Real.sqrt τ ≤ 1) : M*(τ*|Real.log τ|) ≤ Real.sqrt τ := by
    have e : |Real.log τ| ≤ |Real.log τ|^2 := le_self_pow₀ ℓ1 two_ne_zero
    calc M*(τ*|Real.log τ|) ≤ M*(τ*|Real.log τ|^2) := by gcongr
      _ = (M*|Real.log τ|^2*Real.sqrt τ)*Real.sqrt τ := by linear_combination (-(M*|Real.log τ|^2))*ss
      _ ≤ 1*Real.sqrt τ := mul_le_mul_of_nonneg_right h s0.le
      _ = Real.sqrt τ := one_mul _
  have hbp1 : |b|+|p| ≤ 1 := hbp.trans ((lin hA logA).trans (by linarith))
  have ax₁ := stackAxis_near (b := b) (p := p) (by linarith [abs_nonneg p]) (by linarith [abs_nonneg b])
  let δ := D*(τ*|Real.log τ|)
  have δ0 : 0 ≤ δ := by unfold δ; positivity
  have δs : δ ≤ Real.sqrt τ := lin D0 logs
  have axδ : ‖stackAxis b p-vec3 (3/4) 0 1‖ ≤ δ := by
    have : 0 ≤ A*(τ*|Real.log τ|) := by positivity
    change _ ≤ 15*A*(τ*|Real.log τ|)
    linarith
  have ax8 : ‖stackAxis b p‖ ≤ 8 := by
    have := vec3_norm (3/4)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 3/4)] at this
    linarith [norm_le_norm_sub_add (stackAxis b p) (vec3 (3/4) 0 1)]
  have nx (φ : ℝ) : ‖R • cutNormal φ‖ ≤ R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos R0]
    exact mul_le_of_le_one_right R0.le (cutNormal_norm φ)
  have sP (φ : ℝ) : ContDiffAt ℝ 1 (uncurry T.B) (R • cutNormal φ) :=
    (mg.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ((nx φ).trans_lt (by linarith))))).of_le (by simp)
  obtain ⟨mB,nB⟩ := mg.ball_norm (R := articleInitialErrorMatchingRadius τ) (by rw [mr]; positivity) (by rw [mr]; linarith)
    (by rw [mr]; linarith)
  obtain ⟨kA,tA⟩ := mg.coeff hr₀
  have main := pair (h := 3/4) (δ := δ) (bs := fun φ => quadJet k t (R • cutNormal φ)) (rotation_stackFrame θ b p)
    (by rw [abs_of_pos] <;> norm_num) axδ δ0 δs ha (ha₁.trans (mul_le_mul_of_nonneg_right AK ha.le))
    (ha₂.trans (mul_le_mul_of_nonneg_right AK τ0.le)) (hc.trans (mul_le_mul_of_nonneg_right AK ha.le)) mB
    (nB.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (sq_nonneg _))) (halfGapEstimate_mono AK ha hv) hR₁.le hR₂
    (fun φ _ => sP φ) (by
      have := cutNormal_continuous
      unfold quadJet middleQuad
      exact Continuous.continuousOn (by fun_prop)) fun φ hφ => by
      refine ⟨(quadJet_bound kA tA (nx φ) (by linarith)).trans (by gcongr),?_,?_⟩
      · refine (quadJet_near mg hr₀ (cut_mem R0.le hφ) ((nx φ).trans_lt (by linarith)) ((nx φ).trans (by linarith))).trans ?_
        have e₁ : ‖R • cutNormal φ‖^2 ≤ (5/2*Real.sqrt τ)^2 := pow_le_pow_left₀ (norm_nonneg _) ((nx φ).trans hR₂') 2
        have e₂ : (5/2*Real.sqrt τ)^2 = 25/4*τ := by rw [mul_pow,sq (Real.sqrt τ),ss]; norm_num
        rw [e₂] at e₁
        have e₃ : τ ≤ τ*|Real.log τ| := le_mul_of_one_le_right τ0.le ℓ1
        calc A*‖R • cutNormal φ‖^2 ≤ A*(15*(τ*|Real.log τ|)) := mul_le_mul_of_nonneg_left (by linarith) hA.le
          _ = δ := by unfold δ D; ring
      · rw [cutNormal_neg]
        unfold quadJet heightMirror flip middleQuad
        simp
  have bs := base (rotation_stackFrame θ b p) ax8 mg (by positivity) neu R0 (by linarith)
  have ha₁' := ha₁.trans (mul_le_mul_of_nonneg_right AK ha.le)
  have ha₂' := ha₂.trans (mul_le_mul_of_nonneg_right AK τ0.le)
  have hc' := hc.trans (mul_le_mul_of_nonneg_right AK ha.le)
  have nB' := nB.trans (mul_le_mul_of_nonneg_right (show 8*A ≤ K by unfold K; linarith) (sq_nonneg _))
  refine ⟨?_,(pert (h := 3/4) (δ := δ) T v hgap (rotation_stackFrame θ b p) (by rw [abs_of_pos] <;> norm_num) axδ δs ha ha₁' ha₂' hc'
    mB nB' (halfGapEstimate_mono AK ha hv) R hR₁ hR₂ fun φ _ => sP φ).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)) ha.le R0.le⟩
  rw [halfCapFlux_plateau s0 hR₁ (by linarith),hgap]
  set F₁ := cutFlux (rotationField (4/5)) (fun y => stackFrame θ b p (chartGraph (articlePregluingPlateauGraph 1 (uncurry T.B)
    (gapPlane v)) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)
  set F₂ := cutFlux (rotationField (4/5)) (fun y => stackFrame θ b p (chartGraph (articlePregluingPlateauGraph (-1) (uncurry T.B)
    (gapPlane v)) y)) halfPlane R (-(Real.pi/2)) (Real.pi/2)
  set F₀ := cutFlux (rotationField (4/5)) (fun y => stackFrame θ b p (chartGraph (uncurry T.B) y)) halfPlane R
    (-(Real.pi/2)) (Real.pi/2)
  have tri : |F₁+F₂+2*Real.pi*T.a*T.c| ≤ |F₁+F₂-2*F₀+2*Real.pi*T.a*T.c|+2*|F₀| := by
    calc |F₁+F₂+2*Real.pi*T.a*T.c| = |(F₁+F₂-2*F₀+2*Real.pi*T.a*T.c)+2*F₀| := by ring_nf
      _ ≤ |F₁+F₂-2*F₀+2*Real.pi*T.a*T.c|+|2*F₀| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine tri.trans ((add_le_add main (mul_le_mul_of_nonneg_left bs (by norm_num))).trans ?_)
  have ℓ0 : 0 ≤ |Real.log τ| := by linarith
  have p₈ : |Real.log τ|^8 ≤ |Real.log τ|^9 := pow_le_pow_right₀ ℓ1 (by norm_num)
  have p₂ : |Real.log τ|^2 ≤ |Real.log τ|^9 := pow_le_pow_right₀ ℓ1 (by norm_num)
  have u₁ : 0 ≤ T.a^2*R+T.a^4/R^3 := by positivity
  have u₂ : 0 ≤ τ*T.a^2/R := by positivity
  have u₃ : 0 ≤ τ^2*R^2 := by positivity
  have x₁ : C₁*|Real.log τ|^8*(T.a^2*R+T.a^4/R^3) ≤ C₁*|Real.log τ|^9*(T.a^2*R+T.a^4/R^3) := by gcongr
  have x₂ : C₁*|Real.log τ|^8*(δ*T.a^2/R) = C₁*D*|Real.log τ|^9*(τ*T.a^2/R) := by unfold δ; ring
  have x₃ : C₂*(A*(τ*|Real.log τ|)^2)*R^2 ≤ C₂*A*|Real.log τ|^9*(τ^2*R^2) := by
    calc C₂*(A*(τ*|Real.log τ|)^2)*R^2 = C₂*A*|Real.log τ|^2*(τ^2*R^2) := by ring
      _ ≤ _ := by gcongr
  have y₁ : 0 ≤ |Real.log τ|^9*(T.a^2*R+T.a^4/R^3) := by positivity
  have y₂ : 0 ≤ |Real.log τ|^9*(τ*T.a^2/R) := by positivity
  have y₃ : 0 ≤ |Real.log τ|^9*(τ^2*R^2) := by positivity
  have z₁ : 0 ≤ (C₁*D+2*(C₂*A))*(|Real.log τ|^9*(T.a^2*R+T.a^4/R^3)) := by positivity
  have z₂ : 0 ≤ (C₁+2*(C₂*A))*(|Real.log τ|^9*(τ*T.a^2/R)) := by positivity
  have z₃ : 0 ≤ (C₁*(1+D))*(|Real.log τ|^9*(τ^2*R^2)) := by positivity
  have z₄ : 0 ≤ C₃*(|Real.log τ|^9*(T.a^2*R+T.a^4/R^3)+|Real.log τ|^9*(τ*T.a^2/R)+|Real.log τ|^9*(τ^2*R^2)) := by positivity
  linarith

theorem stackFactor_log (n : ℕ → ℕ) (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ τ : ℝ, 0 < τ → 1 ≤ |Real.log τ| →
    stackFactor n m τ ≤ A*(τ*|Real.log τ|) := by
  have hN := stackSize_pos n m
  let P := 1/|2*criticality (4/5)|+1+modeConstant
  have hP : 0 < P := by
    have := modeConstant_nonneg
    unfold P
    positivity
  refine ⟨88*((m+2 : ℕ) : ℝ)+2*(stackSize n m*Real.exp 1)*P,by positivity,fun τ h₀ h₁ => ?_⟩
  have b : stackPoleBound τ ≤ P*|Real.log τ| := by
    have := modeConstant_nonneg
    have q : 0 ≤ 1/|2*criticality (4/5)| := by positivity
    unfold stackPoleBound P
    nlinarith
  unfold stackFactor
  calc _ = 88*((m+2 : ℕ) : ℝ)*(τ*|Real.log τ|)+2*(stackSize n m*Real.exp 1)*τ*stackPoleBound τ := by ring
    _ ≤ 88*((m+2 : ℕ) : ℝ)*(τ*|Real.log τ|)+2*(stackSize n m*Real.exp 1)*τ*(P*|Real.log τ|) := by gcongr
    _ = _ := by ring

/-- **lem:flux for the stackings**, at every half centre, uniformly in the data; the bridges are the ones of
`stacking_surface_auxiliary`. -/
theorem stacking_cap_fluxes (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ β : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (y : StackingNormalizedHeightInput n m),
      ‖y.2.2‖ < C → stackingPhaseMetricSeparated n m v y.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| y →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
        (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ),
        let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
          (stackGap W (m+2) a s α i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
          stackMiddleGraph W (m+2) r₀ a s α (o i j) (p i j) i j (E i j) ∧
            halfInnerData A r₀ τ (s i j) (stackGapSlope (m+2) a s α i j) β (E i j)
              (stackGap W (m+2) a s α i j)) →
        ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, ∀ R : ℝ, 2*ρ < R → R ≤ articleInitialErrorMatchingRadius τ →
          |halfCapFlux (rotationField (4/5)) (stackFrame (a i j) (o i j) (p i j)) (D i j) ρ R+
            2*Real.pi*s i j*stackGapSlope (m+2) a s α i j| ≤
            C₁*|Real.log τ|^9*(s i j^2*R+s i j^4/R^3+τ*s i j^2/R+τ^2*R^2) ∧
          halfStable (rotationField (4/5)) (stackFrame (a i j) (o i j) (p i j)) (D i j) ρ R (C₁*|Real.log τ|^2) := by
  obtain ⟨A₁,hA₁,slope⟩ := stack_slope_linear n m hd
  obtain ⟨A₂,hA₂,fac⟩ := stackFactor_log n m
  let A' := A+A₁+A₂
  have AA : A ≤ A' := by unfold A'; linarith
  obtain ⟨C₁,hC₁,main⟩ := stack_cap_flux (A := A') (by positivity) hr₀
  refine ⟨C₁,hC₁,?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [main,slope,self_mem_nhdsWithin,h.eventually_lt_const (show 0 < min (d/3) (Real.exp (-1)) by positivity),
    h.eventually_lt_const zero_lt_one,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)]
    with τ main slope ht t1 t2 hlog v y hY sep data α a s u o p ρ E O D V i hi j R hR₁ hR₂
  have τ0 : 0 < τ := ht
  have hY' : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have ℓ1 : 1 ≤ |Real.log τ| := by
    have := Real.log_lt_log τ0 (t1.trans_le (min_le_right _ _))
    rw [Real.log_exp] at this
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨⟨_,_,_,_,_,_,neu⟩,⟨k,t,mg⟩,ha,ha₁,ha₂,hc,hv,-⟩ := V i hi j
  have hi' := Finset.mem_Ioo.mp hi
  have b₁ := ((stack_middle_bound hq hq1 τ0 t2 hY' sep (by linarith [t1.trans_le (min_le_left _ _)]) data) i hi' j).1
  have b₂ := slope v q y hq hq1 hY' sep data i hi' j
  have b₃ := b₁.trans (fac τ τ0 ℓ1)
  have b₄ : A₁*τ ≤ A₁*(τ*|Real.log τ|) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right τ0.le ℓ1) hA₁.le
  have x0 : 0 ≤ τ*|Real.log τ| := by positivity
  have mono (β' : ℝ) (h : BridgeTail.MiddleGraph true β' A r₀ k t (A*(τ*|Real.log τ|)^2) (uncurry (E i j))) :
      BridgeTail.MiddleGraph true β' A' r₀ k t (A'*(τ*|Real.log τ|)^2) (uncurry (E i j)) := by
    have e : A*(τ*|Real.log τ|)^2 ≤ A'*(τ*|Real.log τ|)^2 := mul_le_mul_of_nonneg_right AA (sq_nonneg _)
    refine ⟨h.smooth,h.mem,h.norm.trans AA,h.value,h.slope,h.hessian,h.center.trans e,fun R h₀ h₁ x hx => ?_⟩
    have e' := mul_le_mul_of_nonneg_right e (sq_nonneg R)
    obtain ⟨u₁,u₂⟩ := h.defect R h₀ h₁ x hx
    exact ⟨u₁.trans e',fun y hy => (u₂ y hy).trans (mul_le_mul_of_nonneg_right e' (Real.rpow_nonneg (by positivity) _))⟩
  refine main (a i j) (o i j) (p i j) (D i j) (stackGap W (m+2) a s α i j) β rfl ?_ ⟨k,t,mono β (mg β hβ hβ1)⟩ neu ha
    (ha₁.trans (mul_le_mul_of_nonneg_right AA ha.le)) (ha₂.trans (mul_le_mul_of_nonneg_right AA τ0.le))
    (hc.trans (mul_le_mul_of_nonneg_right AA ha.le)) (halfGapEstimate_mono AA ha hv) R hR₁ hR₂
  change _ ≤ (A+A₁+A₂)*(τ*|Real.log τ|)
  have : 0 ≤ A*(τ*|Real.log τ|) := by positivity
  have := add_le_add b₃ (b₂.trans b₄)
  linarith

end SteklovLean.Realization.Flux
