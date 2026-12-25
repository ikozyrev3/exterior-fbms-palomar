module

public import SteklovLean.Realization.Flux.EdgeAngle

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The hypotheses of the core pairing on the constructed doublings and stackings

* `omega_near`: `|Ω(X)-1| ≤ ‖X‖-1` for `1 ≤ ‖X‖ ≤ 2`, and `Ω = 1` for `‖X‖ ≥ 3`;
* `half_core_exterior`: the core of a valid half bridge lies outside the open unit ball;
* `rotation_axis`: the axis of the rotation field in the frame of a half centre;
* `doubling_full_placement`, `doubling_half_placement`, `stacking_half_placement`: closeness to the catenoid, exterior
  position, `|Ω-1| ≤ Cτ` and the Neumann condition of the middle graph on the cores `|σ| ≤ S`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.ForceBallField
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "cross" => articleAmbientCross

theorem omega_near {X : E3} (h₁ : 1 ≤ ‖X‖) (h₂ : ‖X‖ ≤ 2) : |Ω X-1| ≤ ‖X‖-1 := by
  have h0 : 0 < ‖X‖ := by linarith
  rw [articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior h₁,
    articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two h0 h₂,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h₁))]
  have : ‖X‖*‖X‖⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  nlinarith [inv_pos.mpr h0,sq_nonneg (‖X‖-1),mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (inv_le_one_of_one_le₀ h₁))]

theorem omega_far {X : E3} (h : 3 ≤ ‖X‖) : Ω X = 1 := by
  rw [articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior (by linarith),
    articleSectionTwoAuxiliaryOmegaProfile_eq_one_of_three_le h]

/-- The parameter bounds of a valid half bridge. -/
def halfSmall (χ : ℝ → ℝ) (a k c : ℝ) : Prop :=
  (ContDiff ℝ ∞ χ ∧ (∀ x, χ (-x) = χ x) ∧ tsupport χ ⊆ Ioo (-1) 1 ∧ (∀ x, 0 ≤ χ x) ∧ 0 < forceMass χ) ∧
    0 < a ∧ a*(14+3*|k|/4) ≤ 1/4 ∧ |c| ≤ 1/24

theorem half_core_exterior {χ : ℝ → ℝ} {a k c S : ℝ} {B : Plane → ℝ} (h : halfSmall χ a k c) (hS : a*Real.cosh S ≤ 1/2)
    {y : Plane} (hy : y ∈ coreStrip true S) : 1 ≤ ‖forcedBridge true χ a k 0 c B y‖ := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,d1,d2,d3⟩ := h
  have hφ : |y.2| ≤ Real.pi/2 := by
    have : y.2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := hy.2
    exact abs_le.mpr this
  have S0 : 0 ≤ S := by linarith [hy.1.1,hy.1.2]
  have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 y.1 hφ)
  have ch : a*Real.cosh y.1 ≤ 1/2 := le_trans (mul_le_mul_of_nonneg_left
    (by rw [Real.cosh_le_cosh,abs_of_nonneg S0]; exact abs_le.mpr hy.1) d1.le) hS
  have ch1 : a*1 ≤ a*Real.cosh y.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
  let Y := forcedHalf χ a k c (curry B) y.1 y.2
  have Y0 : Y.ofLp 0 = Real.cos y.2*forcedFactor χ a k c y.1 y.2 := forced_first χ a k c (curry B) y.1 y.2
  have cn : 0 ≤ Real.cos y.2 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hφ).1 (abs_le.mp hφ).2
  have f0 : 0 ≤ forcedFactor χ a k c y.1 y.2 := by linarith [dev.1]
  have pos : 0 ≤ Y.ofLp 0 := by rw [Y0]; positivity
  have lt : Y.ofLp 0 < 1 := by
    rw [Y0]
    nlinarith [Real.cos_le_one y.2,dev.2]
  have den : 0 < sphereChartDenom Y := by
    unfold sphereChartDenom
    nlinarith [sq_nonneg ‖Y‖]
  have hn := sphereChart_norm_sq_sub_one Y den.ne'
  have : 0 ≤ ‖sphereChart Y‖^2-1 := by rw [hn]; positivity
  change 1 ≤ ‖sphereChart Y‖
  nlinarith [norm_nonneg (sphereChart Y)]

/-- Weight of a placed half core. -/
theorem half_core_weight {χ : ℝ → ℝ} {a k c S δ : ℝ} {B : Plane → ℝ} (near : coreNear true χ a k 0 c S δ B) (hδ : δ ≤ 1)
    (ext : ∀ y ∈ coreStrip true S, 1 ≤ ‖forcedBridge true χ a k 0 c B y‖) (L : E3 ≃ₗᵢ[ℝ] E3) :
    ∀ y ∈ coreStrip true S, 1 ≤ ‖0+L (forcedBridge true χ a k 0 c B y)‖ ∧
      |Ω (0+L (forcedBridge true χ a k 0 c B y))-1| ≤ δ := by
  intro y hy
  have h := (near y (coreStrip_bounds hy).1 (coreStrip_bounds hy).2).2.2.1
  have e1 : ‖BridgeTail.bridgeCentre true‖ = 1 := by simp [BridgeTail.bridgeCentre,sphereChartXAxis]
  have n : ‖0+L (forcedBridge true χ a k 0 c B y)‖ = ‖forcedBridge true χ a k 0 c B y‖ := by rw [zero_add,L.norm_map]
  have up : ‖forcedBridge true χ a k 0 c B y‖ ≤ 1+δ := by
    have := norm_le_norm_add_norm_sub' (forcedBridge true χ a k 0 c B y) (BridgeTail.bridgeCentre true)
    linarith
  have lo := ext y hy
  refine ⟨by rw [n]; exact lo,(omega_near (by rw [n]; exact lo) (by rw [n]; linarith)).trans (by rw [n]; linarith)⟩

/-- **The axis of the rotation field** in the frame of a half centre: `ω × e₁ = e₂`. -/
theorem rotation_axis {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1) :
    ‖vec3 (Real.sqrt (1-c^2)/c) 0 1‖ ≤ 8 ∧ cross (vec3 (Real.sqrt (1-c^2)/c) 0 1) sphereChartXAxis = axis 1 := by
  constructor
  · have s : Real.sqrt (1-c^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have q : Real.sqrt (1-c^2)/c ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have q0 : 0 ≤ Real.sqrt (1-c^2)/c := by positivity
    have e : ‖vec3 (Real.sqrt (1-c^2)/c) 0 1‖^2 = (Real.sqrt (1-c^2)/c)^2+1 := by
      rw [← real_inner_self_eq_norm_sq,inner_eq]; simp; ring
    nlinarith [norm_nonneg (vec3 (Real.sqrt (1-c^2)/c) 0 1)]
  · rw [cross_eq]
    unfold axis
    rw [ite_eq_right (by decide)]
    ext i
    fin_cases i <;> simp [vec3,sphereChartXAxis,PiLp.single_apply]

theorem centre_norm {c : ℝ} {U V : Type} [Fintype U] [Fintype V] (A : FiniteDoublingData c U V) (i : U) :
    annulusRadius c (A.fullPole i).val.1 ≤ ‖centrePoint A (.inl i)‖ := by
  let q := (A.fullPole i).val
  let w : ℂ := (AddCircle.homeomorphCircle' q.2 : ℂ)
  have hw : w.re^2+w.im^2 = 1 := by
    have h : ‖w‖ = 1 := Circle.norm_coe _
    have := Complex.sq_norm w
    rw [h,Complex.normSq_apply] at this
    linarith
  have e : ‖centrePoint A (.inl i)‖^2 = (annulusRadius c q.1*w.re)^2+(annulusRadius c q.1*w.im)^2+(annulusHeight c q.1)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [centrePoint,seamPole,annulusCylinderPosition,q,w,mul_pow]
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [e]
  nlinarith [sq_nonneg (annulusHeight c q.1),congrArg (fun t => (annulusRadius c q.1)^2*t) hw]

/-- **Full centres of the doublings.** Here `Ω = 1` on the cores. -/
theorem doubling_full_placement (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) {α K S : ℝ} (ha : 0 < α)
    (ha1 : α < 1) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K i B gap →
        let a := τ*A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
        let b₁ := a/l*finiteDoublingFullRadialForce d A i
        let b₂ := a/l*finiteDoublingFullAngularForce d A i
        coreNear false χ a k b₁ b₂ S (C*τ) B ∧
        ∀ (L : E3 ≃ₗᵢ[ℝ] E3), ∀ y ∈ coreStrip false S,
          3 ≤ ‖centrePoint A (.inl i)+L (forcedBridge false χ a k b₁ b₂ B y)‖ ∧
          Ω (centrePoint A (.inl i)+L (forcedBridge false χ a k b₁ b₂ B y)) = 1 := by
  obtain ⟨C,hC,core⟩ := doubling_core_near γ b hc (K := K) (L := 1) ha ha1 hS
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨C,hC,?_⟩
  filter_upwards [core,win,matched_centres γ b,small_inverse_radius (show (0:ℝ) < 1/4 by norm_num),high_centres one_pos,
    waist_eventually gp (Iio_mem_nhds (show (0:ℝ) < 1/C by positivity) |> mem_nhdsWithin_of_mem_nhds)]
    with d core win cen inv high small F hF z hz u A τ i B gap hdata a l k b₁ b₂
  have near := (core F hF z hz).1 i B gap hdata
  refine ⟨near,fun L y hy => ?_⟩
  have ct := cen F hF z hz i
  have l1 : 1 ≤ l := (high _ ct).2.2
  have l4 : 4 ≤ l := by
    have h : l⁻¹ < 1/4 := inv _ ct
    have : l*l⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    nlinarith
  have hτ : C*τ ≤ 1 := by
    have h : τ < 1/C := small _ (win F hF z hz).1
    rw [lt_div_iff₀ hC] at h
    linarith
  have n := (near y (coreStrip_bounds hy).1 (coreStrip_bounds hy).2).2.2.1
  simp only [BridgeTail.bridgeCentre,Bool.false_eq_true,ite_false,sub_zero] at n
  have low : 3 ≤ ‖centrePoint A (.inl i)+L (forcedBridge false χ a k b₁ b₂ B y)‖ := by
    have h := norm_sub_le_norm_add (centrePoint A (.inl i)) (L (forcedBridge false χ a k b₁ b₂ B y))
    rw [L.norm_map] at h
    linarith [centre_norm A i]
  exact ⟨low,omega_far low⟩


/-- **Half centres of the stackings.** `r₀` is the radius on which the middle graph satisfies the Neumann condition. -/
theorem stacking_half_placement {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) {β A r r₀ S : ℝ} (hA : 0 < A) (hr : 0 < r) (hr₀ : 0 < r₀)
    (hβ : 0 < β) (hβ1 : β < 1) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
      halfInnerData A r τ a c β B v → ∀ outer : ℝ → Plane → ℝ,
      let D := halfBridgeOf χ a c B v outer
      halfSmall D.χ D.a D.k D.c →
      (∀ t, |t| < r₀ → DifferentiableAt ℝ (uncurry B) (0,t) ∧ fderiv ℝ (uncurry B) (0,t) (1,0) = 0) →
      coreNear true D.χ D.a D.k 0 D.c S (C*τ) (uncurry D.B) ∧ middleNeumann (uncurry D.B) (D.a*Real.cosh S) ∧
      ∀ (L : E3 ≃ₗᵢ[ℝ] E3), ∀ y ∈ coreStrip true S,
        1 ≤ ‖0+L (forcedBridge true D.χ D.a D.k 0 D.c (uncurry D.B) y)‖ ∧
        |Ω (0+L (forcedBridge true D.χ D.a D.k 0 D.c (uncurry D.B) y))-1| ≤ C*τ := by
  obtain ⟨C,hC,core⟩ := stacking_core_near hc (A := A) hr hβ hβ1 hS
  let T := A*Real.cosh S
  have hT : 0 < T := mul_pos hA (Real.cosh_pos _)
  refine ⟨C,hC,?_⟩
  filter_upwards [core,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < min (1/C) (min (1/(2*T)) (r₀/T)) by positivity))]
    with τ core ht sm a c B v hdata outer D hsm neu
  change 0 < τ at ht
  obtain ⟨s₁,s₂⟩ := lt_min_iff.mp (show τ < _ from sm)
  obtain ⟨s₂,s₃⟩ := lt_min_iff.mp s₂
  rw [lt_div_iff₀ (by positivity)] at s₁ s₂ s₃
  have near := core a c B v hdata outer
  have aT : D.a*Real.cosh S ≤ T*τ := by
    have h : a ≤ A*τ := hdata.2.2.2.1
    calc a*Real.cosh S ≤ A*τ*Real.cosh S := mul_le_mul_of_nonneg_right h (Real.cosh_pos _).le
      _ = T*τ := by unfold T; ring
  have ext : ∀ y ∈ coreStrip true S, 1 ≤ ‖forcedBridge true D.χ D.a D.k 0 D.c (uncurry D.B) y‖ :=
    fun y hy => half_core_exterior hsm (by linarith) hy
  exact ⟨near,fun t ht' => neu t (by linarith),fun L y hy => half_core_weight near (by linarith) ext L y hy⟩

end SteklovLean.Realization.Flux
