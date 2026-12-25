module

public import SteklovLean.Realization.Finite.FullGraphChart
public import SteklovLean.Realization.Finite.ScaledSurfaceChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Graphs as charts of bounded geometry

A graph with `|Df| ≤ 1` and `R|D²f| ≤ 1`, in the parameter `z ↦ y+Rz`, is a chart of bounded geometry at the scale `R`
(`flat_chartScale`). A map of space with bounded jets preserves bounded geometry at scales at most one
(`chartScale.comp`); with the sphere chart this gives the graphs of the half bridges (`graph_chartScale`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
open BridgeScale InitialError StackOuter
local notation "Plane" => ℝ × ℝ

/-- Composition with a map of space: at scales at most one the constant only depends on its jets. -/
theorem chartScale.comp {Φ : Plane → ExteriorAmbient} {Θ : ExteriorAmbient → ExteriorAmbient} {y : Plane} {R C A : ℝ}
    (h : chartScale Φ y R C) (hR : 0 < R) (hR1 : R ≤ 1) (hC : 0 < C) (hA : 0 < A) (hΘ : ContDiffAt ℝ 2 Θ (Φ y))
    (low : ∀ v, ‖v‖/A ≤ ‖fderiv ℝ Θ (Φ y) v‖) (up : ∀ v, ‖fderiv ℝ Θ (Φ y) v‖ ≤ A*‖v‖)
    (two : ∀ v w, ‖fderiv ℝ (fderiv ℝ Θ) (Φ y) v w‖ ≤ A*(‖v‖*‖w‖)) :
    chartScale (fun z => Θ (Φ z)) y R (A*C*(1+C)) := by
  have dΦ {z : Plane} (hz : ContDiffAt ℝ 2 Φ z) : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    (hz.differentiableAt (by norm_num)).hasFDerivAt
  have e₁ : fderiv ℝ (fun z => Θ (Φ z)) =ᶠ[𝓝 y] fun z => (fderiv ℝ Θ (Φ z)).comp (fderiv ℝ Φ z) := by
    filter_upwards [h.smooth.eventually (by simp),h.smooth.continuousAt.eventually (hΘ.eventually (by simp))] with z hz hz'
    exact ((hz'.differentiableAt (by norm_num)).hasFDerivAt.comp z (dΦ hz)).fderiv
  have d₁ : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) y) y :=
    ((h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have d₂ : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (Φ y)) (Φ y) :=
    ((hΘ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have e₂ (v w : Plane) : fderiv ℝ (fderiv ℝ (fun z => Θ (Φ z))) y v w =
      fderiv ℝ Θ (Φ y) (fderiv ℝ (fderiv ℝ Φ) y v w)+
        fderiv ℝ (fderiv ℝ Θ) (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w) := by
    have k : fderiv ℝ (fun z => (fderiv ℝ Θ (Φ z)).comp (fderiv ℝ Φ z)) y = _ :=
      ((d₂.comp y (dΦ h.smooth)).clm_comp d₁).fderiv
    rw [e₁.fderiv_eq,k]
    simp [ContinuousLinearMap.compL_apply]
  have n₁ (v : Plane) : fderiv ℝ (fun z => Θ (Φ z)) y v = fderiv ℝ Θ (Φ y) (fderiv ℝ Φ y v) := by
    rw [e₁.self_of_nhds]; rfl
  refine ⟨hΘ.comp y h.smooth,fun v => ?_,fun v => ?_,fun v w => ?_⟩
  · rw [n₁]
    refine le_trans ?_ (low _)
    rw [le_div_iff₀ hA]
    refine le_trans ?_ (h.lower v)
    have : R/(A*C*(1+C))*A ≤ R/C := by
      rw [show R/(A*C*(1+C))*A = R/C/(1+C) by field_simp]
      exact div_le_self (by positivity) (by linarith)
    calc _ = R/(A*C*(1+C))*A*‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (norm_nonneg v)
  · rw [n₁]
    refine (up _).trans ((mul_le_mul_of_nonneg_left (h.upper v) hA.le).trans ?_)
    have : 0 ≤ A*C*C*(R*‖v‖) := by positivity
    linarith [show A*C*(1+C)*R*‖v‖ = A*(C*R*‖v‖)+A*C*C*(R*‖v‖) by ring]
  · rw [e₂]
    have h₁ := (up _).trans (mul_le_mul_of_nonneg_left (h.second v w) hA.le)
    have h₂ := (two (fderiv ℝ Φ y v) (fderiv ℝ Φ y w)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (h.upper v) (h.upper w) (norm_nonneg _) (by positivity)) hA.le)
    have h₃ : A*C*C*(‖v‖*‖w‖)*R*R ≤ A*C*C*(‖v‖*‖w‖)*R*1 := mul_le_mul_of_nonneg_left hR1 (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    linarith [show A*(C*R*‖v‖*(C*R*‖w‖)) = A*C*C*(‖v‖*‖w‖)*R*R by ring,
      show A*C*(1+C)*R*(‖v‖*‖w‖) = A*(C*R*(‖v‖*‖w‖))+A*C*C*(‖v‖*‖w‖)*R*1 by ring]

/-- The point of space over a point of the plane, as a linear map, and the vertical direction. -/
def liftPlane : Plane →L[ℝ] ExteriorAmbient :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

theorem flatMap_lift (f : ℂ → ℝ) (y : Plane) :
    flatMap f y = liftPlane y+f (planeC y) • (EuclideanSpace.single 2 1 : ExteriorAmbient) := by
  ext i
  fin_cases i <;> simp [flatMap,horizontalEndGraphPoint,liftPlane,planeC_apply]

theorem planeC_le (v : Plane) : ‖planeC v‖ ≤ 2*‖v‖ := by
  have h := Complex.norm_le_abs_re_add_abs_im (planeC v)
  have h₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h₂ : |v.2| ≤ ‖v‖ := norm_snd_le v
  change ‖planeC v‖ ≤ |v.1|+|v.2| at h
  linarith

/-- **A graph with `|Df| ≤ 1` and `R|D²f| ≤ K`** has bounded geometry at the scale `R`. -/
theorem flat_chartScale {f : ℂ → ℝ} {y : Plane} {R K : ℝ} (hR : 0 < R) (hK : 1 ≤ K) (hf : ContDiffAt ℝ 2 f (planeC y))
    (h₁ : ‖fderiv ℝ f (planeC y)‖ ≤ 1) (h₂ : R*‖fderiv ℝ (fderiv ℝ f) (planeC y)‖ ≤ K) :
    chartScale (fun z : Plane => flatMap f (y+R • z)) 0 R (4*K) := by
  let e : ExteriorAmbient := EuclideanSpace.single 2 1
  have e1 : ‖e‖ = 1 := by simp [e]
  let P : Plane →L[ℝ] ℂ := R • (planeC : Plane →L[ℝ] ℂ)
  let q : Plane → ℂ := fun z => planeC (y+R • z)
  have q0 : q 0 = planeC y := by simp [q]
  have dq (z : Plane) : HasFDerivAt q P z := by
    have : q = fun z => planeC y+P z := by funext z; simp [q,P]
    rw [this]; exact P.hasFDerivAt.const_add _
  have sq : ContDiff ℝ 2 q := planeC.contDiff.comp (contDiff_const.add (contDiff_const_smul R))
  have hf' : ContDiffAt ℝ 2 f (q 0) := by rwa [q0]
  have eΦ : (fun z : Plane => flatMap f (y+R • z)) = fun z => (liftPlane y+(R • liftPlane) z)+f (q z) • e := by
    funext z
    rw [flatMap_lift,map_add,map_smul]; rfl
  have near : ∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ 2 f (q z) :=
    sq.continuous.continuousAt.eventually (hf'.eventually (by simp))
  have e₁ : fderiv ℝ (fun z : Plane => flatMap f (y+R • z)) =ᶠ[𝓝 0]
      fun z => R • liftPlane+((fderiv ℝ f (q z)).comp P).smulRight e := by
    filter_upwards [near] with z hz
    rw [eΦ]
    exact (((R • liftPlane).hasFDerivAt.const_add _).add
      (((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (dq z)).smul_const e)).fderiv
  have n₁ (v : Plane) : fderiv ℝ (fun z : Plane => flatMap f (y+R • z)) 0 v =
      R • liftPlane v+fderiv ℝ f (planeC y) (P v) • e := by
    rw [e₁.self_of_nhds]
    change R • liftPlane v+fderiv ℝ f (q 0) (P v) • e = _
    rw [q0]
  have d₂ : HasFDerivAt (fun z => fderiv ℝ f (q z)) ((fderiv ℝ (fderiv ℝ f) (planeC y)).comp P) 0 := by
    have := ((hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp 0 (dq 0)
    rwa [q0] at this
  have n₂ (v w : Plane) : fderiv ℝ (fderiv ℝ (fun z : Plane => flatMap f (y+R • z))) 0 v w =
      fderiv ℝ (fderiv ℝ f) (planeC y) (P v) (P w) • e := by
    have a : HasFDerivAt (fun z => fderiv ℝ (fun z : Plane => flatMap f (y+R • z)) z w)
        ((((fderiv ℝ (fderiv ℝ f) (planeC y)).comp P).flip (P w)).smulRight e) 0 := by
      have k : HasFDerivAt (fun z => fderiv ℝ f (q z) (P w)) (((fderiv ℝ (fderiv ℝ f) (planeC y)).comp P).flip (P w)) 0 := by
        refine (d₂.clm_apply (hasFDerivAt_const (P w) 0)).congr_fderiv ?_
        ext v <;> simp
      refine ((k.smul_const e).const_add (R • liftPlane w)).congr_of_eventuallyEq ?_
      filter_upwards [e₁] with z hz
      rw [hz]; rfl
    have s : ContDiffAt ℝ 2 (fun z : Plane => flatMap f (y+R • z)) 0 := by
      rw [eΦ]
      exact (contDiffAt_const.add (R • liftPlane).contDiff.contDiffAt).add
        ((hf'.comp (0 : Plane) sq.contDiffAt).smul contDiffAt_const)
    have b := ((s.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const w (0 : Plane))
    have := congrArg (fun T : Plane →L[ℝ] ExteriorAmbient => T v) (b.unique a)
    simpa using this
  have nP (v : Plane) : ‖P v‖ ≤ 2*R*‖v‖ := by
    change ‖R • planeC v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    linarith [mul_le_mul_of_nonneg_left (planeC_le v) hR.le]
  refine ⟨?_,fun v => ?_,fun v => ?_,fun v w => ?_⟩
  · rw [eΦ]
    exact (contDiffAt_const.add (R • liftPlane).contDiff.contDiffAt).add
      ((hf'.comp (0 : Plane) sq.contDiffAt).smul contDiffAt_const)
  · rw [n₁]
    have c0 := PiLp.norm_apply_le (R • liftPlane v+fderiv ℝ f (planeC y) (P v) • e) (0 : Fin 3)
    have c1 := PiLp.norm_apply_le (R • liftPlane v+fderiv ℝ f (planeC y) (P v) • e) (1 : Fin 3)
    have t0 : (R • liftPlane v+fderiv ℝ f (planeC y) (P v) • e) 0 = R*v.1 := by simp [liftPlane,e]
    have t1 : (R • liftPlane v+fderiv ℝ f (planeC y) (P v) • e) 1 = R*v.2 := by simp [liftPlane,e]
    rw [t0,norm_mul,Real.norm_eq_abs R,abs_of_pos hR] at c0
    rw [t1,norm_mul,Real.norm_eq_abs R,abs_of_pos hR] at c1
    have : R*‖v‖ ≤ ‖R • liftPlane v+fderiv ℝ f (planeC y) (P v) • e‖ := by
      rcases max_choice ‖v.1‖ ‖v.2‖ with h | h <;> rw [Prod.norm_def,h] <;> assumption
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) this
    exact div_le_self hR.le (by linarith)
  · rw [n₁]
    have t₁ : ‖liftPlane v‖ ≤ 2*‖v‖ := by
      change ‖v.1 • (EuclideanSpace.single 0 1 : ExteriorAmbient)+v.2 • EuclideanSpace.single 1 1‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      have s₀ : ‖(EuclideanSpace.single 0 1 : ExteriorAmbient)‖ = 1 := by simp
      have s₁ : ‖(EuclideanSpace.single 1 1 : ExteriorAmbient)‖ = 1 := by simp
      rw [norm_smul,norm_smul,s₀,s₁,mul_one,mul_one]
      linarith [norm_fst_le v,norm_snd_le v]
    have t₂ : ‖fderiv ℝ f (planeC y) (P v)‖ ≤ 2*R*‖v‖ :=
      ((fderiv ℝ f (planeC y)).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans (nP v))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,e1,mul_one,Real.norm_eq_abs R,abs_of_pos hR]
    have t₃ := mul_le_mul_of_nonneg_right hK (mul_nonneg hR.le (norm_nonneg v))
    linarith [mul_le_mul_of_nonneg_left t₁ hR.le]
  · rw [n₂,norm_smul,e1,mul_one]
    refine ((fderiv ℝ (fderiv ℝ f) (planeC y)).le_opNorm₂ _ _).trans ?_
    have h₃ : ‖P v‖*‖P w‖ ≤ 2*R*‖v‖*(2*R*‖w‖) := mul_le_mul (nP v) (nP w) (norm_nonneg _) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (norm_nonneg (fderiv ℝ (fderiv ℝ f) (planeC y)))
    have h₅ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 4*R*(‖v‖*‖w‖) by positivity)
    rw [mul_assoc]
    linarith [show ‖fderiv ℝ (fderiv ℝ f) (planeC y)‖*(2*R*‖v‖*(2*R*‖w‖)) =
      R*‖fderiv ℝ (fderiv ℝ f) (planeC y)‖*(4*R*(‖v‖*‖w‖)) by ring]


/-- The jets of the sphere chart on the ball of radius `1/2`. -/
theorem sphereChart_jets : ∃ A : ℝ, 0 < A ∧ ∀ Y : ExteriorAmbient, ‖Y‖ ≤ 1/2 → ContDiffAt ℝ 2 sphereChart Y ∧
    (∀ v, ‖v‖/A ≤ ‖fderiv ℝ sphereChart Y v‖) ∧ (∀ v, ‖fderiv ℝ sphereChart Y v‖ ≤ A*‖v‖) ∧
      ∀ v w, ‖fderiv ℝ (fderiv ℝ sphereChart) Y v w‖ ≤ A*(‖v‖*‖w‖) := by
  have den {Y : ExteriorAmbient} (hY : ‖Y‖ ≤ 1/2) : 1/2 ≤ sphereChartDenom Y ∧ sphereChartDenom Y ≤ 2 := by
    have h : |Y.ofLp 0| ≤ ‖Y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y (0 : Fin 3)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have h₃ : ‖Y‖^2 ≤ (1/2)^2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
    unfold sphereChartDenom
    constructor <;> linarith [sq_nonneg ‖Y‖]
  have sm {Y : ExteriorAmbient} (hY : ‖Y‖ ≤ 1/2) : ContDiffAt ℝ ∞ sphereChart Y :=
    (sphereChart_contDiffAt_of_denom_ne Y (by linarith [(den hY).1] : (0:ℝ) < sphereChartDenom Y).ne').of_le (by simp)
  have co : ContinuousOn (fun Y => ‖fderiv ℝ (fderiv ℝ sphereChart) Y‖) (closedBall 0 (1/2)) := fun Y hY =>
    ((((sm (mem_closedBall_zero_iff.mp hY)).fderiv_right (m := ∞) (by simp)).continuousAt_fderiv
      (by simp)).norm).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ExteriorAmbient) (1/2)).bddAbove_image co
  refine ⟨max 2 B,by positivity,fun Y hY => ?_⟩
  obtain ⟨d₁,d₂⟩ := den hY
  have d0 : 0 < sphereChartDenom Y := by linarith
  have n (v : ExteriorAmbient) : ‖fderiv ℝ sphereChart Y v‖ = ‖v‖/sphereChartDenom Y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq,sphereChart_fderiv_inner Y v v d0.ne',real_inner_self_eq_norm_sq,div_pow]
  refine ⟨(sm hY).of_le (by simp),fun v => ?_,fun v => ?_,fun v w => ?_⟩
  · rw [n]
    exact div_le_div_of_nonneg_left (norm_nonneg v) d0 (d₂.trans (le_max_left _ _))
  · rw [n]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left 2 B) (norm_nonneg v))
    rw [div_le_iff₀ d0]
    nlinarith [norm_nonneg v]
  · refine ((fderiv ℝ (fderiv ℝ sphereChart) Y).le_opNorm₂ v w).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hB ⟨Y,mem_closedBall_zero_iff.mpr hY,rfl⟩).trans (le_max_right _ _)) (by positivity)


end SteklovLean.Realization.Finite.FreeBoundary
