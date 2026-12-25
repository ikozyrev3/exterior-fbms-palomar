module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.FlatGraphFluxNonzeroBase

@[expose] public section

/-!
# The flux of a pair of graphs through a full cut

`full_cap` is the main formula of lem:flux at a full centre, for a translation `k` of the tangent plane and a gradient `β` in
any direction, for traces on the circle of radius `R`. `full_perturb` is the last statement of lem:flux at a full centre.
-/

noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace
set_option autoImplicit false
namespace SteklovLean.Realization.Flux
open Steklov.Realization.Analytic
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "fluxF" => fullCentreVectorGraphFlux
local notation "quadF" => fullCentreVectorQuadraticFlux

/-- The angles of a full cut. -/
abbrev fullAngles : Set ℝ := Icc (-Real.pi) Real.pi

/-- The unit normal of the circle at the angle `θ`. -/
def circleNormal (θ : ℝ) : E2 := !₂[Real.cos θ,Real.sin θ]

theorem circleNormal_norm (θ : ℝ) : ‖circleNormal θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [circleNormal]

theorem circleNormal_continuous : Continuous circleNormal := by unfold circleNormal; fun_prop

theorem circle_inner (k : E2) (θ : ℝ) : ⟪k,circleNormal θ⟫ = k.ofLp 0*Real.cos θ+k.ofLp 1*Real.sin θ := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [circleNormal,mul_comm]

theorem circle_mean (k : E2) : ∫ θ in -Real.pi..Real.pi, ⟪k,circleNormal θ⟫ = 0 := by
  simp only [circle_inner]
  rw [intervalIntegral.integral_add ((Real.continuous_cos.const_mul _).intervalIntegrable _ _)
    ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_cos,integral_sin]
  simp

theorem full_uIcc : uIcc (-Real.pi) Real.pi = fullAngles := uIcc_of_le (by linarith [Real.pi_pos])

theorem full_integrable {k : E2} {u : ℝ → E2} (cu : ContinuousOn u fullAngles) :
    IntervalIntegrable (fun θ => fluxF (u θ) k (circleNormal θ)) volume (-Real.pi) Real.pi := by
  apply ContinuousOn.intervalIntegrable
  rw [full_uIcc]
  exact Continuous.comp_continuousOn (g := fun x : E2 × E2 => fluxF x.1 k x.2) (f := fun θ => (u θ,circleNormal θ))
    (continuous_fullCentreVectorGraphFlux k) (cu.prodMk circleNormal_continuous.continuousOn)

/-- **The cap flux at a full centre**, for traces on the cut. -/
theorem full_cap {R a Λ : ℝ} {β k : E2} {b v : ℝ → E2} (ha : 0 < a) (hR : 0 < R) (hR1 : R ≤ 1) (hΛ : 1 ≤ Λ)
    (hs : R^2 ≤ Λ*a) (hk : ‖k‖ ≤ 1) (hβ : ‖β‖ ≤ Λ*a) (cb : ContinuousOn b fullAngles) (cv : ContinuousOn v fullAngles)
    (hb : ∀ θ ∈ fullAngles, ‖b θ‖ ≤ Λ*R)
    (hv : ∀ θ ∈ fullAngles, ‖v θ-((a/R) • circleNormal θ+β)‖ ≤ Λ*a*R) :
    |R*(∫ θ in -Real.pi..Real.pi, (fluxF (b θ+v θ) k (circleNormal θ)+fluxF (b θ-v θ) k (circleNormal θ)-
      2*fluxF (b θ) k (circleNormal θ)))+4*Real.pi*a*⟪β,k⟫| ≤ 3000*Real.pi*Λ^6*(a^2*R+a^4/R^3) := by
  have p := Real.pi_pos
  have aR : 0 < a/R := div_pos ha hR
  have aaR : a ≤ a/R := by rw [le_div_iff₀ hR]; nlinarith
  have Λ0 : 0 < Λ := by linarith
  let S := fun θ => fluxF (b θ+v θ) k (circleNormal θ)+fluxF (b θ-v θ) k (circleNormal θ)-2*fluxF (b θ) k (circleNormal θ)
  let Z := fun θ => ((-(a/R)^2+‖β‖^2)*⟪k,circleNormal θ⟫-2*⟪β,k⟫*⟪β,circleNormal θ⟫ : ℝ)
  have iS : IntervalIntegrable S volume (-Real.pi) Real.pi :=
    ((full_integrable (cb.add cv)).add (full_integrable (cb.sub cv))).sub ((full_integrable cb).const_mul 2)
  have cn (k : E2) : Continuous fun θ => (⟪k,circleNormal θ⟫ : ℝ) := continuous_const.inner circleNormal_continuous
  have iZ : IntervalIntegrable Z volume (-Real.pi) Real.pi :=
    (((cn k).const_mul _).sub ((cn β).const_mul _)).intervalIntegrable _ _
  have zero : ∫ θ in -Real.pi..Real.pi, Z θ = 0 := by
    simp only [Z]
    rw [intervalIntegral.integral_sub (((cn k).const_mul _).intervalIntegrable _ _)
      (((cn β).const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,circle_mean,circle_mean]
    simp
  have point (θ) (hθ : θ ∈ fullAngles) : |S θ-Z θ-(-2*(a/R)*⟪β,k⟫)| ≤ 18*((Λ*R)^4+(3*Λ*(a/R))^4)+15*Λ^2*a^2 := by
    let w := (a/R) • circleNormal θ+β
    have nn := circleNormal_norm θ
    have t : Λ*a ≤ Λ*(a/R) := mul_le_mul_of_nonneg_left aaR Λ0.le
    have t' : a/R ≤ Λ*(a/R) := le_mul_of_one_le_left aR.le hΛ
    have w₁ : ‖w‖ ≤ 2*Λ*(a/R) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,nn,Real.norm_eq_abs,abs_of_pos aR]
      linarith
    have r := hv θ hθ
    have v₁ : ‖v θ‖ ≤ 3*Λ*(a/R) := by
      have := norm_add_le (v θ-w) w
      rw [sub_add_cancel] at this
      have : Λ*a*R ≤ Λ*a := by nlinarith [mul_pos Λ0 ha]
      linarith
    have h₁ := fullCentreVectorBaseCentralDifference_sub_quadratic_abs_le (b θ) (v θ) k (circleNormal θ) hk nn.le
    have h₂ := fullCentreVectorQuadraticFlux_perturb (v θ) w (v θ-w) k (circleNormal θ) (by abel) hk nn.le
    have e : quadF w k (circleNormal θ) = Z θ+-2*(a/R)*⟪β,k⟫ := by
      have n₁ : (⟪circleNormal θ,circleNormal θ⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq,nn]; norm_num
      have n₂ : ‖w‖^2 = (a/R)^2+2*(a/R)*⟪β,circleNormal θ⟫+‖β‖^2 := by
        rw [norm_add_sq_real,norm_smul,nn,Real.norm_eq_abs,abs_of_pos aR,inner_smul_left,real_inner_comm β]
        simp
        ring
      unfold fullCentreVectorQuadraticFlux fullCentreGraphFluxQuadraticTerm
      rw [n₂]
      simp only [w,Z,inner_add_left,inner_smul_left,n₁,real_inner_comm k (circleNormal θ)]
      simp
      ring
    have b₁ : 18*(‖b θ‖^4+‖v θ‖^4) ≤ 18*((Λ*R)^4+(3*Λ*(a/R))^4) := by have := hb θ hθ; gcongr
    have b₂ : 3*‖v θ-w‖*(‖v θ‖+‖w‖) ≤ 15*Λ^2*a^2 := by
      calc _ ≤ 3*(Λ*a*R)*(3*Λ*(a/R)+2*Λ*(a/R)) := by gcongr
        _ = _ := by field_simp; ring
    rw [e] at h₂
    change |S θ-_| ≤ _ at h₁
    rw [abs_le] at *
    constructor <;> linarith
  have total : (∫ θ in -Real.pi..Real.pi, S θ)+4*Real.pi*(a/R)*⟪β,k⟫ =
      ∫ θ in -Real.pi..Real.pi, (S θ-Z θ-(-2*(a/R)*⟪β,k⟫)) := by
    rw [intervalIntegral.integral_sub (iS.sub iZ) (by simp),intervalIntegral.integral_sub iS iZ,zero,
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  have e : R*(∫ θ in -Real.pi..Real.pi, S θ)+4*Real.pi*a*⟪β,k⟫ =
      R*((∫ θ in -Real.pi..Real.pi, S θ)+4*Real.pi*(a/R)*⟪β,k⟫) := by
    field_simp
  change |R*(∫ θ in -Real.pi..Real.pi, S θ)+_| ≤ _
  rw [e,abs_mul,abs_of_pos hR,total]
  have := norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi) (f := fun θ => S θ-Z θ-(-2*(a/R)*⟪β,k⟫))
    (C := 18*((Λ*R)^4+(3*Λ*(a/R))^4)+15*Λ^2*a^2) fun θ h => by
      rw [uIoc_of_le (by linarith)] at h
      exact point θ ⟨h.1.le,h.2⟩
  rw [Real.norm_eq_abs,show Real.pi-(-Real.pi) = 2*Real.pi by ring,abs_of_pos (by positivity : 0 < 2*Real.pi)] at this
  refine (mul_le_mul_of_nonneg_left this hR.le).trans ?_
  have E₁ : R*((18*((Λ*R)^4+(3*Λ*(a/R))^4)+15*Λ^2*a^2)*(2*Real.pi)) =
      Real.pi*(36*Λ^4*((R^2)^2*R)+2916*Λ^4*(a^4/R^3)+30*Λ^2*(a^2*R)) := by
    field_simp
    ring
  rw [E₁,show 3000*Real.pi*Λ^6*(a^2*R+a^4/R^3) = Real.pi*(3000*Λ^6*(a^2*R+a^4/R^3)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  have p₂ : Λ^2 ≤ Λ^6 := pow_le_pow_right₀ hΛ (by norm_num)
  have p₄ : Λ^4 ≤ Λ^6 := pow_le_pow_right₀ hΛ (by norm_num)
  have q₁ : 0 ≤ a^2*R := by positivity
  have q₂ : 0 ≤ a^4/R^3 := by positivity
  have r₁ : Λ^4*((R^2)^2*R) ≤ Λ^6*(a^2*R) := by
    calc _ ≤ Λ^4*((Λ*a)^2*R) := by gcongr
      _ = _ := by ring
  have r₂ := mul_le_mul_of_nonneg_right p₂ q₁
  have r₃ := mul_le_mul_of_nonneg_right p₄ q₂
  have z₁ : 0 ≤ Λ^6*(a^2*R) := by positivity
  have z₂ : 0 ≤ Λ^6*(a^4/R^3) := by positivity
  linarith

/-- **Perturbation of a trace at a full centre.** -/
theorem full_perturb {R ρ ε : ℝ} {k : E2} {u e : ℝ → E2} (hR : 0 < R) (hε : 0 ≤ ε) (hk : ‖k‖ ≤ 1)
    (cu : ContinuousOn u fullAngles) (cue : ContinuousOn (fun θ => u θ+e θ) fullAngles)
    (hu : ∀ θ ∈ fullAngles, ‖u θ‖ ≤ ρ ∧ ‖e θ‖ ≤ ε/R) :
    |R*(∫ θ in -Real.pi..Real.pi, fluxF (u θ+e θ) k (circleNormal θ))-
      R*(∫ θ in -Real.pi..Real.pi, fluxF (u θ) k (circleNormal θ))| ≤ 12*Real.pi*(ρ*ε+ε^2/R) := by
  have p := Real.pi_pos
  rw [← mul_sub,← intervalIntegral.integral_sub (full_integrable cue) (full_integrable cu),abs_mul,abs_of_pos hR]
  have := norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun θ => fluxF (u θ+e θ) k (circleNormal θ)-fluxF (u θ) k (circleNormal θ))
    (C := 3*(ε/R)*(2*ρ+ε/R)) fun θ h => by
      rw [uIoc_of_le (by linarith)] at h
      obtain ⟨h₁,h₂⟩ := hu θ ⟨h.1.le,h.2⟩
      have l := fullCentreVectorGraphFlux_sub_abs_le (u θ+e θ) (u θ) k (circleNormal θ) hk (circleNormal_norm θ).le
      rw [add_sub_cancel_left] at l
      refine l.trans ?_
      have := norm_add_le (u θ) (e θ)
      have q : 0 ≤ ε/R := by positivity
      calc _ ≤ 3*(ε/R)*(‖u θ+e θ‖+‖u θ‖) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.norm_eq_abs,show Real.pi-(-Real.pi) = 2*Real.pi by ring,abs_of_pos (by positivity : 0 < 2*Real.pi)] at this
  refine (mul_le_mul_of_nonneg_left this hR.le).trans ?_
  have e₁ : R*(3*(ε/R)*(2*ρ+ε/R)*(2*Real.pi)) = 6*Real.pi*(2*(ρ*ε)+ε^2/R) := by
    field_simp
    ring
  rw [e₁]
  have : 0 ≤ ε^2/R := by positivity
  nlinarith [mul_nonneg p.le this]

end SteklovLean.Realization.Flux
