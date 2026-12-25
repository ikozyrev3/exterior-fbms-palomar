module

public import SteklovLean.Realization.Finite.InteriorBoundaryQuadraticModes
public import SteklovLean.Realization.Finite.UniformGeometryGreenC1

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The actual exceptional first Green mode below a far interior source is
uniformly exponentially small on the lower half-unit strip. -/
theorem robinGreenLeftBranch_one_far_uniform_value {c s t : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1)
    (hs : Real.artanh c+1 ≤ s)
    (ht : t ∈ Icc (Real.artanh c) (Real.artanh c+1/2)) :
    |robinGreenLeftBranch c 1 s t| ≤
      (5/2+Real.exp (1/2))*Real.exp (-(s-Real.artanh c)) := by
  have hcpos : 0 < c := by linarith
  have ha : 0 ≤ Real.artanh c := Real.artanh_nonneg hcpos.le
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hci : c⁻¹ ≤ 2 := (inv_le_comm₀ hcpos (by norm_num : (0:ℝ) < 2)).2 (by linarith)
  have hci0 : 0 ≤ c⁻¹ := (inv_pos.mpr hcpos).le
  have hA : |t-Real.artanh c+c⁻¹| ≤ 5/2 := by
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t-Real.artanh c+c⁻¹)]
    linarith [ht.2]
  have hsech : |radialSech t| ≤ 1 := by
    rw [abs_of_nonneg (radialSech_le_one_of_nonneg ht0).1]
    exact (radialSech_le_one_of_nonneg ht0).2
  have hsinh : |Real.sinh t| ≤ Real.exp t := by
    have hn := (sinh_le_cosh_of_nonneg ht0).1
    rw [abs_of_nonneg hn,Real.sinh_eq]
    nlinarith [Real.exp_pos (-t),Real.exp_pos t]
  have hfirst : |(t-Real.artanh c+c⁻¹)*radialSech t + Real.sinh t| ≤ 5/2+Real.exp t := by
    have h := abs_add_le ((t-Real.artanh c+c⁻¹)*radialSech t) (Real.sinh t)
    rw [abs_mul] at h
    have hh := mul_le_mul hA hsech (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5/2)
    nlinarith
  have hS := radialSech_exp_bound s
  have hsmall : Real.exp (-s) ≤ Real.exp (-(s-Real.artanh c)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hratio : Real.exp t * Real.exp (-s) ≤
      Real.exp (1/2)*Real.exp (-(s-Real.artanh c)) := by
    rw [← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [ht.2])
  rw [robinGreenLeftBranch_one_explicit hcpos hc1,abs_div,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hprod := mul_le_mul hfirst hS (abs_nonneg _) (by positivity : 0 ≤ 5/2+Real.exp t)
  have hsmall' := mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ) ≤ 5/2)
  nlinarith

/-- The actual first Green mode has the uniform joint radial-angular
quadratic expansion, with exact Robin normal derivative and source decay. -/
theorem interiorBoundaryFirstMode_far_uniform_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ c s : ℝ, (1/2:ℝ) ≤ c → c < 1 → Real.artanh c+1 ≤ s →
      ∀ t φ ψ : ℝ, t ∈ Icc (Real.artanh c) (Real.artanh c+1/2) →
      |robinGreenLeftBranch c 1 s t*Real.cos φ-
        robinGreenLeftBranch c 1 s (Real.artanh c)*Real.cos ψ-
        c*robinGreenLeftBranch c 1 s (Real.artanh c)*Real.cos ψ*(t-Real.artanh c)+
        robinGreenLeftBranch c 1 s (Real.artanh c)*Real.sin ψ*(φ-ψ)| ≤
      C*Real.exp (-(s-Real.artanh c))*((t-Real.artanh c)^2+(φ-ψ)^2) := by
  let A := 5/2+Real.exp (1/2)
  refine ⟨12*A,by dsimp [A]; positivity,?_⟩
  intro c s hc hc1 hs t φ ψ ht
  let a := Real.artanh c
  let B := A*Real.exp (-(s-a))
  let F := robinGreenLeftBranch c 1 s
  let d := t-a
  let e := φ-ψ
  have hc0 : 0 < c := by linarith
  have hB : 0 ≤ B := by dsimp [B,A]; positivity
  have hd : 0 ≤ d := by dsimp [d,a]; exact sub_nonneg.mpr ht.1
  have hcabs : |c| ≤ 1 := by rw [abs_of_pos hc0]; linarith
  have hval (x : ℝ) (hx : x ∈ Icc a (a+1/2)) : |F x| ≤ B :=
    robinGreenLeftBranch_one_far_uniform_value hc hc1 hs hx
  have ha : a ∈ Icc a (a+1/2) := by constructor <;> linarith
  have hsecond (x : ℝ) (hx : x ∈ Icc a (a+1/2)) : |deriv (deriv F) x| ≤ 3*B := by
    have he : fourierJacobi (1:ℝ) F x = 0 := by
      simpa [F] using robinGreenLeftBranch_equation c 1 s x
    have h := fourierJacobi_second_deriv_bound (1:ℝ) he (hval x hx)
    norm_num at h ⊢
    exact h
  have hr := scalar_taylor_bound_of_second_deriv (robinGreenLeftBranch_contDiff c 1 s)
    (show 0 ≤ 3*B by positivity) hsecond ht
  have hRobin := robinGreenLeftBranch_robin hc0 hc1 1 (show a < s by dsimp [a]; linarith)
  dsimp only [radialRobin] at hRobin
  have hder : deriv F a = c*F a := by dsimp [F,a]; linarith
  rw [hder] at hr
  change |F t-F a-c*F a*d| ≤ 3*B*d^2 at hr
  have hbase := hval a ha
  have hcos := Real.abs_cos_sub_cos_le φ ψ
  have hTaylor := cosine_mode_first_taylor_quadratic 1 φ ψ
  simp only [one_mul,one_pow] at hTaylor
  change |Real.cos φ-Real.cos ψ+e*Real.sin ψ| ≤ e^2 at hTaylor
  let R := F t-F a-c*F a*d
  let Q := Real.cos φ-Real.cos ψ+e*Real.sin ψ
  have hR : |R*Real.cos φ| ≤ 3*B*d^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans hr
  have hQ : |F a*Q| ≤ B*e^2 := by
    rw [abs_mul]
    exact mul_le_mul hbase hTaylor (abs_nonneg _) hB
  have hcross : |c*F a*d*(Real.cos φ-Real.cos ψ)| ≤ B*d*|e| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hd]
    have hcf : |c| * |F a| ≤ B := (mul_le_of_le_one_left (abs_nonneg _) hcabs).trans hbase
    have hm := mul_le_mul (mul_le_mul_of_nonneg_right hcf hd) hcos (abs_nonneg _) (by positivity : 0 ≤ B*d)
    exact hm
  have heq : F t*Real.cos φ-F a*Real.cos ψ-c*F a*Real.cos ψ*d+F a*Real.sin ψ*e =
      R*Real.cos φ + c*F a*d*(Real.cos φ-Real.cos ψ) + F a*Q := by dsimp [R,Q]; ring
  change |F t*Real.cos φ-F a*Real.cos ψ-c*F a*Real.cos ψ*d+F a*Real.sin ψ*e| ≤
    12*A*Real.exp (-(s-a))*(d^2+e^2)
  rw [heq]
  have htri := abs_add_le (R*Real.cos φ+c*F a*d*(Real.cos φ-Real.cos ψ)) (F a*Q)
  have htri' := abs_add_le (R*Real.cos φ) (c*F a*d*(Real.cos φ-Real.cos ψ))
  have hm : d*|e| ≤ d^2+e^2 := by nlinarith [sq_nonneg (d-|e|),sq_abs e]
  have hm' := mul_le_mul_of_nonneg_left hm hB
  dsimp [B] at *
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ A by dsimp [A]; positivity) (Real.exp_pos (-(s-a))).le) (sq_nonneg e)]


end SteklovLean.Realization.Finite
