module

public import SteklovLean.Realization.Assembly.EllipticFrozen

@[expose] public section

/-! # Bilinear forms on the plane and their traces -/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ

section
variable {F : Type*} [NormedAddCommGroup F]
theorem norm_diff_self (A : F) : ‖A-A‖ = 0 := by rw [sub_self,norm_zero]
end

/-- A bilinear form on the plane through its entries. -/
theorem bilinear_le (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) {k : ℝ} (h₁ : |B (1,0) (1,0)| ≤ k) (h₂ : |B (1,0) (0,1)| ≤ k) (h₃ : |B (0,1) (1,0)| ≤ k)
    (h₄ : |B (0,1) (0,1)| ≤ k) : ‖B‖ ≤ 4*k := by
  have k0 : 0 ≤ k := (abs_nonneg _).trans h₁
  refine B.opNorm_le_bound (by positivity) fun a => (B a).opNorm_le_bound (by positivity) fun b => ?_
  have ea : a = a.1 • ((1:ℝ),(0:ℝ))+a.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  have eb : b = b.1 • ((1:ℝ),(0:ℝ))+b.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  have a₁ : |a.1| ≤ ‖a‖ := norm_fst_le a
  have a₂ : |a.2| ≤ ‖a‖ := norm_snd_le a
  have b₁ : |b.1| ≤ ‖b‖ := norm_fst_le b
  have b₂ : |b.2| ≤ ‖b‖ := norm_snd_le b
  have e : B a b = a.1*b.1*B (1,0) (1,0)+a.1*b.2*B (1,0) (0,1)+a.2*b.1*B (0,1) (1,0)+a.2*b.2*B (0,1) (0,1) := by
    conv_lhs => rw [ea,eb]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have t {p q c : ℝ} (hp : |p| ≤ ‖a‖) (hq : |q| ≤ ‖b‖) (hc : |c| ≤ k) : |p*q*c| ≤ k*‖a‖*‖b‖ := by
    rw [abs_mul,abs_mul]
    calc |p| * |q| * |c| ≤ ‖a‖*‖b‖*k := by gcongr
      _ = _ := by ring
  rw [e,Real.norm_eq_abs]
  have t₁ := t a₁ b₁ h₁
  have t₂ := t a₁ b₂ h₂
  have t₃ := t a₂ b₁ h₃
  have t₄ := t a₂ b₂ h₄
  have s₁ := abs_add_le (a.1*b.1*B (1,0) (1,0)+a.1*b.2*B (1,0) (0,1)+a.2*b.1*B (0,1) (1,0)) (a.2*b.2*B (0,1) (0,1))
  have s₂ := abs_add_le (a.1*b.1*B (1,0) (1,0)+a.1*b.2*B (1,0) (0,1)) (a.2*b.1*B (0,1) (1,0))
  have s₃ := abs_add_le (a.1*b.1*B (1,0) (1,0)) (a.1*b.2*B (1,0) (0,1))
  linarith

theorem form_le (q : ℝ × ℝ × ℝ) (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) : |form q B| ≤ 4*(‖q‖*‖B‖) := by
  have n₁ : ‖((1:ℝ),(0:ℝ))‖ = 1 := by simp
  have n₂ : ‖((0:ℝ),(1:ℝ))‖ = 1 := by simp
  have b {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |B x y| ≤ ‖B‖ := by
    have := B.le_opNorm₂ x y
    rwa [hx,hy,mul_one,mul_one] at this
  have q₁ : |q.1| ≤ ‖q‖ := norm_fst_le q
  have q₂ : |q.2.1| ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have q₃ : |q.2.2| ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
  have t₁ : |q.1*B (1,0) (1,0)| ≤ ‖q‖*‖B‖ := by rw [abs_mul]; gcongr; exact b n₁ n₁
  have t₂ : |q.2.1*B (1,0) (0,1)| ≤ ‖q‖*‖B‖ := by rw [abs_mul]; gcongr; exact b n₁ n₂
  have t₃ : |q.2.2*B (0,1) (0,1)| ≤ ‖q‖*‖B‖ := by rw [abs_mul]; gcongr; exact b n₂ n₂
  have s₁ := abs_add_le (q.1*B (1,0) (1,0)+2*q.2.1*B (1,0) (0,1)) (q.2.2*B (0,1) (0,1))
  have s₂ := abs_add_le (q.1*B (1,0) (1,0)) (2*q.2.1*B (1,0) (0,1))
  have t₂' : |2*q.2.1*B (1,0) (0,1)| ≤ 2*(‖q‖*‖B‖) := by rw [mul_assoc,abs_mul,abs_two]; linarith
  unfold form
  linarith

theorem form_sub_left (p q : ℝ × ℝ × ℝ) (B : Plane →L[ℝ] Plane →L[ℝ] ℝ) : form (p-q) B = form p B-form q B := by
  simp only [form,Prod.fst_sub,Prod.snd_sub]; ring

theorem form_sub_right (q : ℝ × ℝ × ℝ) (A B : Plane →L[ℝ] Plane →L[ℝ] ℝ) : form q (A-B) = form q A-form q B := by
  simp only [form,sub_apply]; ring

end SteklovLean.Realization.Assembly
