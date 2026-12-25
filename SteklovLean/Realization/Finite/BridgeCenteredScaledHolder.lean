module

public import SteklovLean.Realization.Finite.ScaledHolderFromJets
public import SteklovLean.Realization.Finite.VariableShiftBounds

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- Uniform bounded higher jets give a quadratic scaled Holder estimate
for the actual first-order Taylor remainder on each smaller ball. -/
theorem centered_remainder_scaled_holder (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    (hf : ∀ x ∈ Metric.closedBall p T, ContDiffAt ℝ ∞ f x)
    (hjets : ∀ j, 2 ≤ j → j ≤ k+2 → ∀ x ∈ Metric.closedBall p T,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ T →
      let D := Metric.ball p r
      let g := fun x => f x-f p-fderiv ℝ f p (x-p)
      MemScaledHolder D k α r g ∧
        scaledHolderNorm D k α r g ≤ ((k:ℝ)+1+(2:ℝ)^(1-α))*B*r^2 := by
  intro r hr hr1 hrT D g
  let S : Set (ℝ × ℝ) := Metric.closedBall p T
  let L := fderiv ℝ f p
  let affine : ℝ × ℝ → ℝ := fun x => L (x-p)
  have hp : p ∈ S := by simp [S,hT.le]
  have hS : Convex ℝ S := convex_closedBall _ _
  have hDsub : D ⊆ S := by
    intro x hx
    have hh := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (le_trans hh.le hrT)
  have hdiff (x : ℝ × ℝ) (hx : x ∈ S) : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x :=
    ((hf x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hbound (x : ℝ × ℝ) (hx : x ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ f y) x‖ ≤ B := by
    have he : ‖fderiv ℝ (fun y => fderiv ℝ f y) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    rw [he]
    exact hjets 2 le_rfl (by omega) x hx
  have hLip (x : ℝ × ℝ) (hx : x ∈ S) (y : ℝ × ℝ) (hy : y ∈ S) :
      ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ B*‖x-y‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx
  have hval (x : ℝ × ℝ) (hx : x ∈ S) : |g x| ≤ B*‖x-p‖^2 := by
    have ht := convex_taylor_remainder_bound hS f
      (fun y hy => (hf y hy).differentiableAt (by norm_num)) hB hLip hp hx
    simpa [g,Real.norm_eq_abs] using ht
  have haff (x : ℝ × ℝ) : HasFDerivAt affine L x := by
    have ht := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    change HasFDerivAt (fun y : ℝ × ℝ => L (y-p)) L x at ht
    exact ht
  have hgdiff (x : ℝ × ℝ) (hx : x ∈ S) : fderiv ℝ g x = fderiv ℝ f x-L := by
    have hh := ((hf x hx).differentiableAt (by norm_num)).hasFDerivAt.sub_const (f p)
    have he := hh.sub (haff x)
    change HasFDerivAt g (fderiv ℝ f x-L) x at he
    exact he.fderiv
  have hge (x : ℝ × ℝ) (hx : x ∈ S) : ‖fderiv ℝ g x‖ ≤ B*‖x-p‖ := by
    rw [hgdiff x hx]
    exact hLip x hx p hp
  have haffhigh (j : ℕ) (hj : 2 ≤ j) (x : ℝ × ℝ) : iteratedFDeriv ℝ j affine x = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
    have hn : m+1 ≠ 0 := by omega
    have hfa : fderiv ℝ affine = fun _ => L := by funext y; exact (haff y).fderiv
    have hh : ‖iteratedFDeriv ℝ (m+2) affine x‖ = 0 := by
      rw [show m+2 = (m+1)+1 by omega, ← norm_iteratedFDeriv_fderiv, hfa,
        iteratedFDeriv_const_of_ne hn,Pi.zero_apply,norm_zero]
    rw [Nat.add_comm 2 m]
    exact norm_eq_zero.mp hh
  have hghigh (j : ℕ) (hj : 2 ≤ j) (x : ℝ × ℝ) (hx : x ∈ S) :
      iteratedFDeriv ℝ j g x = iteratedFDeriv ℝ j f x := by
    have hg1 : ContDiffAt ℝ j (fun y => f y-f p) x := ((hf x hx).sub contDiffAt_const).of_le (by simp)
    have hg2 : ContDiffAt ℝ j affine x := by dsimp [affine]; fun_prop
    have hf' : ContDiffAt ℝ j f x := (hf x hx).of_le (by simp)
    have hc : ContDiffAt ℝ j (fun _ : ℝ × ℝ => f p) x := contDiffAt_const
    change iteratedFDeriv ℝ j ((fun y => f y-f p)-affine) x = _
    rw [iteratedFDeriv_sub_apply hg1 hg2,fun_iteratedFDeriv_sub_apply hf' hc,
      iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,haffhigh j hj x,sub_zero,sub_zero]
  have hd (x : ℝ × ℝ) (hx : x ∈ D) (y : ℝ × ℝ) (hy : y ∈ D) : dist x y ≤ 2*r := by
    linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy,dist_triangle_right x y p]
  have hreg : ContDiffOn ℝ (k+1) g D := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y => f y-f p) x := (hf x (hDsub hx)).sub contDiffAt_const
    have h2 : ContDiffAt ℝ ∞ affine x := by dsimp [affine]; fun_prop
    have h : ContDiffAt ℝ ∞ g x := h1.sub h2
    exact (h.of_le (by simp)).contDiffWithinAt
  have hj : ∀ j ≤ k+1, ∀ x ∈ D, r^j*‖iteratedFDerivWithin ℝ j g D x‖ ≤ B*r^2 := by
    intro j hj x hx
    rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hx]
    have hxp : ‖x-p‖ ≤ r := (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le)
    by_cases hj0 : j = 0
    · subst j
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact (hval x (hDsub hx)).trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hr.le).2 hxp) hB)
    · by_cases hj1 : j = 1
      · subst j
        rw [pow_one,norm_iteratedFDeriv_one]
        have hh := (hge x (hDsub hx)).trans (mul_le_mul_of_nonneg_left hxp hB)
        nlinarith [mul_le_mul_of_nonneg_left hh hr.le]
      · have hj2 : 2 ≤ j := by omega
        rw [hghigh j hj2 x (hDsub hx)]
        have hh := hjets j hj2 (by omega) x (hDsub hx)
        have hpw : r^j ≤ r^2 := pow_le_pow_of_le_one hr.le hr1 hj2
        calc
          _ ≤ r^j*B := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.le _)
          _ ≤ r^2*B := mul_le_mul_of_nonneg_right hpw hB
          _ = _ := by ring
  obtain ⟨hm,hn⟩ := scaled_holder_from_jets_uniform (convex_ball _ _) Metric.isOpen_ball
    hα hα1 hr (by positivity : 0 ≤ B*r^2) hd hreg hj
  refine ⟨hm,?_⟩
  exact hn.trans_eq (by ring)

end SteklovLean.Realization.Finite.BridgeScale


