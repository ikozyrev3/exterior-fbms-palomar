module

public import SteklovLean.Realization.Nonlinear.BrokenRemainder

@[expose] public section

/-! **prop:projected, continuity in the force, the abstract step.** The solutions `x p` of `L p x + f p x = y p` in spaces that depend on `p` are compared with an element `x₀` of a fixed space through isomorphisms `e p`. If `x₀`, moved
to the space of `p`, solves the equation of `p` up to an error that tends to zero, then `e p (x p)` tends to `x₀`. -/
noncomputable section
open scoped Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Nonlinear
set_option autoImplicit false

/-- The distance of an approximate solution from the solution. -/
theorem quadratic_stability {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃L[ℝ] B) {k K r : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) (hL : ∀ y, ‖L.symm y‖ ≤ k * ‖y‖) {f : A → B} (hf : QuadraticMap r K f)
    {x x' : A} (hx : ‖x‖ ≤ r) (hx' : ‖x'‖ ≤ r) (sm : 2 * k * K * (‖x'‖ + ‖x‖) ≤ 1) : ‖x' - x‖ ≤ 2 * k * ‖(L x' + f x') - (L x + f x)‖ := by
  have e : x' - x = L.symm (((L x' + f x') - (L x + f x)) - (f x' - f x)) := by
    rw [ContinuousLinearEquiv.eq_symm_apply, map_sub]; abel
  have a : ‖x' - x‖ ≤ k * ‖((L x' + f x') - (L x + f x)) - (f x' - f x)‖ := (congrArg norm e).le.trans (hL _)
  have b := norm_sub_le ((L x' + f x') - (L x + f x)) (f x' - f x)
  have c := hf x' x hx' hx
  have d : k * (K * ((‖x'‖ + ‖x‖) * ‖x' - x‖)) ≤ 1 / 2 * ‖x' - x‖ := by
    calc _ = (2 * k * K * (‖x'‖ + ‖x‖)) / 2 * ‖x' - x‖ := by ring
      _ ≤ _ := by gcongr
  have g : k * ‖((L x' + f x') - (L x + f x)) - (f x' - f x)‖ ≤ k * (‖(L x' + f x') - (L x + f x)‖ + K * ((‖x'‖ + ‖x‖) * ‖x' - x‖)) := mul_le_mul_of_nonneg_left (b.trans (by linarith)) hk
  rw [mul_add] at g
  linarith

/-- **The solutions are continuous in the parameter.** -/
theorem tendsto_of_residual {P A₀ B₀ : Type*} {l : Filter P} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] {A B : P → Type*} [∀ p, NormedAddCommGroup (A p)] [∀ p, NormedSpace ℝ (A p)]
    [∀ p, NormedAddCommGroup (B p)] [∀ p, NormedSpace ℝ (B p)] (L : ∀ p, A p ≃L[ℝ] B p) {k K r ρ M : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : ∀ p y, ‖(L p).symm y‖ ≤ k * ‖y‖) {f : ∀ p, A p → B p} (hf : ∀ p, QuadraticMap r K (f p))
    (eX : ∀ p, A p ≃L[ℝ] A₀) (eY : ∀ p, B p ≃L[ℝ] B₀) (n1 : ∀ p x, ‖eX p x‖ ≤ M * ‖x‖) (n2 : ∀ p x, ‖(eX p).symm x‖ ≤ M * ‖x‖) (n3 : ∀ p y, ‖(eY p).symm y‖ ≤ M * ‖y‖)
    {x : ∀ p, A p} (hx : ∀ p, ‖x p‖ ≤ ρ) (hρ : ρ ≤ r) {x₀ : A₀} (hx₀ : M * ‖x₀‖ ≤ r) (sm : 2 * k * K * (M * ‖x₀‖ + ρ) ≤ 1)
    (res : Tendsto (fun p => eY p ((L p ((eX p).symm x₀) + f p ((eX p).symm x₀)) - (L p (x p) + f p (x p)))) l (𝓝 0)) : Tendsto (fun p => eX p (x p)) l (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun p => M * (2 * k * (M * ‖eY p ((L p ((eX p).symm x₀) + f p ((eX p).symm x₀)) - (L p (x p) + f p (x p)))‖))) l (𝓝 0) := by
    simpa using ((res.norm.const_mul M).const_mul (2 * k)).const_mul M
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) lim
  have m := n2 p x₀
  have s : 2 * k * K * (‖(eX p).symm x₀‖ + ‖x p‖) ≤ 1 := (mul_le_mul_of_nonneg_left (add_le_add m (hx p)) (by positivity)).trans sm
  have a := quadratic_stability (L p) hk hK (hL p) (hf p) ((hx p).trans hρ) (m.trans hx₀) s
  have b := n3 p (eY p ((L p ((eX p).symm x₀) + f p ((eX p).symm x₀)) - (L p (x p) + f p (x p))))
  rw [ContinuousLinearEquiv.symm_apply_apply] at b
  have c : eX p (x p) - x₀ = -eX p ((eX p).symm x₀ - x p) := by rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]; abel
  rw [c, norm_neg]
  exact (n1 p _).trans (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b (by positivity))) hM)


end Steklov.Realization.Analytic
