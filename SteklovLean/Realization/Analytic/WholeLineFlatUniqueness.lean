module

public import SteklovLean.Realization.Analytic.HalfLineFlatHomogeneous
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreenBounds

@[expose] public section

/-! Bounded whole-line uniqueness and frequency-scaled estimates for the
actual scalar equation F''-k^2 F=q, with k>0. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Set Neck

theorem bounded_halfLine_flat_boundary_relation {F G H : ℝ → ℝ} {k a M : ℝ}
    (hk : 0 < k) (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x=k^2*F x) (hb : ∀ x, a ≤ x → |F x| ≤ M) :
    G a+k*F a=0 := by
  apply bounded_halfLine_flat_growing_coefficient (F := fun x => 2*k*F x)
    (B := k*F a-G a) (M := |2*k| * M) hk
  · intro x hx
    exact halfLine_flat_homogeneous_representation hF hG heq hx
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg (2*k))

theorem bounded_wholeLine_flat_homogeneous_zero {F G H : ℝ → ℝ} {k M : ℝ}
    (hk : 0 < k) (hF : ∀ x, HasDerivAt F (G x) x) (hG : ∀ x, HasDerivAt G (H x) x)
    (heq : ∀ x, H x=k^2*F x) (hb : ∀ x, |F x| ≤ M) (t : ℝ) : F t=0 := by
  have hp : G t+k*F t=0 := bounded_halfLine_flat_boundary_relation hk
    (fun x _ => (hF x).hasDerivWithinAt) (fun x _ => (hG x).hasDerivWithinAt)
    (fun x _ => heq x) (fun x _ => hb x)
  have hFr (x : ℝ) : HasDerivAt (fun s => F (2*t-s)) (-G (2*t-x)) x := by
    convert! (hF (2*t-x)).comp x ((hasDerivAt_id x).const_sub (2*t)) using 1 <;> ring
  have hGr (x : ℝ) : HasDerivAt (fun s => -G (2*t-s)) (H (2*t-x)) x := by
    convert! ((hG (2*t-x)).comp x ((hasDerivAt_id x).const_sub (2*t))).neg using 1 <;> ring
  have hm := bounded_halfLine_flat_boundary_relation (a := t) hk
    (fun x _ => (hFr x).hasDerivWithinAt) (fun x _ => (hGr x).hasDerivWithinAt)
    (fun x _ => heq (2*t-x)) (fun x _ => hb (2*t-x))
  simp only [show 2*t-t=t by ring] at hm
  nlinarith only [hp,hm,hk]

theorem bounded_wholeLine_flat_solution_eq_green {F G H : ℝ → ℝ} {k M : ℝ}
    (hk : 0 < k) (q : ℝ →ᵇ ℝ)
    (hF : ∀ x, HasDerivAt F (G x) x) (hG : ∀ x, HasDerivAt G (H x) x)
    (heq : ∀ x, H x-k^2*F x=q x) (hb : ∀ x, |F x| ≤ M) (t : ℝ) :
    F t=wholeLineFlatGreen k q t := by
  let D0 : ℝ → ℝ := fun x => F x-wholeLineFlatGreen k q x
  let D1 : ℝ → ℝ := fun x => G x-wholeLineFlatGreenFirst k q x
  let D2 : ℝ → ℝ := fun x => H x-(q x+k^2*wholeLineFlatGreen k q x)
  have hd0 (x : ℝ) : HasDerivAt D0 (D1 x) x := (hF x).sub (hasDerivAt_wholeLineFlatGreen hk q x)
  have hd1 (x : ℝ) : HasDerivAt D1 (D2 x) x := (hG x).sub (hasDerivAt_wholeLineFlatGreenFirst hk q x)
  have hde (x : ℝ) : D2 x=k^2*D0 x := by dsimp [D2,D0]; nlinarith only [heq x]
  have hdb (x : ℝ) : |D0 x| ≤ M+‖q‖/k^2 :=
    (abs_sub _ _).trans (add_le_add (hb x) (abs_wholeLineFlatGreen_le hk q x))
  exact sub_eq_zero.mp (bounded_wholeLine_flat_homogeneous_zero hk hd0 hd1 hde hdb t)


end Steklov.Realization.Analytic
