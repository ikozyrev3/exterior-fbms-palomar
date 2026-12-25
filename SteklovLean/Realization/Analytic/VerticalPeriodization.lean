module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Holder
end Steklov.Realization.Analytic.Holder

@[expose] public section

/-! Genuine finite-support periodization in the physical angular direction.
The infinite sum is proved to have only finitely many nonzero terms locally. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Holder

def verticalPeriodization (L : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑' n : ℤ, f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)

theorem vertical_periodization_index_bound {L B a : ℝ} (hL : 0<L)
    (f : ℂ → ℝ) (hf : ∀ z, B≤‖z‖ → f z=0)
    {z : ℂ} (hz : ‖z‖≤a) {n : ℤ}
    (hn : f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)≠0) :
    |(n : ℝ)|≤(B+a)/L := by
  have hb : ‖z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖<B := by
    by_contra h
    exact hn (hf _ (le_of_not_gt h))
  have hs := norm_sub_le (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I) z
  have he : ‖((((n : ℝ)*L : ℝ) : ℂ)*Complex.I)‖=|(n : ℝ)| *L := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hL]
  rw [add_sub_cancel_left,he] at hs
  apply (le_div_iff₀ hL).mpr
  linarith

theorem vertical_periodization_uniform_finite_support {L B a : ℝ} (hL : 0<L)
    (f : ℂ → ℝ) (hf : ∀ z, B≤‖z‖ → f z=0) :
    ∃ N : ℕ, ∀ z : ℂ, ‖z‖≤a → ∀ n : ℤ,
      n∉Finset.Icc (-(N : ℤ)) (N : ℤ) → f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=0 := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((B+a)/L)
  refine ⟨N,?_⟩
  intro z hz n hn
  by_contra hne
  have hb := (vertical_periodization_index_bound hL f hf hz hne).trans hN
  have hi : -(N : ℤ)≤n ∧ n≤(N : ℤ) := by exact_mod_cast abs_le.mp hb
  exact hn (Finset.mem_Icc.mpr hi)

theorem vertical_periodization_summable {L B : ℝ} (hL : 0<L)
    (f : ℂ → ℝ) (hf : ∀ z, B≤‖z‖ → f z=0) (z : ℂ) :
    Summable (fun n : ℤ => f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) := by
  obtain ⟨N,hN⟩ := vertical_periodization_uniform_finite_support (a := ‖z‖) hL f hf
  apply summable_of_ne_finset_zero
  exact hN z le_rfl

end Steklov.Realization.Analytic
