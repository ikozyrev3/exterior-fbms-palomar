module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import SteklovLean.Realization.Analytic.VerticalPeriodizationStrip

@[expose] public section

/-! Radial differentiation of the actual periodization uses a genuine
uniform finite-support neighborhood, not merely pointwise finiteness. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Filter

theorem verticalPeriodization_curve_hasDerivAt {L B S : ℝ} (hL : 0<L)
    (f : ℂ→ℝ) (hf : ∀ z, B≤‖z‖ → f z=0) (φ : C(ℝ,ℂ)) (g : ℤ→ℝ)
    (hderiv : ∀ n : ℤ, HasDerivAt (fun r => f (φ r+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) (g n) S) :
    HasDerivAt (fun r => verticalPeriodization L f (φ r)) (∑' n : ℤ, g n) S := by
  classical
  obtain ⟨N,hN⟩ := vertical_periodization_uniform_finite_support (a:=‖φ S‖+1) hL f hf
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hlocal : ∀ᶠ r in nhds S, ∀ n : ℤ, n∉s → f (φ r+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=0 := by
    have hn := (φ.continuous.tendsto S) (Metric.ball_mem_nhds (φ S) (by norm_num : (0 : ℝ)<1))
    filter_upwards [hn] with r hr
    have hnorm : ‖φ r‖≤‖φ S‖+1 := by
      have hd : ‖φ r-φ S‖<1 := by
        change dist (φ r) (φ S)<1 at hr
        simpa only [dist_eq_norm] using hr
      have ht := norm_sub_norm_le (φ r) (φ S)
      linarith
    exact hN (φ r) hnorm
  have he : (fun r => verticalPeriodization L f (φ r))=ᶠ[nhds S]
      (fun r => ∑ n∈s, f (φ r+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) := by
    filter_upwards [hlocal] with r hr
    exact tsum_eq_sum (fun n hn => hr n hn)
  have hzero (n : ℤ) (hn : n∉s) : g n=0 := by
    have hz : (fun r => f (φ r+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I))=ᶠ[nhds S] (fun _ => 0) := by
      filter_upwards [hlocal] with r hr
      exact hr n hn
    exact (hderiv n).unique ((hasDerivAt_const S (0 : ℝ)).congr_of_eventuallyEq hz)
  rw [tsum_eq_sum hzero]
  have hfin := HasDerivAt.fun_sum (u:=s) (fun n _ => hderiv n)
  exact hfin.congr_of_eventuallyEq he

theorem abs_verticalPeriodization_le_on_orbit {L M : ℝ} (hL : 3≤L) (f : ℂ→ℝ)
    (hf : ∀ z, 4≤‖z‖ → f z=0) (z : ℂ)
    (hM : ∀ n : ℤ, |f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)|≤M) :
    |verticalPeriodization L f z|≤4*M := by
  obtain ⟨n,hn0,hn1⟩ := exists_vertical_fundamental_strip_shift (by linarith : 0<L) z
  rw [← verticalPeriodization_int_shift L f z n,
    verticalPeriodization_strip_sum hL f hf _ (by linarith) (by linarith)]
  calc
    _ ≤ ∑ j∈Finset.Icc (-2 : ℤ) 1,
      |f (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I+(((j : ℝ)*L : ℝ) : ℂ)*Complex.I)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈Finset.Icc (-2 : ℤ) 1, M := by
      apply Finset.sum_le_sum
      intro j _
      have he : z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I+(((j : ℝ)*L : ℝ) : ℂ)*Complex.I=
          z+((((n+j : ℤ) : ℝ)*L : ℝ) : ℂ)*Complex.I := by push_cast; ring
      rw [he]
      exact hM (n+j)
    _ = _ := by norm_num [Finset.sum_const,Int.toNat]

end Steklov.Realization.Analytic
