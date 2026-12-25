module

public import SteklovLean.Realization.Analytic.NativeGlobalJacobiLocallyFinite
public import SteklovLean.Realization.Analytic.VerticalPeriodization

@[expose] public section

/-! Compact-support periodization commutes with the genuine native global
operator at every point with regular translated summands. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Filter

theorem vertical_shift_family_locally_finite {L B : ℝ} (hL : 0<L)
    (f : ℂ→ℝ) (hf : ∀ z, B≤‖z‖ → f z=0)
    (φ : C(ℝ×ℝ,ℂ)) (p : ℝ×ℝ) :
    ∃ s : Finset ℤ, ∀ᶠ q in nhds p, ∀ n : ℤ, n∉s →
      f (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)=0 := by
  obtain ⟨N,hN⟩ := vertical_periodization_uniform_finite_support (a := ‖φ p‖+1) hL f hf
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ),?_⟩
  have hn : ∀ᶠ q in nhds p, φ q∈Metric.ball (φ p) 1 :=
    (φ.continuous.tendsto p) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
  filter_upwards [hn] with q hq
  have hb : ‖φ q‖≤‖φ p‖+1 := by
    have h := norm_sub_norm_le (φ q) (φ p)
    have hd : ‖φ q-φ p‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hq
    linarith
  exact hN (φ q) hb

theorem filledDoublingNativeGlobalConjugatedJacobi_verticalPeriodization {d L B : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (hL : 0<L)
    (f : ℂ→ℝ) (hf : ∀ z, B≤‖z‖ → f z=0)
    (φ : C(ℝ×ℝ,ℂ)) (p : ℝ×ℝ)
    (hreg : ∀ n : ℤ, ContDiffAt ℝ 2
      (fun q ↦ f (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p) :
    ContDiffAt ℝ 2 (fun q ↦ verticalPeriodization L f (φ q)) p ∧
    Summable (fun n : ℤ ↦ filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ f (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p) ∧
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd
      (fun q ↦ verticalPeriodization L f (φ q)) p=
      ∑' n : ℤ, filledDoublingNativeGlobalConjugatedJacobi hd0 hd
        (fun q ↦ f (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p := by
  obtain ⟨s,hs⟩ := vertical_shift_family_locally_finite hL f hf φ p
  exact filledDoublingNativeGlobalConjugatedJacobi_locally_finite hd0 hd
    (fun (n : ℤ) q ↦ f (φ q+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)) p hreg s hs

end Steklov.Realization.Analytic
