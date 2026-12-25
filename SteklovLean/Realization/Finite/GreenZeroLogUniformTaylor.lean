module

public import SteklovLean.Realization.Finite.GreenZeroLogGlobalC2
public import SteklovLean.Realization.Finite.LogarithmicPoleGradientTail
public import SteklovLean.Realization.Finite.VariableShiftBounds

@[expose] public section

/-! Taylor estimates for the actual zero-mode and logarithmic Green part. -/

noncomputable section
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- Uniform Taylor and gradient estimates about the original pole for the
regularized zero/logarithmic field on the physical half-cylinder. -/
theorem greenZeroLogRegularPart_parameter_uniform_taylor :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, criticality c ≠ 0 → ∀ s t θ : ℝ, 0 ≤ s → 0 ≤ t → |θ| ≤ Real.pi →
      |greenZeroLogRegularPart c s (t,θ) - greenZeroLogRegularPart c s (s,0) -
        fderiv ℝ (greenZeroLogRegularPart c s) (s,0) (t-s,θ)| ≤
          C * ‖((t-s,θ) : ℝ × ℝ)‖^2 ∧
      ‖fderiv ℝ (greenZeroLogRegularPart c s) (t,θ) -
        fderiv ℝ (greenZeroLogRegularPart c s) (s,0)‖ ≤
          C * ‖((t-s,θ) : ℝ × ℝ)‖ := by
  obtain ⟨C₀, hC₀, hc₀⟩ := exists_smoothLogarithmicPoleCorrection_global_iteratedFDeriv_two_bound
  let C := 12 + C₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro c hd s t θ hs ht hθ
  have hb : ∀ s t θ : ℝ, 0 ≤ s → 0 ≤ t → |θ| ≤ Real.pi →
      ‖iteratedFDeriv ℝ 2 (greenZeroLogRegularPart c s) (t,θ)‖ ≤ C := by
    intro s t θ hs ht hθ
    exact greenZeroLogRegularPart_iteratedFDeriv_two_norm_le_of_correction_bound hd hc₀ s t θ hs ht hθ
  let D : Set (ℝ × ℝ) := Ici 0 ×ˢ Icc (-Real.pi) Real.pi
  let f := greenZeroLogRegularPart c s
  have hD : Convex ℝ D := (convex_Ici _).prod (convex_Icc _ _)
  have hbase : (s,0) ∈ D := ⟨hs, abs_le.mp (by simp [Real.pi_pos.le])⟩
  have hend : (t,θ) ∈ D := ⟨ht, abs_le.mp hθ⟩
  have hf (p : ℝ × ℝ) (hp : p ∈ D) : ContDiffAt ℝ 2 f p := by
    rcases p with ⟨u,v⟩
    exact greenZeroLogRegularPart_contDiffAt_two hd s u v (abs_le.mpr hp.2)
  have hb' (p : ℝ × ℝ) (hp : p ∈ D) :
      ‖fderiv ℝ (fun q => fderiv ℝ f q) p‖ ≤ C := by
    have heq : ‖fderiv ℝ (fun q => fderiv ℝ f q) p‖ =
        ‖iteratedFDeriv ℝ 2 f p‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [heq]
    rcases p with ⟨u,v⟩
    exact hb s u v hs hp.1 (abs_le.mpr hp.2)
  have hl (p : ℝ × ℝ) (hp : p ∈ D) (q : ℝ × ℝ) (hq : q ∈ D) :
      ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ C * ‖p-q‖ :=
    hD.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hf z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) hb' hq hp
  have hrem := convex_taylor_remainder_bound hD f
    (fun z hz => (hf z hz).differentiableAt (by norm_num)) hC.le hl hbase hend
  have hgrad := hl (t,θ) hend (s,0) hbase
  have hsub : ((t,θ) : ℝ × ℝ) - (s,0) = (t-s,θ) := by ext <;> simp
  rw [hsub] at hrem hgrad
  exact ⟨by simpa [f, Real.norm_eq_abs] using hrem, hgrad⟩


end SteklovLean.Realization.Finite


