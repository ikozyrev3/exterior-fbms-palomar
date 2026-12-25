module

public import SteklovLean.Realization.Analytic.FilledCylinderFourierReading
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveSum
public import SteklovLean.Realization.Analytic.FilledCylinderRadialDerivative

@[expose] public section

/-! Actual flat source and comparison for every positive c.
The original Green field is retained throughout the construction. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_e8cce69b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHigherCoefficient_series_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (t : Ici a) (m : ℤ) :
    filledCylinderHigherCoefficient hα c d δ f t m=
      ∑' n, fourierCoeff (fun θ => (filledCylinderHigherWeightedTerm hα c d δ f n (t,θ) : ℂ)) m := by
  have hcont : ∀ n, Continuous (fun θ => (filledCylinderHigherWeightedTerm hα c d δ f n (t,θ) : ℂ)) := by
    intro n
    exact Complex.continuous_ofReal.comp
      ((continuous_filledCylinderHigherWeightedTerm_positive hα hc hcritical hδ hδ1 f n).comp (continuous_const.prodMk continuous_id))
  have hb : ∀ n θ, ‖(filledCylinderHigherWeightedTerm hα c d δ f n (t,θ) : ℂ)‖≤filledCylinderHigherMajorant f n := by
    intro n θ
    simpa only [Complex.norm_real,Real.norm_eq_abs] using filledCylinderHigherWeightedTerm_bound_positive hα hc hcritical hδ hδ1 f n (t,θ)
  have heq : (fun θ => (filledCylinderHigherWeightedSum hα c d δ f (t,θ) : ℂ))=
      (fun θ => ∑' n, (filledCylinderHigherWeightedTerm hα c d δ f n (t,θ) : ℂ)) := by
    funext θ
    exact Complex.ofRealCLM.map_tsum (summable_filledCylinderHigherWeightedTerm_positive hα hc hcritical hδ hδ1 f (t,θ))
  unfold filledCylinderHigherCoefficient
  rw [heq]
  exact circle_fourierCoeff_tsum (2*Real.pi) hcont (summable_filledCylinderHigherMajorant f) hb m

theorem filledCylinderHigherCoefficient_positive_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (t : Ici a) (k : ℕ) :
    filledCylinderHigherCoefficient hα c d δ f t ((k+2 : ℕ) : ℤ)=
      (((Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f false (k+2) t.val : ℝ) : ℂ)-
        Complex.I*(Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f true (k+2) t.val))/2 := by
  rw [filledCylinderHigherCoefficient_series_positive hα hc hcritical hδ hδ1 f t]
  have he (n : ℕ) : (fun θ : AddCircle (2*Real.pi) => (filledCylinderHigherWeightedTerm hα c d δ f n (t,θ) : ℂ))=
      (fun θ => (((Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f false (n+2) t.val)*circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) θ+
        (Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f true (n+2) t.val)*circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) θ : ℝ) : ℂ)) := by
    funext θ
    congr 1
    unfold filledCylinderHigherWeightedTerm
    ring
  simp_rw [he]
  have hcoeff (n : ℕ) := fourierCoeff_real_mode_pair_positive (2*Real.pi) (n+2) (k+2) (by omega) (by omega)
    (Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f false (n+2) t.val)
    (Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f true (n+2) t.val)
  simp_rw [hcoeff]
  have htest (n : ℕ) : (k+2=n+2) ↔ n=k := by omega
  simp_rw [htest]
  simp

theorem filledCylinderHigherCoefficient_low_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (t : Ici a) (m : ℕ) (hm : m<2) :
    filledCylinderHigherCoefficient hα c d δ f t (m : ℤ)=0 := by
  rw [filledCylinderHigherCoefficient_series_positive hα hc hcritical hδ hδ1 f t]
  have heach : ∀ n : ℕ,
      fourierCoeff (fun θ => (filledCylinderHigherWeightedTerm hα c d δ f n (t,θ) : ℂ)) (m : ℤ)=0 := by
    intro n
    have he : (fun θ : AddCircle (2*Real.pi) => (filledCylinderHigherWeightedTerm hα c d δ f n (t,θ) : ℂ))=
        (fun θ => (((Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f false (n+2) t.val)*circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) θ+
          (Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f true (n+2) t.val)*circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) θ : ℝ) : ℂ)) := by
      funext θ
      congr 1
      unfold filledCylinderHigherWeightedTerm
      ring
    rw [he,fourierCoeff_real_mode_pair]
    have hpos : (m : ℤ)≠((n+2 : ℕ) : ℤ) := by omega
    have hneg : (m : ℤ)≠-((n+2 : ℕ) : ℤ) := by omega
    simp only [hpos,hneg,ite_false,mul_zero,add_zero]
  simp_rw [heach]
  exact tsum_zero

theorem filledCylinderHigherCoefficient_real_parts_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (t : Ici a) (k : ℕ) :
    2*(filledCylinderHigherCoefficient hα c d δ f t ((k+2 : ℕ) : ℤ)).re=
      Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f false (k+2) t.val ∧
    -2*(filledCylinderHigherCoefficient hα c d δ f t ((k+2 : ℕ) : ℤ)).im=
      Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f true (k+2) t.val := by
  rw [filledCylinderHigherCoefficient_positive_positive hα hc hcritical hδ hδ1 f t k]
  have hparts (A B : ℝ) :
      2*((((A : ℂ)-Complex.I*B)/2)).re=A ∧ -2*((((A : ℂ)-Complex.I*B)/2)).im=B := by
    constructor <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  simpa only [Complex.ofReal_mul] using hparts
    (Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f false (k+2) t.val)
    (Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f true (k+2) t.val)


end Steklov.Realization.Analytic
