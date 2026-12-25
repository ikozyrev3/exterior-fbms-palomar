module

public import SteklovLean.Realization.Analytic.PeriodizedSeedExteriorHessianHolder

@[expose] public section

/-! Genuine Holder pullback of the FULL periodized Hessian onto receiving
circles, in the intrinsic quotient angle distance and actual source coordinates. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_32f446fa_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeCartesianPeriodizedValue_circle_hessian_holder :
    ∃ Ks Kh : ℝ, 0≤Ks ∧ 0≤Kh ∧ ∀ {L R b ρ : ℝ}, 3≤L → 0<R → 2*R<1 → R<b → 0≤ρ →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ (f : CircleC2Jet α), (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ (centre : ℂ) (θ φ : AddCircle (2*Real.pi)),
      (∀ n : ℤ, b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      (∀ n : ℤ, b≤‖centre+holePolarPoint ρ 1 φ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)
      ‖fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM (centre+holePolarPoint ρ 1 θ))-
        fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f)) (Complex.equivRealProdCLM (centre+holePolarPoint ρ 1 φ))‖≤
        ((4*C+8*M)*(2*ρ)^(α : ℝ))*dist θ φ^(α : ℝ) := by
  obtain ⟨Ks,Kh,hKs,hKh,hbound⟩ := holeCartesianPeriodizedValue_all_exterior_hessian_holder
  refine ⟨Ks,Kh,hKs,hKh,?_⟩
  intro L R b ρ hL hR hsmall hb hρ α hα hα1 f hf centre θ φ hθ hφ c C M
  have hb0 := hR.trans hb
  have hc0 : 0<c := lt_min hb0 (by norm_num)
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hM : 0≤M := by dsimp only [M]; positivity
  have h := hbound hL hR hsmall hb hα hα1 f hf (centre+holePolarPoint ρ 1 θ)
    (centre+holePolarPoint ρ 1 φ) hθ hφ
  have hd : dist (centre+holePolarPoint ρ 1 θ) (centre+holePolarPoint ρ 1 φ)≤(2*ρ)*dist θ φ := by
    rw [dist_add_left]
    exact (lipschitz_holePolarPoint_cut hρ).dist_le_mul θ φ
  have hp := Real.rpow_le_rpow dist_nonneg hd α.coe_nonneg
  rw [Real.mul_rpow (by positivity : (0 : ℝ)≤2*ρ) dist_nonneg] at hp
  exact h.trans ((mul_le_mul_of_nonneg_left hp (by positivity : 0≤4*C+8*M)).trans_eq (by ring))


end Steklov.Realization.Analytic
