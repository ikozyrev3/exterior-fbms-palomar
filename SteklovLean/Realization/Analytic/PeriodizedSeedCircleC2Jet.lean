module

public import SteklovLean.Realization.Analytic.CartesianCircleTraceC2Jet
public import SteklovLean.Realization.Analytic.PeriodizedSeedExteriorValueBound
public import SteklovLean.Realization.Analytic.ReceivingSeedHessianHolder
public import SteklovLean.Realization.Analytic.VerticalPeriodizationCurveDerivative

@[expose] public section

/-! Compatible C²,α trace of the actual NONZERO full periodized seed.
All periodic source holes must be exterior to the WHOLE receiving circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_2889ce8a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem cartesianCircleTracePoint_complex (centre : ℂ) (ρ : ℝ) (θ : AddCircle (2*Real.pi)) :
    cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ=
      Complex.equivRealProdCLM (centre+holePolarPoint ρ 1 θ) := by
  apply Prod.ext <;> simp [cartesianCircleTracePoint,holePolarPoint]

theorem holeCartesianPeriodizedValue_circle_c2Jet :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {L R b ρ : ℝ}, 3≤L → 0<R → 2*R<1 → R<b → 0≤ρ →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ centre : ℂ,
      (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
        b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)
      let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
      let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖))
      let G := 4*holeSeedGradientBound α R b ‖f‖
      let V := holeExteriorSeedValueBound α R b ‖f‖
      ∃ J : CircleC2Jet α,
        (∀ θ, J.val.1 θ=holeCartesianPeriodizedValue L R f
          (Complex.equivRealProdCLM (centre+holePolarPoint ρ 1 θ))) ∧
        (∀ θ, J.val.2.1 θ=cartesianCircleTraceFirst (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        (∀ θ, values J.val.2.2 θ=cartesianCircleTraceSecond (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        ‖J‖≤max V (max (G*ρ) (max (H*ρ^2+G*ρ) ((K+7*H)*ρ^2+5*G*ρ))) := by
  obtain ⟨Hs,hHs,hbound⟩ := holeCartesianPeriodizedValue_all_exterior_hessian_bound
  obtain ⟨Ks,Kh,hKs,hKh,hholder⟩ := holeCartesianPeriodizedValue_circle_hessian_holder
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro L R b ρ hL hR hsmall hb hρ α hα hα1 f hf centre hout c C M K H G V
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hb0 := hR.trans hb
  have hc : 0<c := lt_min hb0 (by norm_num)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hM : 0≤M := by dsimp only [M]; positivity
  have hK : 0≤K := by dsimp only [K]; positivity
  have he (θ : AddCircle (2*Real.pi)) (n : ℤ) :
      Complex.equivRealProdCLM.symm
        (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ+(0,(n : ℝ)*L))=
        centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;>
      simp [cartesianCircleTracePoint,holePolarPoint,Complex.add_re,Complex.add_im]
  have hex (θ : AddCircle (2*Real.pi)) : ∀ n : ℤ,
      b≤‖Complex.equivRealProdCLM.symm
        (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ+(0,(n : ℝ)*L))‖ := by
    intro n
    rw [he]
    exact hout θ n
  have hreg (θ : AddCircle (2*Real.pi)) :=
    hbound hL hR hsmall hb hα hα1 f hf
      (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ) (hex θ)
  have hgrad (θ : AddCircle (2*Real.pi)) :=
    holeCartesianPeriodizedValue_all_exterior_gradient_bound hL hR hb hα hα1 f hf
      (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ) (hex θ)
  have hval (θ : AddCircle (2*Real.pi)) :
      |holeCartesianPeriodizedValue L R f (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ)|≤V := by
    rw [cartesianCircleTracePoint_complex]
    unfold holeCartesianPeriodizedValue
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact abs_verticalPeriodization_le_on_orbit hL (holeCartesianFixedCutoffComplexValue R f)
      (fun z hz => holeCartesianFixedCutoffComplexValue_zero_closed f z (by linarith)) _
      (fun n => holeCartesianFixedCutoffComplexValue_abs_le_exterior hR hb.le hα1.le f hf _ (hout θ n))
  have hh (θ φ : AddCircle (2*Real.pi)) :
      ‖fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f))
          (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ)-
        fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f))
          (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ φ)‖≤K*dist θ φ^(α : ℝ) := by
    simp only [cartesianCircleTracePoint_complex]
    exact hholder hL hR hsmall hb hρ hα hα1 f hf centre θ φ (hout θ) (hout φ)
  obtain ⟨J,hJ0,hJ1,hJ2,hJn⟩ := exists_cartesianCircleTrace_c2Jet hα hα1.le hK
    (fun θ => (hreg θ).1) hval hgrad (fun θ => (hreg θ).2) hh
  refine ⟨J,?_,hJ1,hJ2,?_⟩
  · intro θ
    simpa only [cartesianCircleTracePoint_complex] using hJ0 θ
  · simpa only [abs_of_nonneg hρ] using hJn

end Steklov.Realization.Analytic
