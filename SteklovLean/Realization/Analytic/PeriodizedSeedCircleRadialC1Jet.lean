module

public import SteklovLean.Realization.Analytic.CartesianCircleRadialC1Jet
public import SteklovLean.Realization.Analytic.PeriodizedSeedCircleC2Jet

@[expose] public section

/-! Genuine compatible C¹,α source-radial derivative trace of the FULL
nonzero periodized seed along arbitrary receiving circles. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_8b12e688_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeCartesianPeriodizedValue_circle_radial_c1Jet :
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
      ∃ J : CircleC1Jet α,
        (∀ θ, values J.val.1 θ=cartesianCircleRadialTrace (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        (∀ θ, values J.val.2 θ=cartesianCircleMixedTrace (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        (∀ x : ℝ, values J.val.1 (x : AddCircle (2*Real.pi))=
          deriv (fun s => holeCartesianPeriodizedValue L R f
            (Complex.equivRealProdCLM centre+realPolarPoint s x)) ρ) ∧
        ‖J‖≤max (max G (2*G+(H*ρ+G))) (max (H*ρ+G) ((K+7*H)*ρ+5*G)) := by
  obtain ⟨Hs,hHs,hbound⟩ := holeCartesianPeriodizedValue_all_exterior_hessian_bound
  obtain ⟨Ks,Kh,hKs,hKh,hholder⟩ := holeCartesianPeriodizedValue_circle_hessian_holder
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro L R b ρ hL hR hsmall hb hρ α hα hα1 f hf centre hout c C M K H G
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
  have hh (θ φ : AddCircle (2*Real.pi)) :
      ‖fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f))
          (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ θ)-
        fderiv ℝ (fderiv ℝ (holeCartesianPeriodizedValue L R f))
          (cartesianCircleTracePoint (Complex.equivRealProdCLM centre) ρ φ)‖≤K*dist θ φ^(α : ℝ) := by
    simp only [cartesianCircleTracePoint_complex]
    exact hholder hL hR hsmall hb hρ hα hα1 f hf centre θ φ (hout θ) (hout φ)
  obtain ⟨J,hJ0,hJ1,hJn⟩ := exists_cartesianCircleRadialTrace_c1Jet hα hα1.le hK
    (fun θ => (hreg θ).1) hgrad (fun θ => (hreg θ).2) hh
  refine ⟨J,hJ0,hJ1,?_,?_⟩
  · intro x
    rw [hJ0]
    exact cartesianCircleRadialTrace_eq_deriv (hreg (x : AddCircle (2*Real.pi))).1
  · simpa only [abs_of_nonneg hρ] using hJn

end Steklov.Realization.Analytic
