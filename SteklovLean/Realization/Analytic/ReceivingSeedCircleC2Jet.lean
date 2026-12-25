module

public import SteklovLean.Realization.Analytic.PeriodizedSeedCircleC2Jet
public import SteklovLean.Realization.Analytic.ReceivingSeedAngularMixedBounds

@[expose] public section

/-! Actual filled receiving-circle value trace, with a compatible C²,α jet.
Source and receiving scales and the full periodic exterior condition are explicit. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_79fece9b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_seed_circle_c2Jet :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d k1 R S b : ℝ}, FilledRange d → d≤1/2 → 0<k1 → 0<R → 2*R<1 → R<b → 0≤S →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ (t0 : Set.Ici (filledDoublingA d)) (θ0 : ℝ) (base1 : ℝ×ℝ),
      let k0 := filledDoublingScale d t0.val
      let centre := Complex.equivRealProdCLM.symm (k0 • (base1-(t0.val,θ0)))
      let ρ := (k0/k1)*S
      let L := 2*Real.pi*k0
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
        (∀ θ, J.val.1 θ=filledPhysicalPeriodizedSeed t0 θ0 R f
          (filledPhysicalRadialCurve k1 base1 θ S)) ∧
        (∀ θ, J.val.2.1 θ=cartesianCircleTraceFirst (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        (∀ θ, values J.val.2.2 θ=cartesianCircleTraceSecond (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        ‖J‖≤max V (max (G*ρ) (max (H*ρ^2+G*ρ) ((K+7*H)*ρ^2+5*G*ρ))) := by
  obtain ⟨Hs,Ks,Kh,hHs,hKs,hKh,hbound⟩ := holeCartesianPeriodizedValue_circle_c2Jet
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d k1 R S b hd0 hd hk1 hR hsmall hb hS α hα hα1 f hf t0 θ0 base1 k0 centre ρ L hout c C M K H G V
  have hk0 := filledDoublingScale_pos hd0 hd t0.property
  obtain ⟨J,hJ0,hJ1,hJ2,hJn⟩ := hbound
    (filledDoubling_physical_angular_period_ge_three hd0 hd t0) hR hsmall hb
    (mul_nonneg (div_nonneg hk0.le hk1.le) hS) hα hα1 f hf centre hout
  refine ⟨J,?_,hJ1,hJ2,hJn⟩
  intro θ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [hJ0]
  have hp := cartesianCircleTracePoint_complex centre ρ (x : AddCircle (2*Real.pi))
  rw [cartesianCircleTracePoint_real] at hp
  rw [← hp]
  simpa only [centre,ContinuousLinearEquiv.apply_symm_apply,ρ,L,k0] using
    (congrFun (filledPhysicalPeriodizedSeed_receiving_circle_reading t0 θ0 k1 base1 f) x).symm

end Steklov.Realization.Analytic
