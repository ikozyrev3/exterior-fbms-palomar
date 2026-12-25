module

public import SteklovLean.Realization.Analytic.HalfDataOriginalNormBounds
public import SteklovLean.Realization.Analytic.ReceivingSeedCircleC2Data

@[expose] public section

/-! Receiving-circle and CLOSED half-circle C²,α seed traces measured
entirely in the ORIGINAL mean-zero half-data norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_81be4e67_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_seed_circle_c2Jet_half_data :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d k1 R S b : ℝ}, FilledRange d → d≤1/2 → 0<k1 → 0<R → 2*R<1 → R<b → 0≤S →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ F : HalfMeanZeroC2Jet α,
      let f := (halfNeumannC2EvenExtension F.val).val
      let m := halfNeumannC2ExtensionConstant*‖F‖
      ∀ (t0 : Set.Ici (filledDoublingA d)) (θ0 : ℝ) (base1 : ℝ×ℝ),
      let k0 := filledDoublingScale d t0.val
      let centre := Complex.equivRealProdCLM.symm (k0 • (base1-(t0.val,θ0)))
      let ρ := (k0/k1)*S
      let L := 2*Real.pi*k0
      (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
        b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*m/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*m)
      let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
      let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*m))
      let G := 4*holeSeedGradientBound α R b m
      let V := holeExteriorSeedValueBound α R b m
      ∃ J : CircleC2Jet α,
        (∀ θ, J.val.1 θ=filledPhysicalPeriodizedSeed t0 θ0 R f
          (filledPhysicalRadialCurve k1 base1 θ S)) ∧
        (∀ θ, J.val.2.1 θ=cartesianCircleTraceFirst (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        (∀ θ, values J.val.2.2 θ=cartesianCircleTraceSecond (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        ‖J‖≤max V (max (G*ρ) (max (H*ρ^2+G*ρ) ((K+7*H)*ρ^2+5*G*ρ))) := by
  let Hs := filledReceiving_seed_circle_c2Jet_data.choose
  let Ks := filledReceiving_seed_circle_c2Jet_data.choose_spec.choose
  let Kh := filledReceiving_seed_circle_c2Jet_data.choose_spec.choose_spec.choose
  have hHs := filledReceiving_seed_circle_c2Jet_data.choose_spec.choose_spec.choose_spec.1
  have hKs := filledReceiving_seed_circle_c2Jet_data.choose_spec.choose_spec.choose_spec.2.1
  have hKh := filledReceiving_seed_circle_c2Jet_data.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d k1 R S b hd0 hd hk1 hR hsmall hb hS α hα hα1 F f m t0 θ0 base1 k0 centre ρ L hout c C M K H G V
  exact filledReceiving_seed_circle_c2Jet_data.choose_spec.choose_spec.choose_spec.2.2.2 hd0 hd hk1 hR hsmall hb hS hα hα1 f
    (halfMeanZeroC2_extension_mean_zero α F) m (norm_halfMeanZeroC2_even_extension_le F)
    t0 θ0 base1 hout

theorem filledReceiving_seed_half_c2Jet_half_data :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d k1 R S b : ℝ}, FilledRange d → d≤1/2 → 0<k1 → 0<R → 2*R<1 → R<b → 0≤S →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ F : HalfMeanZeroC2Jet α,
      let f := (halfNeumannC2EvenExtension F.val).val
      let m := halfNeumannC2ExtensionConstant*‖F‖
      ∀ (t0 : Set.Ici (filledDoublingA d)) (θ0 : ℝ) (base1 : ℝ×ℝ),
      let k0 := filledDoublingScale d t0.val
      let centre := Complex.equivRealProdCLM.symm (k0 • (base1-(t0.val,θ0)))
      let ρ := (k0/k1)*S
      let L := 2*Real.pi*k0
      (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
        b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*m/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*m)
      let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
      let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*m))
      let G := 4*holeSeedGradientBound α R b m
      let V := holeExteriorSeedValueBound α R b m
      ∃ J : HalfIntervalC2Jet α,
        (∀ θ, J.val.1 θ=filledPhysicalPeriodizedSeed t0 θ0 R f
          (filledPhysicalRadialCurve k1 base1 (θ.val : AddCircle (2*Real.pi)) S)) ∧
        (∀ θ, J.val.2.1 θ=cartesianCircleTraceFirst (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ (θ.val : AddCircle (2*Real.pi))) ∧
        (∀ θ, values J.val.2.2 θ=cartesianCircleTraceSecond (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ (θ.val : AddCircle (2*Real.pi))) ∧
        ‖J‖≤max V (max (G*ρ) (max (H*ρ^2+G*ρ) ((K+7*H)*ρ^2+5*G*ρ))) := by
  let Hs := filledReceiving_seed_circle_c2Jet_half_data.choose
  let Ks := filledReceiving_seed_circle_c2Jet_half_data.choose_spec.choose
  let Kh := filledReceiving_seed_circle_c2Jet_half_data.choose_spec.choose_spec.choose
  have hHs := filledReceiving_seed_circle_c2Jet_half_data.choose_spec.choose_spec.choose_spec.1
  have hKs := filledReceiving_seed_circle_c2Jet_half_data.choose_spec.choose_spec.choose_spec.2.1
  have hKh := filledReceiving_seed_circle_c2Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d k1 R S b hd0 hd hk1 hR hsmall hb hS α hα hα1 F f m t0 θ0 base1 k0 centre ρ L hout c C M K H G V
  obtain ⟨J,hJ0,hJ1,hJ2,hJn⟩ := filledReceiving_seed_circle_c2Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.2 hd0 hd hk1 hR hsmall hb hS hα hα1 F t0 θ0 base1 hout
  refine ⟨halfCircleC2RestrictionCLM α J,?_,?_,?_,
    (norm_halfCircleC2RestrictionCLM_apply_le α J).trans hJn⟩
  · intro θ
    exact hJ0 (θ.val : AddCircle (2*Real.pi))
  · intro θ
    exact hJ1 (θ.val : AddCircle (2*Real.pi))
  · intro θ
    exact hJ2 (θ.val : AddCircle (2*Real.pi))

end Steklov.Realization.Analytic
