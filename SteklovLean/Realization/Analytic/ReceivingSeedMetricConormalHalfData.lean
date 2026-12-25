module

public import SteklovLean.Realization.Analytic.HalfDataOriginalNormBounds
public import SteklovLean.Realization.Analytic.NeckHalfC1Restriction
public import SteklovLean.Realization.Analytic.ReceivingSeedMetricConormalData

@[expose] public section

/-! True metric-conormal seed jets in the ORIGINAL half-data norm,
including norm-contracting restriction to BOTH half-circle endpoints. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_f2baacde_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_seed_metric_conormal_c1Jet_half_data :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d R S b : ℝ}, FilledRange d → d≤1/2 → 0<R → 2*R<1 → R<b → 0≤S → S≤1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ F : HalfMeanZeroC2Jet α,
      let f := (halfNeumannC2EvenExtension F.val).val
      let m := halfNeumannC2ExtensionConstant*‖F‖
      ∀ (t0 t1 : Set.Ici (filledDoublingA d)) (θ0 θ1 : ℝ),
      let k1 := filledDoublingScale d t1.val
      let base1 := (t1.val,θ1)
      let k0 := filledDoublingScale d t0.val
      let a := k0/k1
      let centre := Complex.equivRealProdCLM.symm (k0 • (base1-(t0.val,θ0)))
      let ρ := a*S
      let L := 2*Real.pi*k0
      (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
        b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*m/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*m)
      let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
      let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*m))
      let G := 4*holeSeedGradientBound α R b m
      ∃ J : CircleC1Jet α,
        (∀ θ, values J.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 base1 θ S
          (filledPhysicalPeriodizedSeed t0 θ0 R f)) ∧
        ‖J‖≤(4*S*(1+64*(1+2*Real.exp 2)*S))*(|a| *(max (max G (2*G+(H*ρ+G))) (max (H*ρ+G) ((K+7*H)*ρ+5*G)))) := by
  let Hs := filledReceiving_seed_metric_conormal_c1Jet_data.choose
  let Ks := filledReceiving_seed_metric_conormal_c1Jet_data.choose_spec.choose
  let Kh := filledReceiving_seed_metric_conormal_c1Jet_data.choose_spec.choose_spec.choose
  have hHs := filledReceiving_seed_metric_conormal_c1Jet_data.choose_spec.choose_spec.choose_spec.1
  have hKs := filledReceiving_seed_metric_conormal_c1Jet_data.choose_spec.choose_spec.choose_spec.2.1
  have hKh := filledReceiving_seed_metric_conormal_c1Jet_data.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d R S b hd0 hd hR hsmall hb hS hS1 α hα hα1 F f m t0 t1 θ0 θ1 k1 base1 k0 a centre ρ L hout c C M K H G
  exact filledReceiving_seed_metric_conormal_c1Jet_data.choose_spec.choose_spec.choose_spec.2.2.2
    hd0 hd hR hsmall hb hS hS1 hα hα1 f (halfMeanZeroC2_extension_mean_zero α F)
    m (norm_halfMeanZeroC2_even_extension_le F) t0 t1 θ0 θ1 hout

theorem filledReceiving_seed_half_metric_conormal_c1Jet_half_data :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d R S b : ℝ}, FilledRange d → d≤1/2 → 0<R → 2*R<1 → R<b → 0≤S → S≤1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ F : HalfMeanZeroC2Jet α,
      let f := (halfNeumannC2EvenExtension F.val).val
      let m := halfNeumannC2ExtensionConstant*‖F‖
      ∀ (t0 t1 : Set.Ici (filledDoublingA d)) (θ0 θ1 : ℝ),
      let k1 := filledDoublingScale d t1.val
      let base1 := (t1.val,θ1)
      let k0 := filledDoublingScale d t0.val
      let a := k0/k1
      let centre := Complex.equivRealProdCLM.symm (k0 • (base1-(t0.val,θ0)))
      let ρ := a*S
      let L := 2*Real.pi*k0
      (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
        b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*m/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*m)
      let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
      let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*m))
      let G := 4*holeSeedGradientBound α R b m
      ∃ J : HalfIntervalC1Jet α,
        (∀ θ, J.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 base1 (θ.val : AddCircle (2*Real.pi)) S
          (filledPhysicalPeriodizedSeed t0 θ0 R f)) ∧
        ‖J‖≤(4*S*(1+64*(1+2*Real.exp 2)*S))*(|a| *(max (max G (2*G+(H*ρ+G))) (max (H*ρ+G) ((K+7*H)*ρ+5*G)))) := by
  let Hs := filledReceiving_seed_metric_conormal_c1Jet_half_data.choose
  let Ks := filledReceiving_seed_metric_conormal_c1Jet_half_data.choose_spec.choose
  let Kh := filledReceiving_seed_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose
  have hHs := filledReceiving_seed_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.1
  have hKs := filledReceiving_seed_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.2.1
  have hKh := filledReceiving_seed_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d R S b hd0 hd hR hsmall hb hS hS1 α hα hα1 F f m t0 t1 θ0 θ1 k1 base1 k0 a centre ρ L hout c C M K H G
  obtain ⟨J,hJ,hJn⟩ := filledReceiving_seed_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.2
    hd0 hd hR hsmall hb hS hS1 hα hα1 F t0 t1 θ0 θ1 hout
  refine ⟨halfCircleC1RestrictionCLM α J,?_,(norm_halfCircleC1RestrictionCLM_apply_le α J).trans hJn⟩
  intro θ
  exact hJ (θ.val : AddCircle (2*Real.pi))

end Steklov.Realization.Analytic
