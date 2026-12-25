module

public import SteklovLean.Realization.Analytic.ReceivingHalfNonzeroSeedIdentity
public import SteklovLean.Realization.Analytic.ReceivingSeedMetricConormalHalfData

@[expose] public section

/-! Compatible TRUE metric-conormal C¹,α trace of the SAME complete lift,
including the NONZERO seed and the SAME solved correction at BOTH corners. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_6dbdb7f0_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_complete_half_metric_conormal_c1Jet_half_data :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d δ R S b : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
      (hδ : 0≤δ) (hδ1 : δ≤1), 0<R → 2*R<1 → R<b →
      ∀ (hS : 0<S) (hS1 : S≤1),
      ∀ {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1),
      ∀ F : HalfMeanZeroC2Jet α,
      let f := (halfNeumannC2EvenExtension F.val).val
      let m := halfNeumannC2ExtensionConstant*‖F‖
      ∀ (t0 t1 : Set.Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d) (θ0 θ1 : ℝ)
        (C0 : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
        (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C0 U θ=0),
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
      let E := receivingNativeHalfConormalJet hd0 hd hα hα1.le hδ hδ1 C0 U hRobin t1 θ1 hS.le hS1
      ∃ J : HalfIntervalC1Jet α,
        (∀ θ, J.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 base1 (θ.val : AddCircle (2*Real.pi)) S
          (filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C0 U)) ∧
        ‖J‖≤‖E‖+(4*S*(1+64*(1+2*Real.exp 2)*S))*(|a| *(max (max G (2*G+(H*ρ+G))) (max (H*ρ+G) ((K+7*H)*ρ+5*G)))) := by
  let Hs := filledReceiving_seed_half_metric_conormal_c1Jet_half_data.choose
  let Ks := filledReceiving_seed_half_metric_conormal_c1Jet_half_data.choose_spec.choose
  let Kh := filledReceiving_seed_half_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose
  have hHs := filledReceiving_seed_half_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.1
  have hKs := filledReceiving_seed_half_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.2.1
  have hKh := filledReceiving_seed_half_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d δ R S b hd0 hd hδ hδ1 hR hsmall hb hS hS1 α hα hα1 F f m t0 t1 hcentre1 θ0 θ1 C0 U hRobin k1 base1 k0 a centre ρ L hout c C M K H G E
  obtain ⟨J,hJ,hJn⟩ := filledReceiving_seed_half_metric_conormal_c1Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.2
    hd0 hd hR hsmall hb hS.le hS1 hα hα1 F t0 t1 θ0 θ1 hout
  have hjn : ‖J‖≤(4*S*(1+64*(1+2*Real.exp 2)*S))*(|a| *(max (max G (2*G+(H*ρ+G)))
      (max (H*ρ+G) ((K+7*H)*ρ+5*G)))) := hJn
  refine ⟨E+J,?_,(norm_add_le E J).trans (add_le_add le_rfl hjn)⟩
  intro x
  have hex (n : ℤ) : R<‖(⟨k0*((filledPhysicalRadialCurve k1 base1 (x.val : AddCircle (2*Real.pi)) S).1-t0.val),
      k0*((filledPhysicalRadialCurve k1 base1 (x.val : AddCircle (2*Real.pi)) S).2-θ0)⟩ : ℂ)+
      (((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖ := by
    have he := receivingCircle_source_point k0 k1 S (t0.val,θ0) base1 (x.val : AddCircle (2*Real.pi))
    change (⟨k0*((filledPhysicalRadialCurve k1 base1 (x.val : AddCircle (2*Real.pi)) S).1-t0.val),
      k0*((filledPhysicalRadialCurve k1 base1 (x.val : AddCircle (2*Real.pi)) S).2-θ0)⟩ : ℂ)=_ at he
    rw [he]
    exact hb.trans_le (hout (x.val : AddCircle (2*Real.pi)) n)
  change E.val.1 x+J.val.1 x=_
  rw [hJ]
  exact (receivingNativeHalfJets_same_lift_with_seed hd0 hd hα hα1.le hδ hδ1 C0 U hRobin
    t0 t1 hcentre1 θ0 θ1 f hR hS hS1 x hex).2

end Steklov.Realization.Analytic
