module

public import SteklovLean.Realization.Analytic.ReceivingCompleteHalfC2Jet
public import SteklovLean.Realization.Analytic.ReceivingCompleteHalfMetricConormalC1Jet

@[expose] public section

/-! Simultaneous complete value/conormal traces with explicit original-data
seed coefficients and the SAME correction budget. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_6fd8f6eb_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def receivingHalfSeedValueC2BudgetWith (α : ℝ≥0) (Hs Ks Kh R b ρ m : ℝ) : ℝ :=
  let c := min b (1/2)
  let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*m/(c^(α : ℝ)*c^3)
  let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*m)
  let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
  let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*m))
  let G := 4*holeSeedGradientBound α R b m
  let V := holeExteriorSeedValueBound α R b m
  max V (max (G*ρ) (max (H*ρ^2+G*ρ) ((K+7*H)*ρ^2+5*G*ρ)))

def receivingHalfSeedConormalC1BudgetWith (α : ℝ≥0) (Hs Ks Kh R b a S m : ℝ) : ℝ :=
  let ρ := a*S
  let c := min b (1/2)
  let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*m/(c^(α : ℝ)*c^3)
  let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*m)
  let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
  let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*m))
  let G := 4*holeSeedGradientBound α R b m
  (4*S*(1+64*(1+2*Real.exp 2)*S))*(|a| *(max (max G (2*G+(H*ρ+G))) (max (H*ρ+G) ((K+7*H)*ρ+5*G))))

theorem exists_receivingHalf_value_budget_constants :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d δ R S b : ℝ} (hd0 : FilledRange d) (hd : d≤1/2),
      ∀ (hδ : 0≤δ) (hδ1 : δ≤1), 0<R → 2*R<1 → R<b →
      ∀ (hS : 0≤S) (hS1 : S≤1),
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
      let centre := Complex.equivRealProdCLM.symm (k0 • (base1-(t0.val,θ0)))
      let ρ := (k0/k1)*S
      let L := 2*Real.pi*k0
      (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
        b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let W := filledNativeHalfCutValueErrorJet hd0 hd
        hα hα1.le hδ hδ1 C0 U hRobin
        (filledDoublingScale_pos hd0 hd t1.property)
        (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property))
        hS hS1 θ1
      ∃ J : HalfIntervalC2Jet α,
        (∀ θ, J.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C0 U
          (filledPhysicalRadialCurve k1 base1 (θ.val : AddCircle (2*Real.pi)) S)) ∧
        ‖J‖≤receivingHalfSeedValueC2BudgetWith α Hs Ks Kh R b ρ m+‖W‖ := by
  simpa only [receivingHalfSeedValueC2BudgetWith] using filledReceiving_complete_half_c2Jet_half_data

theorem exists_receivingHalf_conormal_budget_constants :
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
      let E := receivingNativeHalfConormalJet hd0 hd hα hα1.le hδ hδ1 C0 U hRobin t1 θ1 hS.le hS1
      ∃ J : HalfIntervalC1Jet α,
        (∀ θ, J.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 base1 (θ.val : AddCircle (2*Real.pi)) S
          (filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C0 U)) ∧
        ‖J‖≤‖E‖+receivingHalfSeedConormalC1BudgetWith α Hs Ks Kh R b a S m := by
  simpa only [receivingHalfSeedConormalC1BudgetWith] using filledReceiving_complete_half_metric_conormal_c1Jet_half_data


theorem exists_norm_budget_pair {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {P : X→Prop} {Q : Y→Prop} {A D w e B : ℝ}
    (hV : ∃ V, P V ∧ ‖V‖≤A+w) (hN : ∃ N, Q N ∧ ‖N‖≤e+D) (hB : w+e≤B) :
    ∃ V N, P V ∧ Q N ∧ ‖V‖+‖N‖≤A+D+B := by
  obtain ⟨V,hV,hVn⟩ := hV
  obtain ⟨N,hN,hNn⟩ := hN
  refine ⟨V,N,hV,hN,?_⟩
  linarith only [hVn,hNn,hB]


def receivingHalfValueHs : ℝ := exists_receivingHalf_value_budget_constants.choose

def receivingHalfValueKs : ℝ := exists_receivingHalf_value_budget_constants.choose_spec.choose

def receivingHalfValueKh : ℝ := exists_receivingHalf_value_budget_constants.choose_spec.choose_spec.choose

def receivingHalfConormalHs : ℝ := exists_receivingHalf_conormal_budget_constants.choose

def receivingHalfConormalKs : ℝ := exists_receivingHalf_conormal_budget_constants.choose_spec.choose

def receivingHalfConormalKh : ℝ := exists_receivingHalf_conormal_budget_constants.choose_spec.choose_spec.choose

theorem receivingHalfValueHs_nonneg : 0≤receivingHalfValueHs :=
  exists_receivingHalf_value_budget_constants.choose_spec.choose_spec.choose_spec.1

theorem receivingHalfValueKs_nonneg : 0≤receivingHalfValueKs :=
  exists_receivingHalf_value_budget_constants.choose_spec.choose_spec.choose_spec.2.1

theorem receivingHalfValueKh_nonneg : 0≤receivingHalfValueKh :=
  exists_receivingHalf_value_budget_constants.choose_spec.choose_spec.choose_spec.2.2.1

theorem receivingHalfConormalHs_nonneg : 0≤receivingHalfConormalHs :=
  exists_receivingHalf_conormal_budget_constants.choose_spec.choose_spec.choose_spec.1

theorem receivingHalfConormalKs_nonneg : 0≤receivingHalfConormalKs :=
  exists_receivingHalf_conormal_budget_constants.choose_spec.choose_spec.choose_spec.2.1

theorem receivingHalfConormalKh_nonneg : 0≤receivingHalfConormalKh :=
  exists_receivingHalf_conormal_budget_constants.choose_spec.choose_spec.choose_spec.2.2.1

theorem receivingHalf_value_constants_spec :
    ∀ {d δ R S b : ℝ} (hd0 : FilledRange d) (hd : d≤1/2),
      ∀ (hδ : 0≤δ) (hδ1 : δ≤1), 0<R → 2*R<1 → R<b →
      ∀ (hS : 0≤S) (hS1 : S≤1),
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
      let centre := Complex.equivRealProdCLM.symm (k0 • (base1-(t0.val,θ0)))
      let ρ := (k0/k1)*S
      let L := 2*Real.pi*k0
      (∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
        b≤‖centre+holePolarPoint ρ 1 θ+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I‖) →
      let W := filledNativeHalfCutValueErrorJet hd0 hd
        hα hα1.le hδ hδ1 C0 U hRobin
        (filledDoublingScale_pos hd0 hd t1.property)
        (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property))
        hS hS1 θ1
      ∃ J : HalfIntervalC2Jet α,
        (∀ θ, J.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C0 U
          (filledPhysicalRadialCurve k1 base1 (θ.val : AddCircle (2*Real.pi)) S)) ∧
        ‖J‖≤receivingHalfSeedValueC2BudgetWith α receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh R b ρ m+‖W‖ := by
  intro d δ R S b hd0 hd hδ hδ1 hR hsmall hb hS hS1 α hα hα1 F f m t0 t1 hcentre1 θ0 θ1 C0 U hRobin k1 base1 k0 centre ρ L hout W
  exact exists_receivingHalf_value_budget_constants.choose_spec.choose_spec.choose_spec.2.2.2
    hd0 hd hδ hδ1 hR hsmall hb hS hS1 hα hα1 F t0 t1 hcentre1 θ0 θ1 C0 U hRobin hout

theorem receivingHalf_conormal_constants_spec :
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
      let E := receivingNativeHalfConormalJet hd0 hd hα hα1.le hδ hδ1 C0 U hRobin t1 θ1 hS.le hS1
      ∃ J : HalfIntervalC1Jet α,
        (∀ θ, J.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 base1 (θ.val : AddCircle (2*Real.pi)) S
          (filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C0 U)) ∧
        ‖J‖≤‖E‖+receivingHalfSeedConormalC1BudgetWith α receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh R b a S m := by
  intro d δ R S b hd0 hd hδ hδ1 hR hsmall hb hS hS1 α hα hα1 F f m t0 t1 hcentre1 θ0 θ1 C0 U hRobin k1 base1 k0 a centre ρ L hout E
  exact exists_receivingHalf_conormal_budget_constants.choose_spec.choose_spec.choose_spec.2.2.2
    hd0 hd hδ hδ1 hR hsmall hb hS hS1 hα hα1 F t0 t1 hcentre1 θ0 θ1 C0 U hRobin hout

theorem receivingHalf_full_trace_constants_spec :
      ∀ {d δ R S b : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hR : 0<R) (hsmall : 2*R<1) (hb : R<b) (hS : 0<S) (hS1 : S≤1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (F : HalfMeanZeroC2Jet α)
    (t0 t1 : Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d) (θ0 θ1 : ℝ)
    (C0 : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C0 U θ=0),
      ∀ (hout : ∀ (θ : AddCircle (2*Real.pi)) (n : ℤ),
      b≤‖(Complex.equivRealProdCLM.symm (filledDoublingScale d t0.val • ((t1.val,θ1)-(t0.val,θ0))))+holePolarPoint ((filledDoublingScale d t0.val/filledDoublingScale d t1.val)*S) 1 θ+(((n : ℝ)*(2*Real.pi*(filledDoublingScale d t0.val)) : ℝ) : ℂ)*Complex.I‖)
    {B : ℝ} (hB : ‖filledNativeHalfCutValueErrorJet hd0 hd hα hα1.le hδ hδ1 C0 U hRobin
  (filledDoublingScale_pos hd0 hd t1.property)
  (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)) hS.le hS1 θ1‖+‖receivingNativeHalfConormalJet hd0 hd hα hα1.le hδ hδ1 C0 U hRobin t1 θ1 hS.le hS1‖≤B),
    ∃ (V : HalfIntervalC2Jet α) (N : HalfIntervalC1Jet α),
      (∀ θ, V.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R ((halfNeumannC2EvenExtension F.val).val) C0 U
        (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) S)) ∧
      (∀ θ, N.val.1 θ=filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t1.val) (t1.val,θ1) (θ.val : AddCircle (2*Real.pi)) S
        (filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R ((halfNeumannC2EvenExtension F.val).val) C0 U)) ∧
      ‖V‖+‖N‖≤receivingHalfSeedValueC2BudgetWith α receivingHalfValueHs receivingHalfValueKs receivingHalfValueKh R b ((filledDoublingScale d t0.val/filledDoublingScale d t1.val)*S) (halfNeumannC2ExtensionConstant*‖F‖)+
        receivingHalfSeedConormalC1BudgetWith α receivingHalfConormalHs receivingHalfConormalKs receivingHalfConormalKh R b (filledDoublingScale d t0.val/filledDoublingScale d t1.val) S (halfNeumannC2ExtensionConstant*‖F‖)+B := by
  intro d δ R S b α hd0 hd hδ hδ1 hR hsmall hb hS hS1 hα hα1 F t0 t1 hcentre1 θ0 θ1 C0 U hRobin hout B hB
  have hv := receivingHalf_value_constants_spec
    hd0 hd hδ hδ1 hR hsmall hb hS.le hS1 hα hα1 F t0 t1 hcentre1 θ0 θ1 C0 U hRobin hout
  have hn := receivingHalf_conormal_constants_spec
    hd0 hd hδ hδ1 hR hsmall hb hS hS1 hα hα1 F t0 t1 hcentre1 θ0 θ1 C0 U hRobin hout
  exact exists_norm_budget_pair hv hn hB

end Steklov.Realization.Analytic
