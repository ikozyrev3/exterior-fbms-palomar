module

public import SteklovLean.Realization.Analytic.FilledNativeHalfCutErrorJets
public import SteklovLean.Realization.Analytic.ReceivingSeedCircleC2HalfData

@[expose] public section

/-! Genuine compatible C²,α VALUE trace of the SAME complete lift,
including its NONZERO seed and the SAME solved correction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_5b542241_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_half_seed_add_correction {d δ R S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C0 : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C0 U θ=0)
    (t0 t1 : Set.Ici (filledDoublingA d)) (hcentre1 : t1.val=filledDoublingA d)
    (θ0 θ1 : ℝ) (f : CircleC2Jet α) (hS : 0≤S) (hS1 : S≤1)
    (J : HalfIntervalC2Jet α)
    (hJ : ∀ x, J.val.1 x=filledPhysicalPeriodizedSeed t0 θ0 R f
      (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1)
        (x.val : AddCircle (2*Real.pi)) S)) :
    let W := filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C0 U hRobin
      (filledDoublingScale_pos hd0 hd t1.property)
      (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)) hS hS1 θ1
    ∀ x, (J+W).val.1 x=filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C0 U
      (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1)
        (x.val : AddCircle (2*Real.pi)) S) := by
  intro W x
  have hw := filledNativeHalfCutValueErrorJet_reading hd0 hd hα hα1 hδ hδ1 C0 U hRobin
    (filledDoublingScale_pos hd0 hd t1.property)
    (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)) hS hS1 θ1 x
  change W.val.1 x= -filledNativeOmegaCorrection hd hα1 hδ hδ1 C0 U
    (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (filledDoublingA d,θ1)
      (x.val : AddCircle (2*Real.pi)) S) at hw
  have he : (filledDoublingA d,θ1)=(t1.val,θ1) := Prod.ext hcentre1.symm rfl
  rw [he] at hw
  change J.val.1 x+W.val.1 x=_
  rw [hJ,hw]
  unfold filledPeriodizedHomogeneousSeed
  ring

theorem filledReceiving_complete_half_c2Jet_half_data :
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
      let c := min b (1/2)
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*m/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*m)
      let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
      let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*m))
      let G := 4*holeSeedGradientBound α R b m
      let V := holeExteriorSeedValueBound α R b m
      let W := filledNativeHalfCutValueErrorJet hd0 hd
        hα hα1.le hδ hδ1 C0 U hRobin
        (filledDoublingScale_pos hd0 hd t1.property)
        (le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property))
        hS hS1 θ1
      ∃ J : HalfIntervalC2Jet α,
        (∀ θ, J.val.1 θ=filledPeriodizedHomogeneousSeed hd hα1.le hδ hδ1 t0 θ0 R f C0 U
          (filledPhysicalRadialCurve k1 base1 (θ.val : AddCircle (2*Real.pi)) S)) ∧
        ‖J‖≤max V (max (G*ρ) (max (H*ρ^2+G*ρ) ((K+7*H)*ρ^2+5*G*ρ)))+‖W‖ := by
  let Hs := filledReceiving_seed_half_c2Jet_half_data.choose
  let Ks := filledReceiving_seed_half_c2Jet_half_data.choose_spec.choose
  let Kh := filledReceiving_seed_half_c2Jet_half_data.choose_spec.choose_spec.choose
  have hHs := filledReceiving_seed_half_c2Jet_half_data.choose_spec.choose_spec.choose_spec.1
  have hKs := filledReceiving_seed_half_c2Jet_half_data.choose_spec.choose_spec.choose_spec.2.1
  have hKh := filledReceiving_seed_half_c2Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.1
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d δ R S b hd0 hd hδ hδ1 hR hsmall hb hS hS1 α hα hα1 F f m t0 t1 hcentre1 θ0 θ1 C0 U hRobin k1 base1 k0 centre ρ L hout c C M K H G V W
  obtain ⟨J,hJ0,hJ1,hJ2,hJn⟩ :=
    filledReceiving_seed_half_c2Jet_half_data.choose_spec.choose_spec.choose_spec.2.2.2
      hd0 hd (filledDoublingScale_pos hd0 hd t1.property) hR hsmall hb hS hα hα1 F t0 θ0 base1 hout
  have hjn : ‖J‖≤max V (max (G*ρ) (max (H*ρ^2+G*ρ) ((K+7*H)*ρ^2+5*G*ρ))) := hJn
  refine ⟨J+W,?_,(norm_add_le J W).trans (add_le_add hjn le_rfl)⟩
  exact filledReceiving_half_seed_add_correction hd0 hd hα hα1.le hδ hδ1 C0 U hRobin
    t0 t1 hcentre1 θ0 θ1 f hS hS1 J hJ0

end Steklov.Realization.Analytic
