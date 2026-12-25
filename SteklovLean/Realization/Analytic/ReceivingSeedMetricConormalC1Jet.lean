module

public import SteklovLean.Realization.Analytic.ReceivingMetricConormalC1Jet
public import SteklovLean.Realization.Analytic.ReceivingSeedCircleRadialC1Jet
public import SteklovLean.Realization.Analytic.ReceivingSeedCircleRegularity

@[expose] public section

/-! Genuine C¹,α trace of the TRUE scaled METRIC conormal of the FULL
nonzero periodized seed, with actual one-sided cut derivative reading. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_ff91386b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_seed_circle_metric_conormal_c1Jet :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d R S b : ℝ}, FilledRange d → d≤1/2 → 0<R → 2*R<1 → R<b → 0≤S → S≤1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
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
      let C := Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3)
      let M := Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)
      let K := (4*C+8*M)*(2*ρ)^(α : ℝ)
      let H := 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖))
      let G := 4*holeSeedGradientBound α R b ‖f‖
      ∃ J : CircleC1Jet α,
        (∀ θ, values J.val.1 θ=filledPhysicalCutScaledConormalTrace d k1 base1 θ S
          (filledPhysicalPeriodizedSeed t0 θ0 R f)) ∧
        ‖J‖≤(4*S*(1+64*(1+2*Real.exp 2)*S))*(|a| *(max (max G (2*G+(H*ρ+G))) (max (H*ρ+G) ((K+7*H)*ρ+5*G)))) := by
  obtain ⟨Hs,Ks,Kh,hHs,hKs,hKh,hbound⟩ := filledReceiving_seed_circle_radial_c1Jet
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d R S b hd0 hd hR hsmall hb hS hS1 α hα hα1 f hf t0 t1 θ0 θ1 k1 base1 k0 a centre ρ L hout c C M K H G
  obtain ⟨J,hJ0,hJ1,hJn⟩ := hbound hd0 hd (filledDoublingScale_pos hd0 hd t1.property)
    hR hsmall hb hS hα hα1 f hf t0 θ0 base1 hout
  have hreg (θ : AddCircle (2*Real.pi)) :=
    filledPhysicalPeriodizedSeed_receiving_circle_contDiffAt hd0 hd hR hb t0 θ0 base1 f hout θ
  refine ⟨filledReceivingMetricConormalC1Jet hd0 hd t1 hS hS1 hα1.le J,?_,?_⟩
  · intro θ
    exact filledReceivingMetricConormalC1Jet_actual hd0 hd t1 hS hS1 hα1.le J θ1 hJ0
      (fun ψ => (hreg ψ).differentiableAt (by norm_num)) θ
  · exact (norm_filledReceivingMetricConormalC1Jet_le hd0 hd t1 hS hS1 hα1.le J).trans
      (mul_le_mul_of_nonneg_left hJn (by positivity))

end Steklov.Realization.Analytic
