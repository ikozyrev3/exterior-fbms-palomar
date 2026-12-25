module

public import SteklovLean.Realization.Analytic.ReceivingSeedMetricConormalC1Jet

@[expose] public section

/-! True metric-conormal C¹,α trace norm with an explicit source-data budget. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_34321e5c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_seed_metric_conormal_c1Jet_data :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d R S b : ℝ}, FilledRange d → d≤1/2 → 0<R → 2*R<1 → R<b → 0≤S → S≤1 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ m : ℝ, ‖f‖≤m →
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
  obtain ⟨Hs,Ks,Kh,hHs,hKs,hKh,hbound⟩ := filledReceiving_seed_circle_metric_conormal_c1Jet
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d R S b hd0 hd hR hsmall hb hS hS1 α hα hα1 f hf m hm t0 t1 θ0 θ1 k1 base1 k0 a centre ρ L hout c C M K H G
  obtain ⟨J,hJ0,hJn⟩ := hbound hd0 hd hR hsmall hb hS hS1 hα hα1 f hf t0 t1 θ0 θ1 hout
  refine ⟨J,hJ0,hJn.trans ?_⟩
  have hk1 := filledDoublingScale_pos hd0 hd t1.property
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hb0 := hR.trans hb
  have hc : 0<c := lt_min hb0 (by norm_num)
  have hρ : 0≤ρ := mul_nonneg (div_nonneg (filledDoublingScale_pos hd0 hd t0.property).le hk1.le) hS
  have hH : 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖))≤H := by
    dsimp only [H]
    gcongr
  have hG : 4*holeSeedGradientBound α R b ‖f‖≤G :=
    mul_le_mul_of_nonneg_left (holeSeedGradientBound_data_norm_le hα hR.le hb0.le hm) (by norm_num)
  have hC : Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3)≤C := by
    dsimp only [C]
    gcongr
  have hM : Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)≤M := by
    dsimp only [M]
    gcongr
  have hK : (4*(Kh*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3))+
      8*(Ks*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖)))*(2*ρ)^(α : ℝ)≤K := by
    dsimp only [K]
    gcongr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
  apply max_le_max
  · exact max_le_max hG (add_le_add (mul_le_mul_of_nonneg_left hG (by norm_num))
      (add_le_add (mul_le_mul_of_nonneg_right hH hρ) hG))
  · exact max_le_max (add_le_add (mul_le_mul_of_nonneg_right hH hρ) hG)
      (add_le_add (mul_le_mul_of_nonneg_right (add_le_add hK
        (mul_le_mul_of_nonneg_left hH (by norm_num))) hρ)
        (mul_le_mul_of_nonneg_left hG (by norm_num)))

end Steklov.Realization.Analytic
