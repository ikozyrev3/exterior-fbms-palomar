module

public import SteklovLean.Realization.Analytic.ReceivingSeedCircleC2Jet

@[expose] public section

/-! Full compatible receiving seed C²,α norm in an explicit source-data budget. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_80d8e586_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_seed_circle_c2Jet_data :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d k1 R S b : ℝ}, FilledRange d → d≤1/2 → 0<k1 → 0<R → 2*R<1 → R<b → 0≤S →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ m : ℝ, ‖f‖≤m →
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
  obtain ⟨Hs,Ks,Kh,hHs,hKs,hKh,hbound⟩ := filledReceiving_seed_circle_c2Jet
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d k1 R S b hd0 hd hk1 hR hsmall hb hS α hα hα1 f hf m hm t0 θ0 base1 k0 centre ρ L hout c C M K H G V
  obtain ⟨J,hJ0,hJ1,hJ2,hJn⟩ := hbound hd0 hd hk1 hR hsmall hb hS hα hα1 f hf t0 θ0 base1 hout
  refine ⟨J,hJ0,hJ1,hJ2,hJn.trans ?_⟩
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hb0 := hR.trans hb
  have hc : 0<c := lt_min hb0 (by norm_num)
  have hρ : 0≤ρ := mul_nonneg (div_nonneg (filledDoublingScale_pos hd0 hd t0.property).le hk1.le) hS
  have hH : 4*(Hs*(1+1/b^3)*(poissonC2HolderConstant α*R*‖f‖))≤H := by
    dsimp only [H]
    gcongr
  have hG : 4*holeSeedGradientBound α R b ‖f‖≤G :=
    mul_le_mul_of_nonneg_left (holeSeedGradientBound_data_norm_le hα hR.le hb0.le hm) (by norm_num)
  have hV : holeExteriorSeedValueBound α R b ‖f‖≤V :=
    holeExteriorSeedValueBound_data_norm_le hR.le hb0.le hm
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
  exact max_le_max hV (max_le_max (mul_le_mul_of_nonneg_right hG hρ)
    (max_le_max (add_le_add (mul_le_mul_of_nonneg_right hH (sq_nonneg ρ))
      (mul_le_mul_of_nonneg_right hG hρ))
      (add_le_add (mul_le_mul_of_nonneg_right (add_le_add hK
        (mul_le_mul_of_nonneg_left hH (by norm_num))) (sq_nonneg ρ))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) hρ))))

end Steklov.Realization.Analytic
