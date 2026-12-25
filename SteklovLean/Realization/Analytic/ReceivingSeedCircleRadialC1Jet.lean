module

public import SteklovLean.Realization.Analytic.PeriodizedSeedCircleRadialC1Jet
public import SteklovLean.Realization.Analytic.ReceivingSeedAngularMixedBounds

@[expose] public section

/-! Actual PHYSICAL receiving radial derivative of the FULL nonzero seed
as a genuine C¹,α circle jet. Source/receiver scale ratio retained. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory
local instance localInstance_ec8de1df_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledReceiving_seed_circle_radial_c1Jet :
    ∃ Hs Ks Kh : ℝ, 0≤Hs ∧ 0≤Ks ∧ 0≤Kh ∧
    ∀ {d k1 R S b : ℝ}, FilledRange d → d≤1/2 → 0<k1 → 0<R → 2*R<1 → R<b → 0≤S →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ (t0 : Set.Ici (filledDoublingA d)) (θ0 : ℝ) (base1 : ℝ×ℝ),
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
        (∀ θ, values J.val.1 θ=deriv (fun s => filledPhysicalPeriodizedSeed t0 θ0 R f
          (filledPhysicalRadialCurve k1 base1 θ s)) S) ∧
        (∀ θ, values J.val.2 θ=a*cartesianCircleMixedTrace (holeCartesianPeriodizedValue L R f)
          (Complex.equivRealProdCLM centre) ρ θ) ∧
        ‖J‖≤|a| *(max (max G (2*G+(H*ρ+G))) (max (H*ρ+G) ((K+7*H)*ρ+5*G))) := by
  obtain ⟨Hs,Ks,Kh,hHs,hKs,hKh,hbound⟩ := holeCartesianPeriodizedValue_circle_radial_c1Jet
  refine ⟨Hs,Ks,Kh,hHs,hKs,hKh,?_⟩
  intro d k1 R S b hd0 hd hk1 hR hsmall hb hS α hα hα1 f hf t0 θ0 base1 k0 a centre ρ L hout c C M K H G
  have hk0 := filledDoublingScale_pos hd0 hd t0.property
  obtain ⟨J,hJ0,hJ1,hJread,hJn⟩ := hbound
    (filledDoubling_physical_angular_period_ge_three hd0 hd t0) hR hsmall hb
    (mul_nonneg (div_nonneg hk0.le hk1.le) hS) hα hα1 f hf centre hout
  refine ⟨a • J,?_,?_,?_⟩
  · intro θ
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
    change a*values J.val.1 (x : AddCircle (2*Real.pi))=_
    rw [hJread]
    have he : (fun s => filledPhysicalPeriodizedSeed t0 θ0 R f
        (filledPhysicalRadialCurve k1 base1 (x : AddCircle (2*Real.pi)) s))=
        (fun s => holeCartesianPeriodizedValue L R f
          (Complex.equivRealProdCLM centre+realPolarPoint (a*s) x)) := by
      funext s
      simpa only [centre,ContinuousLinearEquiv.apply_symm_apply,L,k0,a] using
        congrFun (filledPhysicalPeriodizedSeed_receiving_circle_reading (S:=s) t0 θ0 k1 base1 f) x
    rw [he]
    simpa only [smul_eq_mul] using
      (deriv_comp_mul_left a (fun s => holeCartesianPeriodizedValue L R f
        (Complex.equivRealProdCLM centre+realPolarPoint s x)) S).symm
  · intro θ
    change a*values J.val.2 θ=_
    rw [hJ1]
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hJn (abs_nonneg a)

end Steklov.Realization.Analytic
