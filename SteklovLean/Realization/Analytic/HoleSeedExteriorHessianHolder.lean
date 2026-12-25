module

public import SteklovLean.Realization.Analytic.AnnularZeroHolderLowerRadius
public import SteklovLean.Realization.Analytic.CutoffExteriorHessianHolder
public import SteklovLean.Realization.Analytic.HoleSeedExteriorHessianBound
public import SteklovLean.Realization.Analytic.NormedAnnularHolderGluing
public import SteklovLean.Realization.Analytic.PeriodizedClosedUnitMatching
public import SteklovLean.Realization.Analytic.PoissonExteriorHessianHolder

@[expose] public section

/-! Genuine global two-point Holder bound for the ACTUAL cutoff Hessian,
with any small exterior radius and all pairs crossing cutoff interfaces. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_a3d278d4_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeFixedCutoff_lower_exterior_hessian_holder :
    ∃ K : ℝ, 0≤K ∧ ∀ {R b : ℝ}, 0<R → 2*R<1 → R≤b → b≤1/2 →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ p q : ℂ, b≤‖p‖ → b≤‖q‖ →
      ‖holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM p)-
        holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM q)‖≤
        (K*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(b^(α : ℝ)*b^3))*dist p q^(α : ℝ) := by
  obtain ⟨K0,hK0,houter⟩ := holeFixedCutoff_exterior_unit_hessian_holder
  let M := max 6291456 K0
  have hM : 0≤M := (by norm_num : (0 : ℝ)≤6291456).trans (le_max_left _ _)
  refine ⟨3*M,by positivity,?_⟩
  intro R b hR hsmall hb hbhalf α hα hα1 f hf p q hp hq
  have hb0 := hR.trans_le hb
  have hb1 : b≤1 := by linarith
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  let A := (1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖
  let D := b^(α : ℝ)*b^3
  let C := M*A/D
  let F := fun z : ℂ => holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM z)
  have hA : 0≤A := by dsimp only [A]; positivity
  have hD : 0<D := mul_pos (Real.rpow_pos_of_pos hb0 _) (pow_pos hb0 3)
  have hD1 : D≤1 := by
    have hpw := Real.rpow_le_one hb0.le hb1 α.coe_nonneg
    have hcube : b^3≤1 := by
      calc
        _ ≤ (1 : ℝ)^3 := by gcongr
        _ = _ := by norm_num
    have hm := mul_le_mul hpw hcube (pow_nonneg hb0.le 3) (by norm_num : (0 : ℝ)≤1)
    simpa only [one_mul] using hm
  have hC : 0≤C := div_nonneg (mul_nonneg hM hA) hD.le
  have hi : ∀ x∈(univ : Set ℂ), b≤‖x‖ → ‖x‖≤1 → ∀ y∈(univ : Set ℂ), b≤‖y‖ → ‖y‖≤1 →
      ‖F x-F y‖≤C*dist x y^(α : ℝ) := by
    intro x _ hx0 hx1 y _ hy0 hy1
    dsimp only [F]
    rw [holeFixedCutoffClosedHessian_eq_closed_unit hR hsmall hα hα1 f _
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx1),
      holeFixedCutoffClosedHessian_eq_closed_unit hR hsmall hα hα1 f _
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy1)]
    have hh := holePoisson_closed_hessian_global_holder hR hb hα hα1 f hf x y hx0 hy0
    have hc := mul_le_mul_of_nonneg_right (le_max_left 6291456 K0) hA
    have hbnd : D*‖holePoissonClosedHessian R f (Complex.equivRealProdCLM x)-
        holePoissonClosedHessian R f (Complex.equivRealProdCLM y)‖≤M*A*dist x y^(α : ℝ) := by
      calc
        _ ≤ 6291456*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖*dist x y^(α : ℝ) := hh
        _ = 6291456*A*dist x y^(α : ℝ) := by dsimp only [A]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg _)
    have hquot : ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM x)-
        holePoissonClosedHessian R f (Complex.equivRealProdCLM y)‖≤(M*A*dist x y^(α : ℝ))/D :=
      (le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hbnd)
    exact hquot.trans_eq (by dsimp only [C]; ring)
  have ho : ∀ x∈(univ : Set ℂ), 1≤‖x‖ → ‖x‖≤2 → ∀ y∈(univ : Set ℂ), 1≤‖y‖ → ‖y‖≤2 →
      ‖F x-F y‖≤C*dist x y^(α : ℝ) := by
    intro x _ hx _ y _ hy _
    have hh := houter hR hsmall hα hα1 f hf x y hx hy
    have hc : K0*A≤C := by
      calc
        _ ≤ M*A := mul_le_mul_of_nonneg_right (le_max_right _ _) hA
        _ ≤ M*A/D := (le_div_iff₀ hD).mpr (by
          have hm := mul_le_mul_of_nonneg_left hD1 (mul_nonneg hM hA)
          simpa only [mul_one] using hm)
    have hh' : ‖F x-F y‖≤K0*A*dist x y^(α : ℝ) := by
      simpa only [F,A,mul_assoc] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg _))
  have hcompact (x y : ℂ) (hx0 : b≤‖x‖) (hx1 : ‖x‖≤2) (hy0 : b≤‖y‖) (hy1 : ‖y‖≤2) :
      ‖F x-F y‖≤3*C*dist x y^(α : ℝ) :=
    normed_annular_holder_glue_bound convex_univ (mem_univ (0 : ℂ)) (by norm_num : (0 : ℝ)<1)
      hb1 (by norm_num : (1 : ℝ)≤2) hC hα1.le F hi ho (mem_univ x) hx0 hx1 (mem_univ y) hy0 hy1
  have hz (z : ℂ) (hzn : 2≤‖z‖) : F z=0 :=
    holeFixedCutoffClosedHessian_zero_ge_two hR (by linarith : R<1) f _
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hzn)
  have hh := annular_zero_holder_extension_lower F hb0 (by linarith : b≤2) (mul_nonneg (by norm_num) hC)
    hz hcompact p q hp hq
  exact hh.trans_eq (by dsimp only [C,A]; ring)

theorem holeFixedCutoff_all_exterior_hessian_holder :
    ∃ K : ℝ, 0≤K ∧ ∀ {R b : ℝ}, 0<R → 2*R<1 → R≤b →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ p q : ℂ, b≤‖p‖ → b≤‖q‖ →
      let c := min b (1/2)
      ‖holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM p)-
        holeFixedCutoffClosedHessian R f (Complex.equivRealProdCLM q)‖≤
        (K*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3))*dist p q^(α : ℝ) := by
  obtain ⟨K,hK,hbound⟩ := holeFixedCutoff_lower_exterior_hessian_holder
  refine ⟨K,hK,?_⟩
  intro R b hR hsmall hb α hα hα1 f hf p q hp hq c
  have hcR : R≤c := le_min hb (by linarith)
  exact hbound hR hsmall hcR (min_le_right _ _) hα hα1 f hf p q
    ((min_le_left _ _).trans hp) ((min_le_left _ _).trans hq)

theorem holeFixedCutoff_all_exterior_actual_hessian_holder :
    ∃ K : ℝ, 0≤K ∧ ∀ {R b : ℝ}, 0<R → 2*R<1 → R<b →
      ∀ {α : ℝ≥0}, 0<(α : ℝ) → (α : ℝ)<1 →
      ∀ f : CircleC2Jet α, (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0 →
      ∀ p q : ℂ, b≤‖p‖ → b≤‖q‖ →
      let c := min b (1/2)
      ‖fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (Complex.equivRealProdCLM p)-
        fderiv ℝ (fderiv ℝ (holeCartesianFixedCutoffValue R f.val.1)) (Complex.equivRealProdCLM q)‖≤
        (K*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖/(c^(α : ℝ)*c^3))*dist p q^(α : ℝ) := by
  obtain ⟨K,hK,hbound⟩ := holeFixedCutoff_all_exterior_hessian_holder
  refine ⟨K,hK,?_⟩
  intro R b hR hsmall hb α hα hα1 f hf p q hp hq c
  have hpR : R<‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM p)‖ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb.trans_le hp
  have hqR : R<‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM q)‖ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb.trans_le hq
  rw [← holeFixedCutoffClosedHessian_interior f _ hpR,← holeFixedCutoffClosedHessian_interior f _ hqR]
  exact hbound hR hsmall hb.le hα hα1 f hf p q hp hq

end Steklov.Realization.Analytic
