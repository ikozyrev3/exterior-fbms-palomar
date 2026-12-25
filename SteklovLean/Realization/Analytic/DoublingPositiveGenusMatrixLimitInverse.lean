module

public import SteklovLean.Realization.Analytic.DoublingMatrixLimitInverse

@[expose] public section

/-! Entrywise convergence to the exact positive-genus doubling blocks implies
the uniform inverse and operator bounds needed by the reference theorem. This
module does not assume that the article's geometric matrices converge. -/

noncomputable section
open Filter
namespace Steklov.Realization.Analytic

/-- The continuous operator on coefficient functions represented by a finite
matrix on any finite carrier. -/
def positiveGenusMatrixActionCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ⟨M.toLin', LinearMap.continuous_of_finiteDimensional _⟩


def positiveGenusMatrixActionCLMLinearMap (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun := positiveGenusMatrixActionCLM
  map_add' M N := by
    ext x i
    change (M + N).mulVec x i = M.mulVec x i + N.mulVec x i
    exact congrFun (Matrix.add_mulVec M N x) i
  map_smul' c M := by
    ext x i
    change (c • M).mulVec x i = c * M.mulVec x i
    exact congrFun (Matrix.smul_mulVec c M x) i

theorem continuous_positiveGenusMatrixActionCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Continuous (fun M : Matrix ι ι ℝ => positiveGenusMatrixActionCLM M) :=
  LinearMap.continuous_of_finiteDimensional (positiveGenusMatrixActionCLMLinearMap ι)

theorem positiveGenusMatrixActionCLM_tendsto_of_entrywise
    {κ : Type*} {l : Filter κ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : κ → Matrix ι ι ℝ) (M : Matrix ι ι ℝ)
    (hA : ∀ i j, Tendsto (fun t => A t i j) l (nhds (M i j))) :
    Tendsto (fun t => positiveGenusMatrixActionCLM (A t)) l
      (nhds (positiveGenusMatrixActionCLM M)) := by
  have hmat : Tendsto A l (nhds M) := by
    refine tendsto_pi_nhds.2 ?_
    intro i
    exact tendsto_pi_nhds.2 (fun j => hA i j)
  exact (continuous_positiveGenusMatrixActionCLM ι).continuousAt.tendsto.comp hmat

def positiveGenusMatrixActionEquivOfInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hNM : N * M = 1) (hMN : M * N = 1) :
    (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  (Matrix.toLin'OfInv (M := N) (M' := M) hNM hMN).toContinuousLinearEquivOfContinuous
    (LinearMap.continuous_of_finiteDimensional _)


noncomputable def positiveGenusDoublingSheetLimitEquiv {γ b : ℕ}
    (hγ : 1 ≤ γ) (hb : 1 ≤ b) :
    (DoublingModelIndex γ b → ℝ) ≃L[ℝ] (DoublingModelIndex γ b → ℝ) :=
  positiveGenusMatrixActionEquivOfInverse (doublingModelSheetLimit γ b)
    (doublingModelSheetLimitInverse γ b) hNM hMN
where
  hΓ : doublingModelGamma γ b ≠ 0 := (doublingModelGamma_pos hγ hb).ne'
  hΔ : 2 * doublingModelTheta γ b - doublingModelGamma γ b ≠ 0 :=
    (two_doublingModelTheta_sub_gamma_pos).ne'
  hNM : doublingModelSheetLimitInverse γ b * doublingModelSheetLimit γ b = 1 :=
    doublingModelSheetLimit_inverse_mul γ b hΓ hΔ
  hMN : doublingModelSheetLimit γ b * doublingModelSheetLimitInverse γ b = 1 :=
    doublingModelSheetLimit_mul_inverse γ b hΓ hΔ

theorem positiveGenusDoublingSheetLimitEquiv_toCLM {γ b : ℕ}
    (hγ : 1 ≤ γ) (hb : 1 ≤ b) :
    (positiveGenusDoublingSheetLimitEquiv hγ hb).toContinuousLinearMap =
      positiveGenusMatrixActionCLM (doublingModelSheetLimit γ b) := by
  ext x
  rfl

theorem eventually_positiveGenusDoublingSheetLimit_uniform_inverse
    {κ : Type*} {l : Filter κ} {γ b : ℕ}
    (hγ : 1 ≤ γ) (hb : 1 ≤ b)
    (A : κ → Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ)
    (hA : Tendsto (fun t => positiveGenusMatrixActionCLM (A t)) l
      (nhds (positiveGenusMatrixActionCLM (doublingModelSheetLimit γ b)))) :
    ∀ᶠ t in l, ∃ e : (DoublingModelIndex γ b → ℝ) ≃L[ℝ]
        (DoublingModelIndex γ b → ℝ),
      e.toContinuousLinearMap = positiveGenusMatrixActionCLM (A t) ∧
      (∀ y, ‖e.symm y‖ ≤
        (2 * ‖(positiveGenusDoublingSheetLimitEquiv hγ hb).symm.toContinuousLinearMap‖) *
          ‖y‖) ∧
      ‖positiveGenusMatrixActionCLM (A t)‖ ≤
        ‖positiveGenusMatrixActionCLM (doublingModelSheetLimit γ b)‖ + 1 := by
  have heq := positiveGenusDoublingSheetLimitEquiv_toCLM hγ hb
  have hA' : Tendsto (fun t => positiveGenusMatrixActionCLM (A t)) l
      (nhds (positiveGenusDoublingSheetLimitEquiv hγ hb).toContinuousLinearMap) := by
    simpa only [heq] using hA
  filter_upwards [eventually_nearby_equiv_of_tendsto
    (positiveGenusDoublingSheetLimitEquiv hγ hb)
    (fun t => positiveGenusMatrixActionCLM (A t)) hA'] with t ht
  rcases ht with ⟨e, he, hinv, hnorm⟩
  refine ⟨e, he, hinv, ?_⟩
  simpa only [heq] using hnorm

theorem eventually_positiveGenusDoublingSheetLimit_uniform_inverse_of_entrywise_tendsto
    {κ : Type*} {l : Filter κ} {γ b : ℕ}
    (hγ : 1 ≤ γ) (hb : 1 ≤ b)
    (A : κ → Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ)
    (hA : ∀ i j, Tendsto (fun t => A t i j) l
      (nhds (doublingModelSheetLimit γ b i j))) :
    ∀ᶠ t in l, ∃ e : (DoublingModelIndex γ b → ℝ) ≃L[ℝ]
        (DoublingModelIndex γ b → ℝ),
      e.toContinuousLinearMap = positiveGenusMatrixActionCLM (A t) ∧
      (∀ y, ‖e.symm y‖ ≤
        (2 * ‖(positiveGenusDoublingSheetLimitEquiv hγ hb).symm.toContinuousLinearMap‖) *
          ‖y‖) ∧
      ‖positiveGenusMatrixActionCLM (A t)‖ ≤
        ‖positiveGenusMatrixActionCLM (doublingModelSheetLimit γ b)‖ + 1 := by
  apply eventually_positiveGenusDoublingSheetLimit_uniform_inverse hγ hb A
  exact positiveGenusMatrixActionCLM_tendsto_of_entrywise A
    (doublingModelSheetLimit γ b) hA


end Steklov.Realization.Analytic
