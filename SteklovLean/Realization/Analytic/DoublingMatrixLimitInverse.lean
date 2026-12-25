module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import SteklovLean.Realization.Analytic.BoundedPerturbation
public import SteklovLean.Realization.Analytic.DoublingRankOneModel

@[expose] public section

noncomputable section
namespace Steklov.Realization.Analytic
open Filter

theorem eventually_nearby_equiv_of_tendsto
    {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {l : Filter ι} (e : X ≃L[ℝ] Y) (A : ι → X →L[ℝ] Y)
    (hA : Tendsto A l (nhds e.toContinuousLinearMap)) :
    ∀ᶠ t in l, ∃ e' : X ≃L[ℝ] Y,
      e'.toContinuousLinearMap = A t ∧
      (∀ y, ‖e'.symm y‖ ≤ (2 * ‖e.symm.toContinuousLinearMap‖) * ‖y‖) ∧
      ‖A t‖ ≤ ‖e.toContinuousLinearMap‖ + 1 := by
  let C : ℝ := ‖e.symm.toContinuousLinearMap‖
  let ε : ℝ := 1 / (2 * (C + 1))
  have hC : 0 ≤ C := norm_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hclose := Metric.tendsto_nhds.mp hA ε hε
  filter_upwards [hclose] with t ht
  have hR : ‖A t - e.toContinuousLinearMap‖ < ε := by
    simpa only [dist_eq_norm] using ht
  let R : X →L[ℝ] Y := A t - e.toContinuousLinearMap
  have hRle1 : ‖R‖ ≤ 1 := by
    change ‖A t - e.toContinuousLinearMap‖ ≤ 1
    have hεle1 : ε ≤ 1 := by
      dsimp [ε]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).2 (by linarith [hC])
    exact hR.le.trans hεle1
  have hsmall : C * ‖R‖ ≤ 1 / 2 := by
    have h₁ : C * ‖R‖ ≤ C * ε := mul_le_mul_of_nonneg_left hR.le hC
    have h₂ : C * ε ≤ 1 / 2 := by
      dsimp [ε]
      rw [show C * (1 / (2 * (C + 1))) = C / (2 * (C + 1)) by ring]
      apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * (C + 1))).2
      linarith
    exact h₁.trans h₂
  have hcomp : ‖e.symm.toContinuousLinearMap.comp R‖ < 1 := by
    have hnorm := ContinuousLinearMap.opNorm_comp_le e.symm.toContinuousLinearMap R
    have hhalf : ‖e.symm.toContinuousLinearMap.comp R‖ ≤ 1 / 2 := by
      calc
        _ ≤ C * ‖R‖ := by simpa only [C] using hnorm
        _ ≤ 1 / 2 := hsmall
    linarith
  refine ⟨smallPerturbationEquiv e R hcomp, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    calc
      (smallPerturbationEquiv e R hcomp).toContinuousLinearMap x = e x + R x :=
        smallPerturbationEquiv_apply e R hcomp x
      _ = A t x := by
        dsimp [R]
        change e x + (A t x - e x) = A t x
        abel
  · intro y
    have hb := norm_smallPerturbationEquiv_symm_apply_le e R C hC
      (fun y => by
        change ‖e.symm.toContinuousLinearMap y‖ ≤ C * ‖y‖
        exact e.symm.toContinuousLinearMap.le_opNorm y)
      hcomp hsmall y
    simpa only [C, mul_assoc] using hb
  · have hoperator : A t = e.toContinuousLinearMap + R := by
      dsimp [R]
      abel
    calc
      ‖A t‖ = ‖e.toContinuousLinearMap + R‖ := by rw [hoperator]
      _ ≤ ‖e.toContinuousLinearMap‖ + ‖R‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) hRle1

def matrixActionCLM {b : ℕ} (M : Matrix (Fin b) (Fin b) ℝ) :
    (Fin b → ℝ) →L[ℝ] (Fin b → ℝ) :=
  ⟨M.toLin', LinearMap.continuous_of_finiteDimensional _⟩


def matrixActionCLMLinearMap (b : ℕ) :
    Matrix (Fin b) (Fin b) ℝ →ₗ[ℝ]
      ((Fin b → ℝ) →L[ℝ] (Fin b → ℝ)) where
  toFun := matrixActionCLM
  map_add' M N := by
    ext x i
    change (M + N).mulVec x i = M.mulVec x i + N.mulVec x i
    exact congrFun (Matrix.add_mulVec M N x) i
  map_smul' c M := by
    ext x i
    change (c • M).mulVec x i = c * M.mulVec x i
    exact congrFun (Matrix.smul_mulVec c M x) i

theorem continuous_matrixActionCLM (b : ℕ) :
    Continuous (fun M : Matrix (Fin b) (Fin b) ℝ => matrixActionCLM M) := by
  exact LinearMap.continuous_of_finiteDimensional (matrixActionCLMLinearMap b)

theorem matrixActionCLM_tendsto_of_entrywise {ι : Type*} {l : Filter ι}
    {b : ℕ} (A : ι → Matrix (Fin b) (Fin b) ℝ) (M : Matrix (Fin b) (Fin b) ℝ)
    (hA : ∀ i j, Tendsto (fun t => A t i j) l (nhds (M i j))) :
    Tendsto (fun t => matrixActionCLM (A t)) l (nhds (matrixActionCLM M)) := by
  have hmat : Tendsto A l (nhds M) := by
    refine tendsto_pi_nhds.2 ?_
    intro i
    exact tendsto_pi_nhds.2 (fun j => hA i j)
  exact (continuous_matrixActionCLM b).continuousAt.tendsto.comp hmat

def matrixActionEquivOfInverse {b : ℕ} (M N : Matrix (Fin b) (Fin b) ℝ)
    (hNM : N * M = 1) (hMN : M * N = 1) :
    (Fin b → ℝ) ≃L[ℝ] (Fin b → ℝ) :=
  (Matrix.toLin'OfInv (M := N) (M' := M) hNM hMN).toContinuousLinearEquivOfContinuous
    (LinearMap.continuous_of_finiteDimensional _)


noncomputable def genusZeroModelSheetLimitEquiv {b : ℕ} (hb : 1 ≤ b) :
    (Fin b → ℝ) ≃L[ℝ] (Fin b → ℝ) :=
  matrixActionEquivOfInverse (genusZeroModelSheetLimit b)
    (genusZeroModelSheetLimitInverse b) hNM hMN
where
  hΓ : genusZeroModelGamma0 b ≠ 0 := (genusZeroModelGamma0_pos hb).ne'
  hΔ : 2 * genusZeroModelTheta b - genusZeroModelGamma0 b ≠ 0 := by
    rw [genusZeroModelTwoTheta_sub_gamma]
    exact (mul_pos (by norm_num : (0 : ℝ) < 3) (genusZeroModelGamma0_pos hb)).ne'
  hNM : genusZeroModelSheetLimitInverse b * genusZeroModelSheetLimit b = 1 :=
    genusZeroModelSheetLimit_inverse_mul b hΓ hΔ
  hMN : genusZeroModelSheetLimit b * genusZeroModelSheetLimitInverse b = 1 :=
    genusZeroModelSheetLimit_mul_inverse b hΓ hΔ

theorem genusZeroModelSheetLimitEquiv_toCLM {b : ℕ} (hb : 1 ≤ b) :
    (genusZeroModelSheetLimitEquiv hb).toContinuousLinearMap =
      matrixActionCLM (genusZeroModelSheetLimit b) := by
  ext x
  rfl

theorem eventually_genusZeroSheetLimit_uniform_inverse {ι : Type*} {l : Filter ι}
    {b : ℕ} (hb : 1 ≤ b)
    (A : ι → Matrix (Fin b) (Fin b) ℝ)
    (hA : Tendsto (fun t => matrixActionCLM (A t)) l
      (nhds (matrixActionCLM (genusZeroModelSheetLimit b)))) :
    ∀ᶠ t in l, ∃ e : (Fin b → ℝ) ≃L[ℝ] (Fin b → ℝ),
      e.toContinuousLinearMap = matrixActionCLM (A t) ∧
      (∀ y, ‖e.symm y‖ ≤
        (2 * ‖(genusZeroModelSheetLimitEquiv hb).symm.toContinuousLinearMap‖) * ‖y‖) ∧
      ‖matrixActionCLM (A t)‖ ≤
        ‖matrixActionCLM (genusZeroModelSheetLimit b)‖ + 1 := by
  have heq := genusZeroModelSheetLimitEquiv_toCLM hb
  have hA' : Tendsto (fun t => matrixActionCLM (A t)) l
      (nhds (genusZeroModelSheetLimitEquiv hb).toContinuousLinearMap) := by
    simpa only [heq] using hA
  exact eventually_nearby_equiv_of_tendsto (genusZeroModelSheetLimitEquiv hb)
    (fun t => matrixActionCLM (A t)) hA'

theorem eventually_genusZeroSheetLimit_uniform_inverse_of_entrywise_tendsto
    {ι : Type*} {l : Filter ι} {b : ℕ} (hb : 1 ≤ b)
    (A : ι → Matrix (Fin b) (Fin b) ℝ)
    (hA : ∀ i j, Tendsto (fun t => A t i j) l
      (nhds (genusZeroModelSheetLimit b i j))) :
    ∀ᶠ t in l, ∃ e : (Fin b → ℝ) ≃L[ℝ] (Fin b → ℝ),
      e.toContinuousLinearMap = matrixActionCLM (A t) ∧
      (∀ y, ‖e.symm y‖ ≤
        (2 * ‖(genusZeroModelSheetLimitEquiv hb).symm.toContinuousLinearMap‖) * ‖y‖) ∧
      ‖matrixActionCLM (A t)‖ ≤
        ‖matrixActionCLM (genusZeroModelSheetLimit b)‖ + 1 := by
  apply eventually_genusZeroSheetLimit_uniform_inverse hb A
  exact matrixActionCLM_tendsto_of_entrywise A (genusZeroModelSheetLimit b) hA


end Steklov.Realization.Analytic
