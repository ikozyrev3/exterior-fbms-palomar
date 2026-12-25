module

public import Mathlib.Tactic

@[expose] public section

/-! The finite-dimensional rank-one sheet models in the doubling matrix
calculations. This module proves only the article's explicit limiting algebra;
it assumes no geometric convergence from the finite stream. -/
noncomputable section
namespace Steklov.Realization.Analytic

def doublingModelCStar : ℝ := Real.sqrt 2 / 2

theorem doublingModelCStar_pos : 0 < doublingModelCStar := by
  unfold doublingModelCStar
  positivity

theorem doublingModelCStar_sq : doublingModelCStar ^ 2 = (1 : ℝ) / 2 := by
  unfold doublingModelCStar
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

abbrev DoublingModelIndex (γ b : ℕ) := Fin γ ⊕ Fin b

def doublingModelVector (γ b : ℕ) : DoublingModelIndex γ b → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => doublingModelCStar

def doublingModelWeight {γ b : ℕ} : DoublingModelIndex γ b → ℝ
  | Sum.inl _ => 2
  | Sum.inr _ => 1

theorem doublingModelWeightedMass (γ b : ℕ) :
    ∑ i : DoublingModelIndex γ b,
      doublingModelVector γ b i * doublingModelWeight i * doublingModelVector γ b i =
        2 * (γ : ℝ) + (b : ℝ) / 2 := by
  rw [Fintype.sum_sum_type]
  simp only [doublingModelVector, doublingModelWeight, mul_one, one_mul,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hc : doublingModelCStar * doublingModelCStar = (1 : ℝ) / 2 := by
    simpa only [pow_two] using doublingModelCStar_sq
  rw [hc]
  ring

def rankOneModelMatrix {ι R : Type*} [Fintype ι] [CommSemiring R]
    (u w : ι → R) : Matrix ι ι R := fun i j => u i * w j

theorem rankOneModelMatrix_sq {ι R : Type*} [Fintype ι] [CommSemiring R]
    (u w : ι → R) :
    rankOneModelMatrix u w * rankOneModelMatrix u w =
      (∑ j, w j * u j) • rankOneModelMatrix u w := by
  ext i k
  simp only [rankOneModelMatrix, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

def doublingModelSheetMatrix (γ b : ℕ) :
    Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  rankOneModelMatrix
    (fun i => doublingModelCStar * doublingModelVector γ b i)
    (fun j => doublingModelVector γ b j * doublingModelWeight j)

def doublingModelTheta (γ b : ℕ) : ℝ :=
  doublingModelCStar * (2 * (γ : ℝ) + (b : ℝ) / 2)

def doublingModelGamma (γ b : ℕ) : ℝ :=
  doublingModelCStar * ((γ : ℝ) - 1 + (b : ℝ) / 2)


theorem doublingModelSheetMatrix_sq (γ b : ℕ) :
    doublingModelSheetMatrix γ b * doublingModelSheetMatrix γ b =
      doublingModelTheta γ b • doublingModelSheetMatrix γ b := by
  rw [doublingModelSheetMatrix, rankOneModelMatrix_sq]
  congr 1
  change (∑ j, (doublingModelVector γ b j * doublingModelWeight j) *
      (doublingModelCStar * doublingModelVector γ b j)) =
    doublingModelCStar * (2 * (γ : ℝ) + (b : ℝ) / 2)
  calc
    _ = doublingModelCStar *
        (∑ j, doublingModelVector γ b j * doublingModelWeight j *
          doublingModelVector γ b j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [doublingModelWeightedMass]

theorem doublingModelTheta_sub_gamma (γ b : ℕ) :
    doublingModelTheta γ b - doublingModelGamma γ b =
      doublingModelCStar * ((γ : ℝ) + 1) := by
  simp only [doublingModelTheta, doublingModelGamma]
  ring

theorem two_doublingModelTheta_sub_gamma (γ b : ℕ) :
    2 * doublingModelTheta γ b - doublingModelGamma γ b =
      doublingModelCStar * (3 * (γ : ℝ) + 1 + (b : ℝ) / 2) := by
  simp only [doublingModelTheta, doublingModelGamma]
  ring

theorem doublingModelGamma_pos {γ b : ℕ} (hγ : 1 ≤ γ) (hb : 1 ≤ b) :
    0 < doublingModelGamma γ b := by
  unfold doublingModelGamma
  apply mul_pos doublingModelCStar_pos
  have hγ' : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  linarith

theorem doublingModelTheta_sub_gamma_pos {γ b : ℕ} (hγ : 1 ≤ γ) :
    0 < doublingModelTheta γ b - doublingModelGamma γ b := by
  rw [doublingModelTheta_sub_gamma]
  exact mul_pos doublingModelCStar_pos (by positivity)

theorem two_doublingModelTheta_sub_gamma_pos {γ b : ℕ} :
    0 < 2 * doublingModelTheta γ b - doublingModelGamma γ b := by
  rw [two_doublingModelTheta_sub_gamma]
  exact mul_pos doublingModelCStar_pos (by positivity)

def doublingModelDifferenceLimit (γ b : ℕ) :
    Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  (1 : Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ) -
    (doublingModelGamma γ b)⁻¹ • doublingModelSheetMatrix γ b

def doublingModelDifferenceLimitInverse (γ b : ℕ) :
    Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  (1 : Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ) -
    (doublingModelTheta γ b - doublingModelGamma γ b)⁻¹ •
      doublingModelSheetMatrix γ b


theorem doublingModelDifferenceLimit_inverse_mul (γ b : ℕ)
    (hΓ : doublingModelGamma γ b ≠ 0)
    (hΘΓ : doublingModelTheta γ b - doublingModelGamma γ b ≠ 0) :
    doublingModelDifferenceLimitInverse γ b * doublingModelDifferenceLimit γ b = 1 := by
  have hiter (x : DoublingModelIndex γ b → ℝ) :
      (doublingModelSheetMatrix γ b).mulVec
          ((doublingModelSheetMatrix γ b).mulVec x) =
        doublingModelTheta γ b • (doublingModelSheetMatrix γ b).mulVec x := by
    rw [Matrix.mulVec_mulVec, doublingModelSheetMatrix_sq, Matrix.smul_mulVec]
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simp only [doublingModelDifferenceLimit, doublingModelDifferenceLimitInverse,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [hiter]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hΓ, hΘΓ]
  ring


def doublingModelSheetLimit (γ b : ℕ) :
    Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  (doublingModelGamma γ b)⁻¹ • doublingModelSheetMatrix γ b -
    (1 / 2 : ℝ) • 1

def doublingModelSheetLimitInverse (γ b : ℕ) :
    Matrix (DoublingModelIndex γ b) (DoublingModelIndex γ b) ℝ :=
  (-2 : ℝ) • 1 + (4 / (2 * doublingModelTheta γ b - doublingModelGamma γ b)) •
    doublingModelSheetMatrix γ b

theorem doublingModelSheetLimit_mul_inverse (γ b : ℕ)
    (hΓ : doublingModelGamma γ b ≠ 0)
    (hΔ : 2 * doublingModelTheta γ b - doublingModelGamma γ b ≠ 0) :
    doublingModelSheetLimit γ b * doublingModelSheetLimitInverse γ b = 1 := by
  have hiter (x : DoublingModelIndex γ b → ℝ) :
      (doublingModelSheetMatrix γ b).mulVec
          ((doublingModelSheetMatrix γ b).mulVec x) =
        doublingModelTheta γ b • (doublingModelSheetMatrix γ b).mulVec x := by
    rw [Matrix.mulVec_mulVec, doublingModelSheetMatrix_sq, Matrix.smul_mulVec]
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simp only [doublingModelSheetLimit, doublingModelSheetLimitInverse,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hiter]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hΓ, hΔ]
  ring

theorem doublingModelSheetLimit_inverse_mul (γ b : ℕ)
    (hΓ : doublingModelGamma γ b ≠ 0)
    (hΔ : 2 * doublingModelTheta γ b - doublingModelGamma γ b ≠ 0) :
    doublingModelSheetLimitInverse γ b * doublingModelSheetLimit γ b = 1 := by
  have hiter (x : DoublingModelIndex γ b → ℝ) :
      (doublingModelSheetMatrix γ b).mulVec
          ((doublingModelSheetMatrix γ b).mulVec x) =
        doublingModelTheta γ b • (doublingModelSheetMatrix γ b).mulVec x := by
    rw [Matrix.mulVec_mulVec, doublingModelSheetMatrix_sq, Matrix.smul_mulVec]
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simp only [doublingModelSheetLimit, doublingModelSheetLimitInverse,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [hiter]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hΓ, hΔ]
  ring


/-! The genus-zero model has only half-centres. Its sheet matrix is the
constant rank-one matrix from Proposition `prop:matrixzero`. -/

def genusZeroModelGamma0 (b : ℕ) : ℝ := (b : ℝ) * doublingModelCStar / 4

def genusZeroModelTheta (b : ℕ) : ℝ := 2 * genusZeroModelGamma0 b


def genusZeroModelSheetMatrix (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  rankOneModelMatrix (fun _ => doublingModelCStar / 2) (fun _ => (1 : ℝ))

theorem genusZeroModelTheta_eq_mass (b : ℕ) :
    genusZeroModelTheta b = (b : ℝ) * doublingModelCStar / 2 := by
  simp only [genusZeroModelTheta, genusZeroModelGamma0]
  ring

theorem genusZeroModelSheetMatrix_entry (b : ℕ) (i : Fin b) (_j : Fin b) :
    genusZeroModelSheetMatrix b i _j = doublingModelCStar / 2 := by
  simp [genusZeroModelSheetMatrix, rankOneModelMatrix]

theorem genusZeroModelWeightedMass (b : ℕ) :
    ∑ _j : Fin b, (1 : ℝ) * (doublingModelCStar / 2) = genusZeroModelTheta b := by
  simp only [one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [genusZeroModelTheta_eq_mass]
  ring

theorem genusZeroModelSheetMatrix_sq (b : ℕ) :
    genusZeroModelSheetMatrix b * genusZeroModelSheetMatrix b =
      genusZeroModelTheta b • genusZeroModelSheetMatrix b := by
  rw [genusZeroModelSheetMatrix, rankOneModelMatrix_sq]
  congr 1
  exact genusZeroModelWeightedMass b


theorem genusZeroModelGamma0_pos {b : ℕ} (hb : 1 ≤ b) :
    0 < genusZeroModelGamma0 b := by
  unfold genusZeroModelGamma0
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  exact div_pos (mul_pos hb0 doublingModelCStar_pos) (by norm_num)

theorem genusZeroModelTheta_eq_twoGamma (b : ℕ) :
    genusZeroModelTheta b = 2 * genusZeroModelGamma0 b := rfl


theorem genusZeroModelTheta_sub_gamma (b : ℕ) :
    genusZeroModelTheta b - genusZeroModelGamma0 b = genusZeroModelGamma0 b := by
  rw [genusZeroModelTheta_eq_twoGamma]
  ring

theorem genusZeroModelTwoTheta_sub_gamma (b : ℕ) :
    2 * genusZeroModelTheta b - genusZeroModelGamma0 b =
      3 * genusZeroModelGamma0 b := by
  rw [genusZeroModelTheta_eq_twoGamma]
  ring

def genusZeroModelDifferenceLimit (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  (1 : Matrix (Fin b) (Fin b) ℝ) -
    (genusZeroModelGamma0 b)⁻¹ • genusZeroModelSheetMatrix b

/-- On the genus-zero model the inverse difference block equals the block itself. -/
def genusZeroModelDifferenceLimitInverse (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  (1 : Matrix (Fin b) (Fin b) ℝ) -
    (genusZeroModelTheta b - genusZeroModelGamma0 b)⁻¹ •
      genusZeroModelSheetMatrix b

theorem genusZeroModelDifferenceLimit_eq_inverse (b : ℕ) :
    genusZeroModelDifferenceLimit b = genusZeroModelDifferenceLimitInverse b := by
  rw [genusZeroModelDifferenceLimit, genusZeroModelDifferenceLimitInverse,
    genusZeroModelTheta_sub_gamma]

theorem genusZeroModelDifferenceLimit_mul_inverse (b : ℕ)
    (hΓ : genusZeroModelGamma0 b ≠ 0) :
    genusZeroModelDifferenceLimit b * genusZeroModelDifferenceLimitInverse b = 1 := by
  have hiter (x : Fin b → ℝ) :
      (genusZeroModelSheetMatrix b).mulVec
          ((genusZeroModelSheetMatrix b).mulVec x) =
        genusZeroModelTheta b • (genusZeroModelSheetMatrix b).mulVec x := by
    rw [Matrix.mulVec_mulVec, genusZeroModelSheetMatrix_sq, Matrix.smul_mulVec]
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simp only [genusZeroModelDifferenceLimit, genusZeroModelDifferenceLimitInverse,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [hiter]
  rw [genusZeroModelTheta_eq_twoGamma]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hΓ]
  ring

theorem genusZeroModelDifferenceLimit_inverse_mul (b : ℕ)
    (hΓ : genusZeroModelGamma0 b ≠ 0) :
    genusZeroModelDifferenceLimitInverse b * genusZeroModelDifferenceLimit b = 1 := by
  simpa only [genusZeroModelDifferenceLimit_eq_inverse] using
    (genusZeroModelDifferenceLimit_mul_inverse b hΓ)


def genusZeroModelSheetLimit (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  (genusZeroModelGamma0 b)⁻¹ • genusZeroModelSheetMatrix b -
    (1 / 2 : ℝ) • 1

def genusZeroModelSheetLimitInverse (b : ℕ) : Matrix (Fin b) (Fin b) ℝ :=
  (-2 : ℝ) • 1 +
    (4 / (2 * genusZeroModelTheta b - genusZeroModelGamma0 b)) •
      genusZeroModelSheetMatrix b

theorem genusZeroModelSheetLimit_mul_inverse (b : ℕ)
    (hΓ : genusZeroModelGamma0 b ≠ 0)
    (hΔ : 2 * genusZeroModelTheta b - genusZeroModelGamma0 b ≠ 0) :
    genusZeroModelSheetLimit b * genusZeroModelSheetLimitInverse b = 1 := by
  have hiter (x : Fin b → ℝ) :
      (genusZeroModelSheetMatrix b).mulVec
          ((genusZeroModelSheetMatrix b).mulVec x) =
        genusZeroModelTheta b • (genusZeroModelSheetMatrix b).mulVec x := by
    rw [Matrix.mulVec_mulVec, genusZeroModelSheetMatrix_sq, Matrix.smul_mulVec]
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simp only [genusZeroModelSheetLimit, genusZeroModelSheetLimitInverse,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hiter]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hΓ, hΔ]
  ring

theorem genusZeroModelSheetLimit_inverse_mul (b : ℕ)
    (hΓ : genusZeroModelGamma0 b ≠ 0)
    (hΔ : 2 * genusZeroModelTheta b - genusZeroModelGamma0 b ≠ 0) :
    genusZeroModelSheetLimitInverse b * genusZeroModelSheetLimit b = 1 := by
  have hiter (x : Fin b → ℝ) :
      (genusZeroModelSheetMatrix b).mulVec
          ((genusZeroModelSheetMatrix b).mulVec x) =
        genusZeroModelTheta b • (genusZeroModelSheetMatrix b).mulVec x := by
    rw [Matrix.mulVec_mulVec, genusZeroModelSheetMatrix_sq, Matrix.smul_mulVec]
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simp only [genusZeroModelSheetLimit, genusZeroModelSheetLimitInverse,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [hiter]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hΓ, hΔ]
  ring


end Steklov.Realization.Analytic


