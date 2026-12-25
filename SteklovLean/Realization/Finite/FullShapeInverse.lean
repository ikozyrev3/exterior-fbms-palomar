module

public import SteklovLean.Realization.Finite.BoundaryShapeInverse
public import SteklovLean.Realization.Finite.FullShapeCoefficients
public import SteklovLean.Realization.Finite.ZeroMeanWaistBlock

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Original vertices reflect by actual complex conjugation. -/
theorem regularPolygonVertex_neg_conj (n : ℕ) [NeZero n] (i : ZMod n) :
    regularPolygonVertex n (-i) = starRingEnd ℂ (regularPolygonVertex n i) := by
  apply mul_right_cancel₀ (regularPolygonVertex_ne_zero n i)
  rw [← Complex.normSq_eq_conj_mul_self, regularPolygonVertex_normSq]
  rw [← regularPolygonVertex_add, neg_add_cancel]
  simp [regularPolygonVertex, regularPolygonPhase]

theorem fullPolygonShapeWeight_symm (n : ℕ) [NeZero n] (i k : ZMod n) :
    fullPolygonShapeWeight n i k = fullPolygonShapeWeight n k i := by
  unfold fullPolygonShapeWeight
  have he : regularPolygonVertex n i-regularPolygonVertex n k =
      -(regularPolygonVertex n k-regularPolygonVertex n i) := by ring
  rw [he, Complex.normSq_neg]

theorem fullPolygonShapeWeight_reflection (n : ℕ) [NeZero n] (i k : ZMod n) :
    fullPolygonShapeWeight n (-i) (-k) = fullPolygonShapeWeight n i k := by
  unfold fullPolygonShapeWeight
  rw [regularPolygonVertex_neg_conj, regularPolygonVertex_neg_conj, ← map_sub, Complex.normSq_conj]

/-- Real Laplacian with EXACT original complex shape coefficients. -/
def fullPolygonShapeLaplacian (n : ℕ) [NeZero n] : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun v i := ∑ k, fullPolygonShapeWeight n i k*(v i-v k)
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring

/-- Source mean-radial cokernel is EXACTLY respected by the actual coefficient sum. -/
theorem fullPolygonShapeLaplacian_sum_zero (n : ℕ) [NeZero n] (v : ZMod n → ℝ) :
    (∑ i, fullPolygonShapeLaplacian n v i) = 0 := by
  change (∑ i, ∑ k, fullPolygonShapeWeight n i k*(v i-v k)) = 0
  have he : (∑ i, ∑ k, fullPolygonShapeWeight n i k*(v i-v k)) =
      -(∑ i, ∑ k, fullPolygonShapeWeight n i k*(v i-v k)) := by
    calc
      _ = ∑ k, ∑ i, fullPolygonShapeWeight n i k*(v i-v k) := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [fullPolygonShapeWeight_symm n k i]
        ring
  linarith

/-- Preservation of both even radial and odd angular source variations. -/
theorem fullPolygonShapeLaplacian_reflection (n : ℕ) [NeZero n]
    (v : ZMod n → ℝ) (s : ℝ) (hv : ∀ i, v (-i) = s*v i) (i : ZMod n) :
    fullPolygonShapeLaplacian n v (-i) = s*fullPolygonShapeLaplacian n v i := by
  change (∑ k, fullPolygonShapeWeight n (-i) k*(v (-i)-v k)) =
    s*(∑ k, fullPolygonShapeWeight n i k*(v i-v k))
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n))
    (fun k => fullPolygonShapeWeight n (-i) k*(v (-i)-v k))]
  simp only [Equiv.neg_apply, fullPolygonShapeWeight_reflection, hv]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Radial source block, with the sign from F_t-i F_theta. -/
def fullRadialShapeOperator (n : ℕ) [NeZero n] :
    ReflectedZeroMeanWaists n →ₗ[ℝ] ReflectedZeroMeanWaists n :=
  (-fullPolygonShapeLaplacian n).restrict (by
    intro v hv
    refine ⟨?_, ?_⟩
    · intro i
      change -(fullPolygonShapeLaplacian n v (-i)) = -(fullPolygonShapeLaplacian n v i)
      rw [fullPolygonShapeLaplacian_reflection n v 1 (by intro j; simpa using hv.1 j), one_mul]
    · change (∑ i, -(fullPolygonShapeLaplacian n v i)) = 0
      rw [Finset.sum_neg_distrib, fullPolygonShapeLaplacian_sum_zero, neg_zero])

/-- Angular source block, retaining the negative imaginary force convention. -/
def fullAngularShapeOperator (n : ℕ) [NeZero n] :
    ReflectedBoundaryPhases n →ₗ[ℝ] ReflectedBoundaryPhases n :=
  (fullPolygonShapeLaplacian n).restrict (by
    intro v hv i
    simpa only [neg_one_mul] using fullPolygonShapeLaplacian_reflection n v (-1)
      (by intro j; simpa only [neg_one_mul] using hv j) i)

/-- Only constants annihilate the original shape Laplacian. -/
theorem fullPolygonShapeLaplacian_kernel (n : ℕ) [NeZero n] (v : ZMod n → ℝ)
    (hv : fullPolygonShapeLaplacian n v = 0) : ∃ c : ℝ, ∀ i, v i = c := by
  apply negativeWeightLaplacian_kernel_constant (fullPolygonShapeWeight n) (fullPolygonShapeWeight_neg n) v
  intro i
  exact congrFun hv i

/-- Injectivity of the original normalized reflected radial shape block. -/
theorem fullRadialShapeOperator_injective (n : ℕ) [NeZero n] :
    Function.Injective (fullRadialShapeOperator n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hz : fullPolygonShapeLaplacian n v.1 = 0 := by
    have hh := congrArg Subtype.val hv
    change -(fullPolygonShapeLaplacian n v.1) = 0 at hh
    exact neg_eq_zero.mp hh
  obtain ⟨c,hc⟩ := fullPolygonShapeLaplacian_kernel n v.1 hz
  have hs := v.2.2
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hc0 : c = 0 := (mul_eq_zero.mp hs).resolve_left hn
  apply Subtype.ext
  funext i
  change v.1 i = 0
  rw [hc, hc0]

theorem fullAngularShapeOperator_injective (n : ℕ) [NeZero n] :
    Function.Injective (fullAngularShapeOperator n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hz : fullPolygonShapeLaplacian n v.1 = 0 := congrArg Subtype.val hv
  obtain ⟨c,hc⟩ := fullPolygonShapeLaplacian_kernel n v.1 hz
  have hs := v.2 0
  rw [hc, hc] at hs
  have hc0 : c = 0 := by linarith
  apply Subtype.ext
  funext i
  change v.1 i = 0
  rw [hc, hc0]


/-- Exact adapter from the GENUINE original complex derivative to both real
shape blocks, including the source's negative imaginary angular convention. -/
theorem polygonShapePath_full_force_derivative_blocks (gamma b : ℕ)
    [NeZero gamma] [NeZero b] (x : ReflectedZeroMeanWaists gamma)
    (a : ReflectedBoundaryPhases gamma) (i : ZMod gamma) :
    deriv (fun t : ℝ => limitingDoublingFullForce
      (polygonShapePath gamma b x.1 a.1 t) i) 0 =
      ((fullRadialShapeOperator gamma x).1 i : ℂ)-
        ((fullAngularShapeOperator gamma a).1 i : ℂ)*Complex.I := by
  rw [(polygonShapePath_full_force_hasDerivAt gamma b x.1 a.1 i).deriv]
  change (∑ k, (fullPolygonShapeWeight gamma i k : ℂ)*
    (((x.1 k : ℂ)+(a.1 k : ℂ)*Complex.I)-((x.1 i : ℂ)+(a.1 i : ℂ)*Complex.I))) =
      ((-(fullPolygonShapeLaplacian gamma x.1 i) : ℝ) : ℂ)-
        (fullPolygonShapeLaplacian gamma a.1 i : ℂ)*Complex.I
  apply Complex.ext <;>
    simp [fullPolygonShapeLaplacian, mul_sub, Finset.sum_sub_distrib]


end SteklovLean.Realization.Finite


