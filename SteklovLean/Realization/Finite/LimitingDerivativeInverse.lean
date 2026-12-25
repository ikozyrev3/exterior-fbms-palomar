module

public import SteklovLean.Realization.Finite.LimitingDerivativeKernel

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual mean over ALL original cyclic indices, not an unweighted
mean over representatives (whose orbit multiplicities would be different). -/
def evenDataMean (n : ℕ) [NeZero n] : ReflectedEvenData n →ₗ[ℝ] ℝ where
  toFun f := (n : ℝ)⁻¹*(∑ i, f.1 i)
  map_add' f g := by
    change (n : ℝ)⁻¹*(∑ i, (f.1 i+g.1 i)) = _
    rw [Finset.sum_add_distrib,mul_add]
  map_smul' a f := by
    change (n : ℝ)⁻¹*(∑ i, a*f.1 i) = _
    rw [← Finset.mul_sum]
    change _ = a*((n : ℝ)⁻¹*(∑ i, f.1 i))
    ring

/-- Original even data with its true cyclic mean removed. -/
def evenDataZeroMeanPart (n : ℕ) [NeZero n] (f : ReflectedEvenData n) : ReflectedZeroMeanWaists n :=
  ⟨(fun i => f.1 i-evenDataMean n f), ⟨(by intro i; dsimp only; rw [f.2 i]), (by
    change (∑ i, (f.1 i-evenDataMean n f)) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    change (∑ i, f.1 i)-(n : ℝ)*((n : ℝ)⁻¹*(∑ i, f.1 i)) = 0
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul,sub_self])⟩⟩

/-- Adding a constant to an ORIGINAL zero-mean family recovers that exact
mean, including all fixed and free orbit multiplicities. -/
theorem evenDataMean_join (n : ℕ) [NeZero n] (m : ℝ) (u : ReflectedZeroMeanWaists n) :
    evenDataMean n ⟨(fun i => m+u.1 i),by intro i; dsimp only; rw [u.2.1 i]⟩ = m := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  change (n : ℝ)⁻¹*(∑ i, (m+u.1 i)) = m
  rw [Finset.sum_add_distrib,u.2.2,add_zero,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- Exact decomposition into the true source mean and normalized even part. -/
def evenMeanDecomposition (n : ℕ) [NeZero n] :
    ReflectedEvenData n ≃ₗ[ℝ] (ℝ × ReflectedZeroMeanWaists n) where
  toFun f := (evenDataMean n f,evenDataZeroMeanPart n f)
  invFun q := ⟨(fun i => q.1+q.2.1 i),by intro i; dsimp only; rw [q.2.2.1 i]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    change evenDataMean n f+(f.1 i-evenDataMean n f) = f.1 i
    ring
  right_inv q := by
    apply Prod.ext
    · exact evenDataMean_join n q.1 q.2
    · apply Subtype.ext
      funext i
      change (q.1+q.2.1 i)-evenDataMean n ⟨(fun i => q.1+q.2.1 i),by intro i; dsimp only; rw [q.2.2.1 i]⟩ = q.2.1 i
      rw [evenDataMean_join]
      ring
  map_add' f g := by
    apply Prod.ext
    · exact map_add (evenDataMean n) f g
    · apply Subtype.ext
      funext i
      change (f.1 i+g.1 i)-evenDataMean n (f+g) =
        (f.1 i-evenDataMean n f)+(g.1 i-evenDataMean n g)
      rw [map_add]
      ring
  map_smul' a f := by
    apply Prod.ext
    · exact map_smul (evenDataMean n) a f
    · apply Subtype.ext
      funext i
      change a*f.1 i-evenDataMean n (a • f) = a*(f.1 i-evenDataMean n f)
      rw [map_smul]
      simp only [smul_eq_mul]
      ring

/-- Source even orbit coordinates have exactly ONE extra mean dimension. -/
theorem evenReflectionCoordinate_finrank (n : ℕ) [NeZero n] :
    Module.finrank ℝ (EvenReflectionIndex n → ℝ) =
      1+Module.finrank ℝ (ReflectedZeroMeanWaists n) := by
  have he := (evenReflectionCoordinateEquiv n).symm.trans (evenMeanDecomposition n)
  simpa only [Module.finrank_prod,Module.finrank_self] using he.finrank_eq

/-- Original odd phase space and the EXACT independent angular output have
identical dimension, without dropping any fixed-index condition. -/
theorem oddReflectionCoordinate_finrank (n : ℕ) [NeZero n] :
    Module.finrank ℝ (FreeReflectionIndex n → ℝ) =
      Module.finrank ℝ (ReflectedBoundaryPhases n) :=
  (oddReflectionCoordinateEquiv n).symm.finrank_eq

/-- Exact dimension equality of the ORIGINAL normalized reflected input
and the EXISTING independent M_0/M_d output, for ALL positive counts. -/
theorem doublingInputOutput_finrank_eq (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    Module.finrank ℝ (DoublingInputVariations gamma b) =
      Module.finrank ℝ (IndependentDoublingResiduals gamma b) := by
  have hb := (evenReflectionCoordinateEquiv b).finrank_eq
  simp only [DoublingInputVariations,IndependentDoublingResiduals,IndependentDoublingForces,
    Module.finrank_prod,Module.finrank_self,evenReflectionCoordinate_finrank,
    oddReflectionCoordinate_finrank] at hb ⊢
  omega

/-- Bijectivity of the GENUINE complete derivative in the ORIGINAL input
and exact independent output spaces, not of a proposed block matrix. -/
theorem sourceLimitingDerivative_bijective (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    Function.Bijective (sourceLimitingDerivative gamma b) :=
  ⟨sourceLimitingDerivative_injective gamma b,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (doublingInputOutput_finrank_eq gamma b) (f := (sourceLimitingDerivative gamma b).toLinearMap)).mp
        (sourceLimitingDerivative_injective gamma b)⟩

/-- The GENUINE complete derivative as a continuous linear equivalence.
Both directions are continuous in STANDARD original product/submodule norms. -/
def sourceLimitingDerivativeEquiv (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingInputVariations gamma b ≃L[ℝ] IndependentDoublingResiduals gamma b :=
  (LinearEquiv.ofBijective (sourceLimitingDerivative gamma b).toLinearMap
    (sourceLimitingDerivative_bijective gamma b)).toContinuousLinearEquiv

/-- The equivalence's forward map is EXACTLY the actual original fderiv. -/
theorem sourceLimitingDerivativeEquiv_toContinuousLinearMap (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    (sourceLimitingDerivativeEquiv gamma b).toContinuousLinearMap = sourceLimitingDerivative gamma b := by
  apply ContinuousLinearMap.ext
  intro v
  rfl


end SteklovLean.Realization.Finite


