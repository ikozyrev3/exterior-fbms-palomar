module

public import SteklovLean.Realization.Analytic.FilledPhysicalCircleDerivatives
public import SteklovLean.Realization.Analytic.FilledPhysicalPatchPointBounds
public import SteklovLean.Realization.Analytic.FilledPhysicalSecondCircleTrace
public import SteklovLean.Realization.Analytic.Holder.CircleSourceDerivativeNorm

@[expose] public section

/-! Scaled physical gradient circle traces have genuine Holder norm
bounded by the full physical patch norm, using their actual angular derivatives. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_ca3e9151_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledPhysical_first_circle_trace_norm_le (d : ℝ) {k R : ℝ}
    (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)
    (E : FilledC2HolderJet (filledDoublingA d) α)
    (hinterior : ∀ θ : AddCircle (2*Real.pi), filledDoublingA d<
      (filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1)
    (i : Fin 2) :
    ‖R • filledPhysicalCircleCoordinateTrace hk hR base Z hcircle hZ 1 (E.val (⟨i.val+1,by omega⟩ : Fin 6))‖≤
      4*filledPhysicalScaledPatchC2Norm d hk base R Z E := by
  let T := filledPhysicalCircleCoordinateTrace (α := α) hk hR base Z hcircle hZ
  let N := filledPhysicalScaledPatchC2Norm d hk base R Z E
  let F := R • T 1 (E.val (⟨i.val+1,by omega⟩ : Fin 6))
  let G := fun θ : AddCircle (2*Real.pi) => R^2*(-circleSine (2*Real.pi) 1 θ*
    values (T 2 (E.val (⟨i.val+3,by omega⟩ : Fin 6))) θ+
    circleCosine (2*Real.pi) 1 θ*values (T 2 (E.val (⟨i.val+4,by omega⟩ : Fin 6))) θ)
  have hN : 0≤N := by dsimp [N,filledPhysicalScaledPatchC2Norm]; positivity
  have hv : ∀ θ, |values F θ|≤N := by
    intro θ
    let z : filledDoublingComplexEndDomain d k base := ⟨holePolarPoint R 1 θ,hcircle θ⟩
    have hp := (filledPhysicalScaledPatchC2Norm_point_bounds d hk hR base Z E z (hZ θ)).2
    change |R*values (filledPhysicalCoordinateSource d hk base 1 (E.val (⟨i.val+1,by omega⟩ : Fin 6))) z|≤N
    rw [abs_mul,abs_of_nonneg hR]
    change R*(|values (filledPhysicalCoordinateSource d hk base 1 (E.val 1)) z|+
      |values (filledPhysicalCoordinateSource d hk base 1 (E.val 2)) z|)≤N at hp
    fin_cases i
    · change R*|values (filledPhysicalCoordinateSource d hk base 1 (E.val 1)) z|≤N
      nlinarith only [hp,mul_nonneg hR (abs_nonneg (values (filledPhysicalCoordinateSource d hk base 1 (E.val 2)) z))]
    · change R*|values (filledPhysicalCoordinateSource d hk base 1 (E.val 2)) z|≤N
      nlinarith only [hp,mul_nonneg hR (abs_nonneg (values (filledPhysicalCoordinateSource d hk base 1 (E.val 1)) z))]
  have hs (j : Fin 3) (θ : AddCircle (2*Real.pi)) :
      R^2*|values (T 2 (E.val (⟨j.val+3,by omega⟩ : Fin 6))) θ|≤2*N := by
    have hb := filledPhysical_second_circle_trace_norm_le d hk hR base hα1 Z hcircle hZ E j
    exact (mul_le_mul_of_nonneg_left (abs_values_le_norm _ θ) (sq_nonneg R)).trans hb
  have hg : ∀ θ, |G θ|≤4*N := by
    intro θ
    have h1 := hs i.castSucc θ
    have h2 := hs (⟨i.val+1,by omega⟩ : Fin 3) θ
    change R^2*|values (T 2 (E.val (⟨i.val+3,by omega⟩ : Fin 6))) θ|≤2*N at h1
    change R^2*|values (T 2 (E.val (⟨i.val+4,by omega⟩ : Fin 6))) θ|≤2*N at h2
    dsimp only [G]
    rw [abs_mul,abs_of_nonneg (sq_nonneg R)]
    have he := mul_le_mul_of_nonneg_left (abs_circle_tangent_pair_le θ
      (values (T 2 (E.val (⟨i.val+3,by omega⟩ : Fin 6))) θ)
      (values (T 2 (E.val (⟨i.val+4,by omega⟩ : Fin 6))) θ)) (sq_nonneg R)
    nlinarith only [he,h1,h2]
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => values F (y : AddCircle (2*Real.pi)))
      (G (x : AddCircle (2*Real.pi))) x := by
    intro x
    have he := (filledPhysicalCircleCoordinateTrace_hasDerivAt hk hR base Z hcircle hZ E hinterior
      (⟨i.val+1,by omega⟩ : Fin 3) 1 x).const_mul R
    change HasDerivAt (fun y : ℝ => values F (y : AddCircle (2*Real.pi))) _ x at he
    apply he.congr_deriv
    dsimp only [G]
    rw [circleFirstSine_real,circleFirstCosine_real]
    fin_cases i <;> simp [filledC2EdgeIndices] <;> ring
  have hb := norm_circleSource_le_of_derivative_bounds hα1 F G hN (by positivity : 0≤4*N) hv hg hd
  exact hb.trans (max_le (by linarith) le_rfl)

end Steklov.Realization.Analytic
