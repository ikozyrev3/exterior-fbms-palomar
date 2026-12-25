module

public import SteklovLean.Realization.Analytic.FilledPhysicalCircleNormalJet
public import SteklovLean.Realization.Analytic.FilledPhysicalFirstCircleTrace

@[expose] public section

/-! A parameter-independent bound for the actual compatible C1 scaled
radial trace, in terms of the genuine full physical Euclidean patch norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_75a24b25_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_circleModeSourceProduct_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (sine : Bool) (q : Source (AddCircle (2*Real.pi)) α) :
    ‖sourceProduct (realAngularModeSource sine 1 α hα1) q‖≤4*‖q‖ := by
  have hm : ‖realAngularModeSource sine 1 α hα1‖≤2 := by
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using norm_realAngularModeSource_le sine (by omega : 1≤(1 : ℕ)) α hα1
  exact (norm_sourceProduct_le _ _).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ)≤2)) (norm_nonneg q)).trans_eq (by ring))

theorem norm_doubleCircleModeSourceProduct_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (sine cosine : Bool) (q : Source (AddCircle (2*Real.pi)) α) :
    ‖sourceProduct (realAngularModeSource sine 1 α hα1)
      (sourceProduct (realAngularModeSource cosine 1 α hα1) q)‖≤16*‖q‖ :=
  (norm_circleModeSourceProduct_le hα1 _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_circleModeSourceProduct_le hα1 _ _) (by norm_num : (0 : ℝ)≤4)).trans_eq (by ring))

theorem norm_filledPhysicalCircleNormalJet_le (d : ℝ) {k R : ℝ}
    (hk : 0<k) (hR : 0≤R) (base : ℝ×ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (hcircle : ∀ θ, holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k base)
    (hZ : ∀ θ, (⟨holePolarPoint R 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d k base)∈Z)
    (E : FilledC2HolderJet (filledDoublingA d) α)
    (hinterior : ∀ θ : AddCircle (2*Real.pi), filledDoublingA d<
      (filledDoublingCentreCover k base (Complex.equivRealProdCLM (holePolarPoint R 1 θ))).1) :
    ‖filledPhysicalCircleNormalJet hk hR base hα1 Z hcircle hZ E hinterior‖≤
      160*filledPhysicalScaledPatchC2Norm d hk base R Z E := by
  let T := filledPhysicalCircleCoordinateTrace (α := α) hk hR base Z hcircle hZ
  let N := filledPhysicalScaledPatchC2Norm d hk base R Z E
  let C := realAngularModeSource false 1 α hα1
  let S := realAngularModeSource true 1 α hα1
  let D := fun (b c : Bool) (j : Fin 3) => sourceProduct (realAngularModeSource b 1 α hα1)
    (sourceProduct (realAngularModeSource c 1 α hα1) (T 2 (E.val (⟨j.val+3,by omega⟩ : Fin 6))))
  have hN : 0≤N := by dsimp [N,filledPhysicalScaledPatchC2Norm]; positivity
  have hf (i : Fin 2) : R*‖T 1 (E.val (⟨i.val+1,by omega⟩ : Fin 6))‖≤4*N := by
    have he := filledPhysical_first_circle_trace_norm_le d hk hR base hα1 Z hcircle hZ E hinterior i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR] at he
    exact he
  have hD (b c : Bool) (j : Fin 3) : R^2*‖D b c j‖≤32*N := by
    have he := norm_doubleCircleModeSourceProduct_le hα1 b c (T 2 (E.val (⟨j.val+3,by omega⟩ : Fin 6)))
    have hs := filledPhysical_second_circle_trace_norm_le d hk hR base hα1 Z hcircle hZ E j
    calc
      _ ≤ R^2*(16*‖T 2 (E.val (⟨j.val+3,by omega⟩ : Fin 6))‖) := mul_le_mul_of_nonneg_left he (sq_nonneg R)
      _ = 16*(R^2*‖T 2 (E.val (⟨j.val+3,by omega⟩ : Fin 6))‖) := by ring
      _ ≤ 32*N := (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ)≤16)).trans_eq (by ring)
  have hp (b : Bool) (i : Fin 2) :
      ‖sourceProduct (realAngularModeSource b 1 α hα1) (T 1 (E.val (⟨i.val+1,by omega⟩ : Fin 6)))‖≤
        4*‖T 1 (E.val (⟨i.val+1,by omega⟩ : Fin 6))‖ := norm_circleModeSourceProduct_le hα1 _ _
  have hn : ‖filledPhysicalCircleNormalTrace hk hR base hα1 Z hcircle hZ E‖≤32*N := by
    rw [filledPhysicalCircleNormalTrace,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
    have he := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (hp false 0) (hp true 1))) hR
    exact he.trans (by nlinarith only [hf 0,hf 1])
  have ht : ‖filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E‖≤32*N := by
    rw [filledPhysicalCircleFirstTrace,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
    have hb := norm_add_le (-sourceProduct S (T 1 (E.val 1))) (sourceProduct C (T 1 (E.val 2)))
    rw [norm_neg] at hb
    have he := mul_le_mul_of_nonneg_left (hb.trans (add_le_add (hp true 0) (hp false 1))) hR
    exact he.trans (by nlinarith only [hf 0,hf 1])
  have hs : ‖-D true false 0+D false false 1-D true true 1+D true false 2‖≤
      ‖D true false 0‖+‖D false false 1‖+‖D true true 1‖+‖D true false 2‖ := by
    have ha := norm_add_le (-D true false 0) (D false false 1)
    rw [norm_neg] at ha
    have hb := norm_sub_le (-D true false 0+D false false 1) (D true true 1)
    have hc := norm_add_le (-D true false 0+D false false 1-D true true 1) (D true false 2)
    linarith only [ha,hb,hc]
  have hr : R^2*‖-D true false 0+D false false 1-D true true 1+D true false 2‖≤128*N := by
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg R)).trans
      (by nlinarith only [hD true false 0,hD false false 1,hD true true 1,hD true false 2])
  have hd : ‖filledPhysicalCircleNormalFirstTrace hk hR base hα1 Z hcircle hZ E‖≤160*N := by
    change ‖filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E+
      R^2 • (-D true false 0+D false false 1-D true true 1+D true false 2)‖≤160*N
    have he := norm_add_le (filledPhysicalCircleFirstTrace hk hR base hα1 Z hcircle hZ E)
      (R^2 • (-D true false 0+D false false 1-D true true 1+D true false 2))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg R)] at he
    linarith
  change max ‖filledPhysicalCircleNormalTrace hk hR base hα1 Z hcircle hZ E‖
    ‖filledPhysicalCircleNormalFirstTrace hk hR base hα1 Z hcircle hZ E‖≤160*N
  exact max_le (hn.trans (by nlinarith only [hN])) hd

end Steklov.Realization.Analytic
