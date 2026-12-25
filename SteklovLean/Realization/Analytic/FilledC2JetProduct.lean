module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! Actual Leibniz products in the complete compatible closed-end C2 Holder
carrier. All six compatibility edges are proved, including the boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set
local instance localInstance_30f115ec_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledSource_add_value {a : ℝ} {α : ℝ≥0}
    (f g : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (f+g) p=values f p+values g p := rfl

theorem filledSource_smul_value {a : ℝ} {α : ℝ≥0}
    (c : ℝ) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (c • f) p=c*values f p := rfl

def filledC2ProductCoordinates {a : ℝ} {α : ℝ≥0} (U V : FilledC2HolderJet a α) : FilledC2HolderAmbient a α :=
  ![sourceProduct (U.val 0) (V.val 0),
    sourceProduct (U.val 1) (V.val 0)+sourceProduct (U.val 0) (V.val 1),
    sourceProduct (U.val 2) (V.val 0)+sourceProduct (U.val 0) (V.val 2),
    sourceProduct (U.val 3) (V.val 0)+(2 : ℝ) • sourceProduct (U.val 1) (V.val 1)+sourceProduct (U.val 0) (V.val 3),
    sourceProduct (U.val 4) (V.val 0)+sourceProduct (U.val 1) (V.val 2)+
      sourceProduct (U.val 2) (V.val 1)+sourceProduct (U.val 0) (V.val 4),
    sourceProduct (U.val 5) (V.val 0)+(2 : ℝ) • sourceProduct (U.val 2) (V.val 2)+sourceProduct (U.val 0) (V.val 5)]

def filledC2JetProduct {a : ℝ} {α : ℝ≥0} (U V : FilledC2HolderJet a α) : FilledC2HolderJet a α := by
  refine ⟨filledC2ProductCoordinates U V,?_⟩
  apply (mem_filledC2JetSubmodule_iff _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply filledRadialCompatible_of_hasDerivWithinAt
    intro t ht θ
    have h := (filledC2HolderJet_radial_derivative U 0 ⟨t,ht⟩ θ).mul
      (filledC2HolderJet_radial_derivative V 0 ⟨t,ht⟩ θ)
    have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
    simp only [hr] at h
    convert! h using 1 <;> simp [filledC2ProductCoordinates,filledC2EdgeIndices,
      filledSource_add_value,filledSource_smul_value] <;> ring
  · apply filledRadialCompatible_of_hasDerivWithinAt
    intro t ht θ
    have h := ((filledC2HolderJet_radial_derivative U 1 ⟨t,ht⟩ θ).mul
      (filledC2HolderJet_radial_derivative V 0 ⟨t,ht⟩ θ)).add
      ((filledC2HolderJet_radial_derivative U 0 ⟨t,ht⟩ θ).mul
        (filledC2HolderJet_radial_derivative V 1 ⟨t,ht⟩ θ))
    have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
    simp only [hr] at h
    convert! h using 1 <;> simp [filledC2ProductCoordinates,filledC2EdgeIndices,
      filledSource_add_value,filledSource_smul_value] <;> ring
  · apply filledRadialCompatible_of_hasDerivWithinAt
    intro t ht θ
    have h := ((filledC2HolderJet_radial_derivative U 2 ⟨t,ht⟩ θ).mul
      (filledC2HolderJet_radial_derivative V 0 ⟨t,ht⟩ θ)).add
      ((filledC2HolderJet_radial_derivative U 0 ⟨t,ht⟩ θ).mul
        (filledC2HolderJet_radial_derivative V 2 ⟨t,ht⟩ θ))
    have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
    simp only [hr] at h
    convert! h using 1 <;> simp [filledC2ProductCoordinates,filledC2EdgeIndices,
      filledSource_add_value,filledSource_smul_value] <;> ring
  · apply filledAngularCompatible_of_hasDerivAt
    intro t x
    have h := (filledC2HolderJet_angular_derivative U 0 t x).mul
      (filledC2HolderJet_angular_derivative V 0 t x)
    convert! h using 1 <;> simp [filledC2ProductCoordinates,filledC2EdgeIndices,
      filledSource_add_value,filledSource_smul_value] <;> ring
  · apply filledAngularCompatible_of_hasDerivAt
    intro t x
    have h := ((filledC2HolderJet_angular_derivative U 1 t x).mul
      (filledC2HolderJet_angular_derivative V 0 t x)).add
      ((filledC2HolderJet_angular_derivative U 0 t x).mul
        (filledC2HolderJet_angular_derivative V 1 t x))
    convert! h using 1 <;> simp [filledC2ProductCoordinates,filledC2EdgeIndices,
      filledSource_add_value,filledSource_smul_value] <;> ring
  · apply filledAngularCompatible_of_hasDerivAt
    intro t x
    have h := ((filledC2HolderJet_angular_derivative U 2 t x).mul
      (filledC2HolderJet_angular_derivative V 0 t x)).add
      ((filledC2HolderJet_angular_derivative U 0 t x).mul
        (filledC2HolderJet_angular_derivative V 2 t x))
    convert! h using 1 <;> simp [filledC2ProductCoordinates,filledC2EdgeIndices,
      filledSource_add_value,filledSource_smul_value] <;> ring

theorem filledC2JetProduct_value {a : ℝ} {α : ℝ≥0} (U V : FilledC2HolderJet a α) (p : FilledCylinder a) :
    values ((filledC2JetProduct U V).val 0) p=values (U.val 0) p*values (V.val 0) p := rfl

theorem norm_filledC2JetProduct_le {a : ℝ} {α : ℝ≥0} (U V : FilledC2HolderJet a α) :
    ‖filledC2JetProduct U V‖≤8*‖U‖*‖V‖ := by
  have hp (i j : Fin 6) : ‖sourceProduct (U.val i) (V.val j)‖≤2*‖U‖*‖V‖ :=
    (norm_sourceProduct_le _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm U.val i) (by norm_num : (0 : ℝ)≤2))
        (norm_le_pi_norm V.val j) (norm_nonneg _) (by positivity))
  have h2 (i j : Fin 6) : ‖(2 : ℝ) • sourceProduct (U.val i) (V.val j)‖≤4*‖U‖*‖V‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left (hp i j) (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring)
  have hadd (i j k l : Fin 6) : ‖sourceProduct (U.val i) (V.val j)+sourceProduct (U.val k) (V.val l)‖≤4*‖U‖*‖V‖ :=
    (norm_add_le _ _).trans ((add_le_add (hp i j) (hp k l)).trans_eq (by ring))
  have hthree (i j k l m n : Fin 6) :
      ‖sourceProduct (U.val i) (V.val j)+(2 : ℝ) • sourceProduct (U.val k) (V.val l)+
        sourceProduct (U.val m) (V.val n)‖≤8*‖U‖*‖V‖ :=
    (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (hp i j) (h2 k l))) (hp m n)).trans_eq (by ring))
  have hfour : ‖sourceProduct (U.val 4) (V.val 0)+sourceProduct (U.val 1) (V.val 2)+
      sourceProduct (U.val 2) (V.val 1)+sourceProduct (U.val 0) (V.val 4)‖≤8*‖U‖*‖V‖ :=
    (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (hadd 4 0 1 2) (hp 2 1))) (hp 0 4)).trans_eq (by ring))
  apply norm_filledC2HolderJet_le _ (by positivity)
  intro i
  fin_cases i
  · exact (hp 0 0).trans (by nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)])
  · exact (hadd 1 0 0 1).trans (by nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)])
  · exact (hadd 2 0 0 2).trans (by nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)])
  · exact hthree 3 0 1 1 0 3
  · exact hfour
  · exact hthree 5 0 2 2 0 5

end Steklov.Realization.Analytic
