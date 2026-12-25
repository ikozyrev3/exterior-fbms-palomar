module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.FilledCylinderUnitPatch

@[expose] public section

/-! Uniform lower-order Holder bounds follow from the six actual jet
value bounds and compatibility, including the closed radial boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_0614de04_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledC2_lower_coordinate_pair_variation {a B : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (i : Fin 3)
    (hb : ∀ (j : Fin 6) (p : FilledCylinder a), |values (U.val j) p|≤B)
    (s t : Ici a) (x y : ℝ) :
    |values (U.val i.castSucc.castSucc.castSucc) (s,(x : AddCircle (2*Real.pi)))-
      values (U.val i.castSucc.castSucc.castSucc) (t,(y : AddCircle (2*Real.pi)))|≤
      B*|s.val-t.val|+B*|x-y| := by
  have hsR : (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1=i.castSucc.castSucc.castSucc := by
    fin_cases i <;> rfl
  have hsA : (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1=i.castSucc.castSucc.castSucc := by
    fin_cases i <;> rfl
  have hret (z : Ici a) : halfLineRetraction a z.val=z := Subtype.ext (halfLineRetraction_eq z.property)
  have hrad (z : ℝ) (hz : z∈Ici a) :
      HasDerivWithinAt (fun w => values (U.val i.castSucc.castSucc.castSucc)
        (halfLineRetraction a w,(x : AddCircle (2*Real.pi))))
        (values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2)
          (halfLineRetraction a z,(x : AddCircle (2*Real.pi)))) (Ici a) z := by
    have h := filledC2HolderJet_radial_derivative U i (⟨z,hz⟩ : Ici a) (x : AddCircle (2*Real.pi))
    rw [hsR] at h
    simpa only [hret (⟨z,hz⟩ : Ici a)] using! h
  have hr := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hrad
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb _ _) (convex_Ici a) t.property s.property
  have hr' : |values (U.val i.castSucc.castSucc.castSucc) (s,(x : AddCircle (2*Real.pi)))-
      values (U.val i.castSucc.castSucc.castSucc) (t,(x : AddCircle (2*Real.pi)))|≤B*|s.val-t.val| := by
    simpa only [hret s,hret t,Real.norm_eq_abs] using hr
  have hang (z : ℝ) (_ : z∈(univ : Set ℝ)) :
      HasDerivWithinAt (fun w : ℝ => values (U.val i.castSucc.castSucc.castSucc)
        (t,(w : AddCircle (2*Real.pi))))
        (values (U.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(z : AddCircle (2*Real.pi)))) univ z := by
    have h := filledC2HolderJet_angular_derivative U i t z
    rw [hsA] at h
    exact h.hasDerivWithinAt
  have ha := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hang
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb _ _) convex_univ (mem_univ y) (mem_univ x)
  have ha' : |values (U.val i.castSucc.castSucc.castSucc) (t,(x : AddCircle (2*Real.pi)))-
      values (U.val i.castSucc.castSucc.castSucc) (t,(y : AddCircle (2*Real.pi)))|≤B*|x-y| := by
    simpa only [Real.norm_eq_abs] using ha
  exact (abs_sub_le _ _ _).trans (add_le_add hr' ha')

theorem filledC2_lower_coordinate_unit_lipschitz {a B : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hB : 0≤B) (i : Fin 3)
    (hb : ∀ (j : Fin 6) (p : FilledCylinder a), |values (U.val j) p|≤B)
    (t : Ici a) (θ : ℝ) (x y : FilledUnitPatch t.val) :
    |values (U.val i.castSucc.castSucc.castSucc) (filledUnitPatchMap t θ x)-
      values (U.val i.castSucc.castSucc.castSucc) (filledUnitPatchMap t θ y)|≤(2*B)*dist x y := by
  have h := filledC2_lower_coordinate_pair_variation U i hb
    (⟨x.1.val,t.property.trans x.1.property.1⟩ : Ici a)
    (⟨y.1.val,t.property.trans y.1.property.1⟩ : Ici a) (θ+x.2.val) (θ+y.2.val)
  have hx : |x.1.val-y.1.val|≤dist x y := le_max_left _ _
  have hy : |x.2.val-y.2.val|≤dist x y := le_max_right _ _
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hx hB)
    (by convert mul_le_mul_of_nonneg_left hy hB using 1 <;> congr 2 <;> ring)).trans_eq (by ring))


end Steklov.Realization.Analytic
