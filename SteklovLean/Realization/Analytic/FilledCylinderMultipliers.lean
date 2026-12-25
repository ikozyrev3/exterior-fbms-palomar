module

public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! Actual bounded same-exponent Holder carriers of the decaying weight and
Jacobi potential on the closed filled end, with uniform explicit norms. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck

theorem filledCylinderDecayWeight_lipschitz {a δ : ℝ} (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)
    (p z : FilledCylinder a) :
    |Real.exp (-δ*p.1.val)-Real.exp (-δ*z.1.val)|≤dist p z := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-δ*s)) (-δ*Real.exp (-δ*t)) t := by
    convert! (Real.hasDerivAt_exp (-δ*t)).comp t ((hasDerivAt_id t).const_mul (-δ)) using 1 <;> ring
  have hb (t : ℝ) (ht : t ∈ Ici a) : ‖-δ*Real.exp (-δ*t)‖≤(1 : ℝ) := by
    have he : Real.exp (-δ*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha.trans ht,hδ])
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hδ,abs_of_pos (Real.exp_pos _)]
    nlinarith only [he,hδ,hδ1,Real.exp_pos (-δ*t)]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (hd t).hasDerivWithinAt)
    hb (convex_Ici a) z.1.property p.1.property
  exact (show |Real.exp (-δ*p.1.val)-Real.exp (-δ*z.1.val)|≤|p.1.val-z.1.val| by
    simpa only [Real.norm_eq_abs,one_mul] using h).trans (le_max_left _ _)

def filledCylinderDecayWeightSource {a δ : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) : FilledCylinderSource a α :=
  boundedLipschitzHolderSource hα1
    ⟨fun p => Real.exp (-δ*p.1.val),Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))⟩ 1 1
    (fun p => by
      change |Real.exp (-δ*p.1.val)|≤1
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith only [ha.trans p.1.property,hδ]))
    (by norm_num) (fun p z => by
      change |Real.exp (-δ*p.1.val)-Real.exp (-δ*z.1.val)|≤1*dist p z
      simpa only [one_mul] using filledCylinderDecayWeight_lipschitz ha hδ hδ1 p z)


theorem norm_filledCylinderDecayWeightSource_le {a δ : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) :
    ‖filledCylinderDecayWeightSource hα1 ha hδ hδ1‖≤2 := by
  exact (norm_boundedLipschitzHolderSource_le hα1 _ 1 1 (by norm_num) _ (by norm_num) _).trans_eq (by norm_num)

theorem filledCylinderPotential_lipschitz {a : ℝ} (p z : FilledCylinder a) :
    |2*neckPotential p.1.val-2*neckPotential z.1.val|≤4*dist p z := by
  have hd (t : ℝ) : HasDerivAt (fun x => 2*neckPotential x) (-4*zeroField t*neckPotential t) t := by
    convert! (hasDerivAt_neckPotential t).const_mul 2 using 1 <;> ring
  have hb (t : ℝ) : ‖-4*zeroField t*neckPotential t‖≤(4 : ℝ) := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    have h := mul_le_mul (abs_zeroField_le t) (abs_neckPotential_le t) (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)
    norm_num only [abs_of_neg (by norm_num : (-4 : ℝ)<0),neg_neg]
    nlinarith only [h]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ (univ : Set ℝ)) => (hd t).hasDerivWithinAt) (fun t _ => hb t)
    convex_univ (mem_univ z.1.val) (mem_univ p.1.val)
  exact (show |2*neckPotential p.1.val-2*neckPotential z.1.val|≤4*|p.1.val-z.1.val| by
    simpa only [Real.norm_eq_abs] using h).trans
      (mul_le_mul_of_nonneg_left (show |p.1.val-z.1.val|≤dist p z from le_max_left _ _) (by norm_num))

def filledCylinderPotentialSource (a : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : FilledCylinderSource a α :=
  boundedLipschitzHolderSource hα1
    ⟨fun p => 2*neckPotential p.1.val,continuous_const.mul
      ((continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_neckPotential t).continuousAt)).comp
        (continuous_subtype_val.comp continuous_fst))⟩ 2 4
    (fun p => by
      change |2*neckPotential p.1.val|≤2
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      linarith [abs_neckPotential_le p.1.val]) (by norm_num) (fun p z => by
      change |2*neckPotential p.1.val-2*neckPotential z.1.val|≤4*dist p z
      exact filledCylinderPotential_lipschitz p z)


theorem norm_filledCylinderPotentialSource_le (a : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖filledCylinderPotentialSource a hα1‖≤4 := by
  exact (norm_boundedLipschitzHolderSource_le hα1 _ 2 4 (by norm_num) _ (by norm_num) _).trans_eq (by norm_num)

end Steklov.Realization.Analytic
