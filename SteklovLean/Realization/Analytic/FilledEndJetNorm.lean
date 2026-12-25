module

public import SteklovLean.Realization.Analytic.FilledCylinderEndC2Jet

@[expose] public section

/-! Complete norm control of the actual unweighted end jet, including every
differentiated exponential term. This is the same jet used by the PDE. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem norm_filledCylinderConstantC2Jet_le (a : ℝ) (α : ℝ≥0) (C : ℝ) :
    ‖filledCylinderConstantC2Jet a α C‖≤|C| := by
  apply norm_filledC2HolderJet_le _ (abs_nonneg C)
  intro i
  fin_cases i
  · change ‖filledCylinderConstantSource a α C‖≤|C|
    unfold filledCylinderConstantSource
    apply (norm_ofBounded_le _ (by norm_num : (0 : ℝ)≤0) _).trans
    apply max_le
    · apply (BoundedContinuousFunction.norm_le (abs_nonneg C)).mpr
      intro p
      exact le_rfl
    · exact abs_nonneg C
  all_goals change ‖(0 : FilledCylinderSource a α)‖≤|C|
  all_goals simpa only [norm_zero] using abs_nonneg C

theorem norm_filledCylinderUnweightC2Jet_le {a δ : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)
    (U : FilledC2HolderJet a α) :
    ‖filledCylinderUnweightC2Jet hα1 ha hδ hδ1 U‖≤16*‖U‖ := by
  let w := filledCylinderDecayWeightSource hα1 ha hδ hδ1
  have hw (q : FilledCylinderSource a α) : ‖sourceProduct w q‖≤4*‖q‖ := by
    have hb := norm_filledCylinderDecayWeightSource_le hα1 ha hδ hδ1
    exact (norm_sourceProduct_le w q).trans (by nlinarith [norm_nonneg q])
  have hn (i : Fin 6) : ‖U.val i‖≤‖U‖ := norm_filledC2HolderJet_coordinate_le U i
  have hδabs : |δ|≤1 := by rw [abs_of_nonneg hδ]; exact hδ1
  have h2δabs : |2*δ|≤2 := by rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]; linarith
  have hδsq : |δ^2|≤1 := by rw [abs_of_nonneg (sq_nonneg δ)]; nlinarith
  have hlinear (i j k : Fin 6) (s r : ℝ) (hs : |s|≤2) (hr : |r|≤1) :
      ‖U.val i+s • U.val j+r • U.val k‖≤4*‖U‖ := by
    have hb := (norm_add_le (U.val i+s • U.val j) (r • U.val k)).trans
      (add_le_add (norm_add_le (U.val i) (s • U.val j)) le_rfl)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hb
    have h1 := mul_le_mul hs (hn j) (norm_nonneg _) (by norm_num : (0 : ℝ)≤2)
    have h2 := mul_le_mul hr (hn k) (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)
    nlinarith [hn i]
  have hone (i j : Fin 6) : ‖U.val i-δ • U.val j‖≤4*‖U‖ := by
    have hb := hlinear i j j (-δ) 0 (by rw [abs_neg]; linarith) (by norm_num)
    simpa only [zero_smul,add_zero,neg_smul,sub_eq_add_neg] using hb
  have hrr : ‖U.val 3-(2*δ) • U.val 1+δ^2 • U.val 0‖≤4*‖U‖ := by
    have hb := hlinear 3 1 0 (-(2*δ)) (δ^2) (by rw [abs_neg]; exact h2δabs) hδsq
    simpa only [neg_smul,sub_eq_add_neg] using hb
  apply norm_filledC2HolderJet_le _ (by positivity : (0 : ℝ)≤16*‖U‖)
  intro i
  fin_cases i
  · change ‖sourceProduct w (U.val 0)‖≤_
    exact (hw _).trans (by nlinarith [hn 0,norm_nonneg U])
  · change ‖sourceProduct w (U.val 1-δ • U.val 0)‖≤_
    exact (hw _).trans ((mul_le_mul_of_nonneg_left (hone 1 0) (by norm_num : (0 : ℝ)≤4)).trans_eq (by ring))
  · change ‖sourceProduct w (U.val 2)‖≤_
    exact (hw _).trans (by nlinarith [hn 2,norm_nonneg U])
  · change ‖sourceProduct w (U.val 3-(2*δ) • U.val 1+δ^2 • U.val 0)‖≤_
    exact (hw _).trans ((mul_le_mul_of_nonneg_left hrr (by norm_num : (0 : ℝ)≤4)).trans_eq (by ring))
  · change ‖sourceProduct w (U.val 4-δ • U.val 2)‖≤_
    exact (hw _).trans ((mul_le_mul_of_nonneg_left (hone 4 2) (by norm_num : (0 : ℝ)≤4)).trans_eq (by ring))
  · change ‖sourceProduct w (U.val 5)‖≤_
    exact (hw _).trans (by nlinarith [hn 5,norm_nonneg U])

theorem norm_filledCylinderEndC2Jet_le {a δ : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet a α) :
    ‖filledCylinderEndC2Jet hα1 ha hδ hδ1 C U‖≤|C|+16*‖U‖ := by
  exact (norm_add_le (filledCylinderConstantC2Jet a α C)
    (filledCylinderUnweightC2Jet hα1 ha hδ hδ1 U)).trans
    (add_le_add (norm_filledCylinderConstantC2Jet_le a α C)
      (norm_filledCylinderUnweightC2Jet_le hα1 ha hδ hδ1 U))

end Steklov.Realization.Analytic
