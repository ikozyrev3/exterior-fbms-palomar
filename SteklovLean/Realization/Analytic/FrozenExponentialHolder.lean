module

public import SteklovLean.Realization.Analytic.FilledCylinderMultipliers
public import SteklovLean.Realization.Analytic.Holder.SourceProduct
public import SteklovLean.Realization.Analytic.NeckGlobalSourceExtension

@[expose] public section

/-! Genuine bounded Holder representatives of an exponentially conjugated
frozen source on each anchored half-space, retaining the original exponent. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def frozenRelativeHeight (a b : ℝ) : C(GlobalAngularCylinder,FilledCylinder 0) :=
  ⟨fun p => (halfLineRetraction 0 ((halfLineRetraction a p.1).val-b),p.2),
    (((halfLineRetraction 0).continuous.comp
      (((halfLineRetraction a).continuous.subtype_val.comp continuous_fst).sub continuous_const)).prodMk continuous_snd)⟩

theorem lipschitzWith_frozenRelativeHeight (a b : ℝ) : LipschitzWith 1 (frozenRelativeHeight a b) := by
  have hmax : LipschitzWith 1 (fun s : ℝ => max a s) := by
    simpa only [id_eq,max_eq_right (show (0 : ℝ≥0)≤1 by norm_num)] using
      (LipschitzWith.const a).max LipschitzWith.id
  have hin : LipschitzWith 1 (fun s : ℝ => max a s-b) := by
    apply LipschitzWith.of_dist_le_mul
    intro s r
    have he : dist (max a s-b) (max a r-b)=dist (max a s) (max a r) := by
      rw [Real.dist_eq,Real.dist_eq]
      congr 1
      ring
    rw [he]
    exact hmax.dist_le_mul s r
  have h : LipschitzWith 1 (fun s : ℝ => max 0 (max a s-b)) := by
    simpa only [max_eq_right (show (0 : ℝ≥0)≤1 by norm_num)] using (LipschitzWith.const (0 : ℝ)).max hin
  apply LipschitzWith.of_dist_le_mul
  intro p z
  have hr := h.dist_le_mul p.1 z.1
  simp only [NNReal.coe_one,one_mul] at hr
  change max (dist (max 0 (max a p.1-b)) (max 0 (max a z.1-b))) (dist p.2 z.2)≤
    (1 : ℝ)*max (dist p.1 z.1) (dist p.2 z.2)
  rw [one_mul]
  exact max_le (hr.trans (le_max_left _ _)) (le_max_right _ _)

def frozenDecayValues {α : ℝ≥0} (a δ : ℝ) (W : Source GlobalAngularCylinder α) (p : GlobalAngularCylinder) : ℝ :=
  Real.exp (-δ*max a p.1)*values W p

def anchoredFrozenDecaySource {α : ℝ≥0} {δ : ℝ} (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (a t L : ℝ) (W : Source GlobalAngularCylinder α) : Source GlobalAngularCylinder α :=
  sourceProduct (Real.exp (δ*L) • nonexpandingSourcePullback (frozenRelativeHeight a (t-L))
    (lipschitzWith_frozenRelativeHeight a (t-L))
    (filledCylinderDecayWeightSource (a := 0) hα1 (by norm_num) hδ hδ1)) W

theorem norm_anchoredFrozenDecaySource_le {α : ℝ≥0} {δ : ℝ}
    (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1) (a t L : ℝ) (W : Source GlobalAngularCylinder α) :
    ‖anchoredFrozenDecaySource hα1 hδ hδ1 a t L W‖≤4*Real.exp (δ*L)*‖W‖ := by
  have hp := (norm_nonexpandingSourcePullback_le (frozenRelativeHeight a (t-L))
    (lipschitzWith_frozenRelativeHeight a (t-L))
    (filledCylinderDecayWeightSource (a := 0) hα1 (by norm_num) hδ hδ1)).trans
    (norm_filledCylinderDecayWeightSource_le (a := 0) hα1 (by norm_num) hδ hδ1)
  have hscaled := mul_le_mul_of_nonneg_left hp (Real.exp_pos (δ*L)).le
  apply (norm_sourceProduct_le _ W).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscaled (by norm_num : (0 : ℝ)≤2))
    (norm_nonneg W)).trans_eq (by ring)

theorem anchoredFrozenDecaySource_values {α : ℝ≥0} {δ : ℝ}
    (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1) (a t L : ℝ) (W : Source GlobalAngularCylinder α)
    (p : GlobalAngularCylinder) (hp : t-L≤p.1) :
    values (anchoredFrozenDecaySource hα1 hδ hδ1 a t L W) p=
      Real.exp (δ*t)*frozenDecayValues a δ W p := by
  have hlow : t-L≤max a p.1 := hp.trans (le_max_right _ _)
  change (Real.exp (δ*L)*Real.exp (-δ*max 0 (max a p.1-(t-L))))*values W p=_
  rw [max_eq_right (sub_nonneg.mpr hlow)]
  have he : Real.exp (δ*L)*Real.exp (-δ*(max a p.1-(t-L)))=
      Real.exp (δ*t)*Real.exp (-δ*max a p.1) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]
  unfold frozenDecayValues
  ring


end Steklov.Realization.Analytic
