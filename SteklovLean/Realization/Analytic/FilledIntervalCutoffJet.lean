module

public import SteklovLean.Realization.Analytic.FilledC2JetProduct
public import SteklovLean.Realization.Analytic.FilledCylinderRadialC2Jet
public import SteklovLean.Realization.Analytic.FilledCylinderUnitHeight
public import SteklovLean.Realization.Analytic.FilledIntervalCutoffField
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift

@[expose] public section

/-! Compatible interval-retaining cutoff jets with explicit width bounds. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledIntervalCutoffBound (k : ℝ) (n : ℕ) : ℝ := max 1 (k^n*filledRadialCutoffBound n)

theorem filledIntervalCutoffBound_nonneg (k : ℝ) (n : ℕ) : 0≤filledIntervalCutoffBound k n :=
  (by norm_num : (0 : ℝ)≤1).trans (le_max_left _ _)

theorem abs_filledIntervalCutoffField_le {k : ℝ} (hk : 0≤k) (l r : ℝ) (n : ℕ) (t : ℝ) :
    |filledIntervalCutoffField k l r n t|≤filledIntervalCutoffBound k n := by
  unfold filledIntervalCutoffField
  split_ifs with hl hr hn
  · exact (abs_filledScaledCutoffField_le hk l n t).trans (le_max_right _ _)
  · exact (abs_filledScaledCutoffField_le hk r n t).trans (le_max_right _ _)
  · exact (show |(1 : ℝ)|≤1 by norm_num).trans (le_max_left _ _)
  · exact (show |(0 : ℝ)|≤1 by norm_num).trans (le_max_left _ _)

theorem filledIntervalCutoffField_continuous (k : ℝ) {l r : ℝ} (hlr : l≤r) (n : ℕ) :
    Continuous (filledIntervalCutoffField k l r n) :=
  continuous_iff_continuousAt.mpr (fun t => (filledIntervalCutoffField_hasDerivAt k hlr n t).continuousAt)

theorem filledIntervalCutoffField_lipschitz {a k l r : ℝ} (hk : 0≤k) (hlr : l≤r) (n : ℕ)
    (p q : FilledCylinder a) :
    |filledIntervalCutoffField k l r n p.1.val-filledIntervalCutoffField k l r n q.1.val|≤
      filledIntervalCutoffBound k (n+1)*dist p q := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t∈(univ : Set ℝ)) => (filledIntervalCutoffField_hasDerivAt k hlr n t).hasDerivWithinAt)
    (fun t _ => (show ‖filledIntervalCutoffField k l r (n+1) t‖≤_ by
      simpa only [Real.norm_eq_abs] using abs_filledIntervalCutoffField_le hk l r (n+1) t))
    convex_univ (mem_univ q.1.val) (mem_univ p.1.val)
  exact (show |filledIntervalCutoffField k l r n p.1.val-filledIntervalCutoffField k l r n q.1.val|≤
      filledIntervalCutoffBound k (n+1)*|p.1.val-q.1.val| by
        simpa only [Real.norm_eq_abs] using h).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (filledIntervalCutoffBound_nonneg _ _))

def filledIntervalCutoffSource {a k l r : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (hk : 0≤k) (hlr : l≤r) (n : ℕ) : FilledCylinderSource a α :=
  boundedLipschitzHolderSource hα1
    ⟨fun p => filledIntervalCutoffField k l r n p.1.val,
      (filledIntervalCutoffField_continuous k hlr n).comp (continuous_subtype_val.comp continuous_fst)⟩
    (filledIntervalCutoffBound k n) (filledIntervalCutoffBound k (n+1))
    (fun p => abs_filledIntervalCutoffField_le hk l r n p.1.val)
    (filledIntervalCutoffBound_nonneg _ _) (filledIntervalCutoffField_lipschitz hk hlr n)


theorem norm_filledIntervalCutoffSource_le {a k l r : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (hk : 0≤k) (hlr : l≤r) (n : ℕ) :
    ‖filledIntervalCutoffSource (a := a) hα1 hk hlr n‖≤
      max (2*filledIntervalCutoffBound k n) (filledIntervalCutoffBound k (n+1)) :=
  norm_boundedLipschitzHolderSource_le hα1 _ _ _ (filledIntervalCutoffBound_nonneg _ _) _
    (filledIntervalCutoffBound_nonneg _ _) _

def filledIntervalCutoffJet {a k l r : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (hk : 0≤k) (hlr : l≤r) : FilledC2HolderJet a α :=
  filledCylinderRadialC2Jet (filledIntervalCutoffSource hα1 hk hlr 0)
    (filledIntervalCutoffSource hα1 hk hlr 1) (filledIntervalCutoffSource hα1 hk hlr 2)
    (filledIntervalCutoffField k l r 0) (filledIntervalCutoffField k l r 1) (filledIntervalCutoffField k l r 2)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun t _ => (filledIntervalCutoffField_hasDerivAt k hlr 0 t).hasDerivWithinAt)
    (fun t _ => (filledIntervalCutoffField_hasDerivAt k hlr 1 t).hasDerivWithinAt)

theorem filledIntervalCutoffJet_plateau_coordinates {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (p : FilledCylinder a)
    (hp : p.1.val∈Icc l r) (i : Fin 6) :
    values ((filledIntervalCutoffJet hα1 hk hlr).val i) p=if i=0 then 1 else 0 := by
  fin_cases i
  · exact filledIntervalCutoffField_inside 0 hp.1 hp.2
  · exact filledIntervalCutoffField_inside 1 hp.1 hp.2
  · rfl
  · exact filledIntervalCutoffField_inside 2 hp.1 hp.2
  · rfl
  · rfl

theorem filledIntervalCutoffJet_zero_left {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (p : FilledCylinder a)
    (hp : p.1.val<l) (hgap : 2 < |k*(p.1.val-l)|) (i : Fin 6) :
    values ((filledIntervalCutoffJet hα1 hk hlr).val i) p=0 := by
  have hz (n : ℕ) : filledIntervalCutoffField k l r n p.1.val=0 := by
    rw [filledIntervalCutoffField_left n hp,filledScaledCutoffField,
      filledRadialCutoffDerivative_zero_outside hgap n,mul_zero]
  fin_cases i
  · exact hz 0
  · exact hz 1
  · rfl
  · exact hz 2
  · rfl
  · rfl

theorem filledIntervalCutoffJet_zero_right {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (p : FilledCylinder a)
    (hp : r<p.1.val) (hgap : 2 < |k*(p.1.val-r)|) (i : Fin 6) :
    values ((filledIntervalCutoffJet hα1 hk hlr).val i) p=0 := by
  have hz (n : ℕ) : filledIntervalCutoffField k l r n p.1.val=0 := by
    rw [filledIntervalCutoffField_right hlr n hp,filledScaledCutoffField,
      filledRadialCutoffDerivative_zero_outside hgap n,mul_zero]
  fin_cases i
  · exact hz 0
  · exact hz 1
  · rfl
  · exact hz 2
  · rfl
  · rfl

def filledIntervalCutoffProfileBound : ℝ := 1+filledRadialCutoffBound 0+
  filledRadialCutoffBound 1+filledRadialCutoffBound 2+filledRadialCutoffBound 3

theorem filledIntervalCutoffProfileBound_one_le : 1≤filledIntervalCutoffProfileBound := by
  unfold filledIntervalCutoffProfileBound
  linarith [filledRadialCutoffBound_nonneg 0,filledRadialCutoffBound_nonneg 1,
    filledRadialCutoffBound_nonneg 2,filledRadialCutoffBound_nonneg 3]

theorem filledIntervalCutoffBound_le_cubic {k : ℝ} (hk : 1≤k) {n : ℕ} (hn : n≤3) :
    filledIntervalCutoffBound k n≤k^3*filledIntervalCutoffProfileBound := by
  have hk0 : 0≤k := le_trans (by norm_num) hk
  have hB : filledRadialCutoffBound n≤filledIntervalCutoffProfileBound := by
    interval_cases n <;> unfold filledIntervalCutoffProfileBound <;>
      linarith [filledRadialCutoffBound_nonneg 0,filledRadialCutoffBound_nonneg 1,
        filledRadialCutoffBound_nonneg 2,filledRadialCutoffBound_nonneg 3]
  have hpow : 1≤k^3 := by
    simpa only [pow_zero] using pow_le_pow_right₀ hk (show (0 : ℕ)≤3 by omega)
  apply max_le
  · calc
      (1 : ℝ)≤k^3 := hpow
      _ = k^3*1 := by ring
      _ ≤ k^3*filledIntervalCutoffProfileBound :=
        mul_le_mul_of_nonneg_left filledIntervalCutoffProfileBound_one_le (pow_nonneg hk0 3)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hn) (filledRadialCutoffBound_nonneg n)).trans
      (mul_le_mul_of_nonneg_left hB (pow_nonneg hk0 3))

theorem norm_filledIntervalCutoffJet_le_cubic {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 1≤k) (hlr : l≤r) :
    ‖filledIntervalCutoffJet (a := a) hα1 (le_trans (by norm_num) hk) hlr‖≤
      2*k^3*filledIntervalCutoffProfileBound := by
  have hk0 : 0≤k := le_trans (by norm_num) hk
  have hC : 0≤k^3*filledIntervalCutoffProfileBound :=
    mul_nonneg (pow_nonneg hk0 3) ((by norm_num : (0 : ℝ)≤1).trans filledIntervalCutoffProfileBound_one_le)
  have hb (n : ℕ) (hn : n≤2) :
      ‖filledIntervalCutoffSource (a := a) hα1 hk0 hlr n‖≤2*k^3*filledIntervalCutoffProfileBound := by
    apply (norm_filledIntervalCutoffSource_le hα1 hk0 hlr n).trans
    apply max_le
    · exact (mul_le_mul_of_nonneg_left (filledIntervalCutoffBound_le_cubic hk (by omega : n≤3))
        (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring)
    · exact (filledIntervalCutoffBound_le_cubic hk (by omega : n+1≤3)).trans (by nlinarith only [hC])
  exact norm_filledCylinderRadialC2Jet_le _ _ _ _ _ _ _ _ _ _ _ (by nlinarith only [hC])
    (hb 0 (by omega)) (hb 1 (by omega)) (hb 2 (by omega))

theorem filledIntervalCutoffJet_product_plateau {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (U : FilledC2HolderJet a α)
    (p : FilledCylinder a) (hp : p.1.val∈Icc l r) (i : Fin 6) :
    values ((filledC2JetProduct (filledIntervalCutoffJet hα1 hk hlr) U).val i) p=values (U.val i) p := by
  have hc := filledIntervalCutoffJet_plateau_coordinates hα1 hk hlr p hp
  fin_cases i <;> simp [filledC2JetProduct,filledC2ProductCoordinates,
    filledSource_add_value,filledSource_smul_value,sourceProduct_values,hc]

theorem filledIntervalCutoff_product_unit_jet_eq {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (U : FilledC2HolderJet a α)
    (t : Ici a) (hl : l≤t.val) (hr : t.val+1≤r) (θ : ℝ) (i : Fin 6) :
    filledUnitJet (filledC2JetProduct (filledIntervalCutoffJet hα1 hk hlr) U) t θ i=
      filledUnitJet U t θ i := by
  apply source_ext
  intro p
  apply filledIntervalCutoffJet_product_plateau
  change p.1.val∈Icc l r
  exact ⟨hl.trans p.1.property.1,p.1.property.2.trans hr⟩

theorem filledIntervalCutoff_product_unit_size_eq {a k l r : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (hk : 0≤k) (hlr : l≤r) (U : FilledC2HolderJet a α)
    (t : Ici a) (hl : l≤t.val) (hr : t.val+1≤r) (θ : ℝ) :
    filledUnitC2Size (filledC2JetProduct (filledIntervalCutoffJet hα1 hk hlr) U) t θ=
      filledUnitC2Size U t θ := by
  have he := funext (filledIntervalCutoff_product_unit_jet_eq hα1 hk hlr U t hl hr θ)
  unfold filledUnitC2Size
  rw [he]


end Steklov.Realization.Analytic
