module

public import SteklovLean.Realization.Analytic.Holder.SourceProduct
public import SteklovLean.Realization.Analytic.HoleClosedAnnulusPoissonSource

@[expose] public section

/-! Joint Holder fields of all scaled physical polar derivatives on the
closed normalized annulus. The reciprocal-radius weights are constructed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem inverse_closed_radial_lipschitz (x y : HoleClosedRadialInterval) :
    |x.val⁻¹-y.val⁻¹|≤|x.val-y.val| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun x : ℝ => x⁻¹)
    (fun z (hz : z∈Icc (1 : ℝ) 2) => differentiableAt_inv (by linarith [hz.1] : z≠0))
    (fun z (hz : z∈Icc (1 : ℝ) 2) => by
      rw [deriv_inv,Real.norm_eq_abs,abs_neg,abs_inv,abs_pow,abs_of_pos (by linarith [hz.1] : 0<z)]
      exact inv_le_one_of_one_le₀ (by nlinarith [hz.1] : (1 : ℝ)≤z^2))
    (convex_Icc (1 : ℝ) 2) y.property x.property
  simpa only [Real.norm_eq_abs,one_mul] using h

def holeClosedInverseRadiusSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source HoleClosedPolarAnnulus α :=
  boundedLipschitzHolderSource hα1 ⟨fun p => p.1.val⁻¹,by
    exact (continuous_subtype_val.comp continuous_fst).inv₀ (fun p => by
      change p.1.val≠0
      have hp : (1 : ℝ)≤p.1.val := p.1.property.1
      linarith)⟩
    1 1 (fun p => by
      change |p.1.val⁻¹|≤1
      rw [abs_inv,abs_of_pos (by linarith [p.1.property.1] : 0<p.1.val)]
      exact inv_le_one_of_one_le₀ p.1.property.1)
    (by norm_num) (fun p q => (inverse_closed_radial_lipschitz p.1 q.1).trans (by
      change |p.1.val-q.1.val|≤(1 : ℝ)*max |p.1.val-q.1.val| (dist p.2 q.2)
      rw [one_mul]; exact le_max_left _ _))

theorem norm_holeClosedInverseRadiusSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖holeClosedInverseRadiusSource hα1‖≤2 :=
  (norm_boundedLipschitzHolderSource_le hα1 _ 1 1 (by norm_num) _ (by norm_num) _).trans_eq (by norm_num)

def holeClosedPhysicalPoissonCoordinates {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) : Fin 6 → Source HoleClosedPolarAnnulus α :=
  let Q := holeClosedPoissonCoordinateSource hα hα1 f
  let w := holeClosedInverseRadiusSource hα1.le
  ![Q 0,sourceProduct w (Q 1),Q 2,
    sourceProduct (sourceProduct w w) (Q 3-Q 1),sourceProduct w (Q 4),Q 5]

theorem norm_holeClosedPhysicalPoissonCoordinates_le {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 6) :
    ‖holeClosedPhysicalPoissonCoordinates hα hα1 f i‖≤32*poissonC2HolderConstant α*‖f‖ := by
  let Q := holeClosedPoissonCoordinateSource hα hα1 f
  let w := holeClosedInverseRadiusSource hα1.le
  let B := poissonC2HolderConstant α*‖f‖
  have hQ (j : Fin 6) : ‖Q j‖≤B := norm_holeClosedPoissonCoordinateSource_le hα hα1 f j
  have hB : 0≤B := (norm_nonneg (Q 0)).trans (hQ 0)
  have hw : ‖w‖≤2 := norm_holeClosedInverseRadiusSource_le hα1.le
  have hf (j : Fin 6) : ‖sourceProduct w (Q j)‖≤4*B :=
    (norm_sourceProduct_le _ _).trans (by nlinarith [mul_le_mul hw (hQ j) (norm_nonneg _) (by norm_num : (0 : ℝ)≤2)])
  have hww : ‖sourceProduct w w‖≤8 := (norm_sourceProduct_le _ _).trans (by nlinarith [norm_nonneg w])
  have hs : ‖Q 3-Q 1‖≤2*B := (norm_sub_le _ _).trans (by linarith [hQ 3,hQ 1])
  have hsecond : ‖sourceProduct (sourceProduct w w) (Q 3-Q 1)‖≤32*B :=
    (norm_sourceProduct_le _ _).trans (by
      have hm := mul_le_mul hww hs (norm_nonneg _) (by norm_num : (0 : ℝ)≤8)
      nlinarith only [hm])
  suffices hb : ‖holeClosedPhysicalPoissonCoordinates hα hα1 f i‖≤32*B by
    exact hb.trans_eq (by dsimp only [B]; ring)
  fin_cases i
  · exact (hQ 0).trans (by nlinarith)
  · exact (hf 1).trans (by nlinarith)
  · exact (hQ 2).trans (by nlinarith)
  · exact hsecond
  · exact (hf 4).trans (by nlinarith)
  · exact (hQ 5).trans (by nlinarith)

theorem holeClosedPhysicalPoissonCoordinates_values {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α) (i : Fin 6)
    (p : HoleClosedPolarAnnulus) :
    let q := fun j : Fin 6 => values (holeClosedPoissonCoordinateSource hα hα1 f j) p
    values (holeClosedPhysicalPoissonCoordinates hα hα1 f i) p=
      (![q 0,p.1.val⁻¹*q 1,q 2,p.1.val⁻¹*p.1.val⁻¹*(q 3-q 1),p.1.val⁻¹*q 4,q 5] : Fin 6 → ℝ) i := by
  fin_cases i <;> rfl


end Steklov.Realization.Analytic
