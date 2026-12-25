module

public import SteklovLean.Realization.Analytic.FilledCylinderEndC2Jet
public import SteklovLean.Realization.Analytic.FilledCylinderInteriorKernel

@[expose] public section

/-! Exact article-weighted Robin uniqueness. The actual unweighted jet
is constructed; the Fourier kernel result supplies uniqueness. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledWeightedEndValue {a : ℝ} {α : ℝ≥0} (δ C : ℝ)
    (U : FilledC2HolderJet a α) (p : FilledCylinder a) : ℝ :=
  C+Real.exp (-δ*p.1.val)*values (U.val 0) p

def filledWeightedEndJacobi {a : ℝ} {α : ℝ≥0} (δ C : ℝ)
    (U : FilledC2HolderJet a α) (p : FilledCylinder a) : ℝ :=
  Real.exp (-δ*p.1.val)*(values (U.val 3) p-2*δ*values (U.val 1) p+
    δ^2*values (U.val 0) p+values (U.val 5) p)+
    2*neckPotential p.1.val*filledWeightedEndValue δ C U p

def filledWeightedEndRobin {a : ℝ} {α : ℝ≥0} (c δ C : ℝ)
    (U : FilledC2HolderJet a α) (θ : AddCircle (2*Real.pi)) : ℝ :=
  Real.exp (-δ*a)*(values (U.val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
    (δ+c)*values (U.val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ))-c*C

section
variable {a δ : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)

theorem filledCylinderEndC2Jet_jacobi (C : ℝ) (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 3) p+
      values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 5) p+
      2*neckPotential p.1.val*values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 0) p=
      filledWeightedEndJacobi δ C U p := by
  rw [filledCylinderEndC2Jet_radial_second,filledCylinderEndC2Jet_angular_second,filledCylinderEndC2Jet_value]
  unfold filledWeightedEndJacobi filledWeightedEndValue
  ring

theorem filledCylinderEndC2Jet_robin (c C : ℝ) (U : FilledC2HolderJet a α) (θ : AddCircle (2*Real.pi)) :
    values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 1) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)-
      c*values ((filledCylinderEndC2Jet hα1 ha hδ hδ1 C U).val 0) ((⟨a,(show a≤a from le_rfl)⟩ : Ici a),θ)=
      filledWeightedEndRobin c δ C U θ := by
  rw [filledCylinderEndC2Jet_radial,filledCylinderEndC2Jet_value]
  unfold filledWeightedEndRobin
  ring

include hα1 ha hδ hδ1 in
theorem filledWeightedEnd_robin_values_eq {c d C D : ℝ}
    (U V : FilledC2HolderJet a α) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val → filledWeightedEndJacobi δ C U p=filledWeightedEndJacobi δ D V p)
    (hrobin : ∀ θ, filledWeightedEndRobin c δ C U θ=filledWeightedEndRobin c δ D V θ) :
    ∀ p : FilledCylinder a, filledWeightedEndValue δ C U p=filledWeightedEndValue δ D V p := by
  have h := filledC2HolderJet_interior_robin_values_eq
    (filledCylinderEndC2Jet hα1 ha hδ hδ1 C U) (filledCylinderEndC2Jet hα1 ha hδ hδ1 D V)
    hc hd hd0 hw hcritical
    (by intro p ht; simpa only [filledCylinderEndC2Jet_jacobi] using heq p ht)
    (by intro θ; simpa only [filledCylinderEndC2Jet_robin] using hrobin θ)
  exact h
end

theorem filledWeightedEndValue_tendsto {a δ : ℝ} {α : ℝ≥0} (hδ : 0<δ)
    (C : ℝ) (U : FilledC2HolderJet a α) (θ : ℝ → AddCircle (2*Real.pi)) :
    Filter.Tendsto (fun t => filledWeightedEndValue δ C U (halfLineRetraction a t,θ t))
      Filter.atTop (nhds C) := by
  have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-δ*t)) Filter.atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hδ)
    simpa only [Function.comp_def,id_eq,neg_mul] using! h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (g := fun t => ‖U.val 0‖*Real.exp (-δ*t))
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [Filter.eventually_ge_atTop a] with t ht
    change ‖C+Real.exp (-δ*(halfLineRetraction a t).val)*values (U.val 0) _-C‖≤_
    rw [add_sub_cancel_left,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),halfLineRetraction_eq ht]
    exact (mul_le_mul_of_nonneg_left (abs_values_le_norm (U.val 0) _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  · simpa only [mul_zero] using hexp.const_mul ‖U.val 0‖

theorem filledWeightedEnd_representation_unique {a δ C D : ℝ} {α : ℝ≥0}
    (hδ : 0<δ) (U V : FilledC2HolderJet a α)
    (heq : ∀ p : FilledCylinder a, filledWeightedEndValue δ C U p=filledWeightedEndValue δ D V p) :
    C=D ∧ ∀ p, values (U.val 0) p=values (V.val 0) p := by
  have htC := filledWeightedEndValue_tendsto hδ C U (fun _ => 0)
  have htD := filledWeightedEndValue_tendsto hδ D V (fun _ => 0)
  have hfun : (fun t => filledWeightedEndValue δ C U (halfLineRetraction a t,0))=
      (fun t => filledWeightedEndValue δ D V (halfLineRetraction a t,0)) := funext (fun t => heq _)
  rw [hfun] at htC
  have hCD : C=D := tendsto_nhds_unique htC htD
  refine ⟨hCD,?_⟩
  intro p
  have h := heq p
  unfold filledWeightedEndValue at h
  rw [hCD] at h
  exact mul_left_cancel₀ (Real.exp_ne_zero _) (add_left_cancel h)

theorem filledWeightedEnd_robin_representation_unique {a c d δ C D : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (ha : 0≤a) (hδ : 0<δ) (hδ1 : δ≤1)
    (U V : FilledC2HolderJet a α) (hc : 1/2≤c) (hd : d≤1/2) (hd0 : d≠0)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (heq : ∀ p : FilledCylinder a, a<p.1.val → filledWeightedEndJacobi δ C U p=filledWeightedEndJacobi δ D V p)
    (hrobin : ∀ θ, filledWeightedEndRobin c δ C U θ=filledWeightedEndRobin c δ D V θ) :
    C=D ∧ ∀ p, values (U.val 0) p=values (V.val 0) p := by
  apply filledWeightedEnd_representation_unique hδ U V
  exact filledWeightedEnd_robin_values_eq hα1 ha hδ.le hδ1 U V hc hd hd0 hw hcritical heq hrobin
end Steklov.Realization.Analytic
