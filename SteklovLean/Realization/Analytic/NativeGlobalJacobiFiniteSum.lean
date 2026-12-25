module

public import SteklovLean.Realization.Analytic.CoordinateJacobiLocal
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobiFormula

@[expose] public section

/-! Finite-sum linearity of the genuine native global conjugated operator,
with local C2 regularity rather than unproved derivative interchange. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Filter

theorem filledDoublingNativeGlobalConjugatedJacobi_add {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) {u v : (ℝ×ℝ)→ℝ} (p : ℝ×ℝ)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun q ↦ u q+v q) p=
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p+
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd v p := by
  have hsum := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p (hu.add hv)
  have hU := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hu
  have hV := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hv
  have hur : ContDiffAt ℝ 2 (fun x ↦ u (x,p.2)) p.1 := hu.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hvr : ContDiffAt ℝ 2 (fun x ↦ v (x,p.2)) p.1 := hv.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hua : ContDiffAt ℝ 2 (fun x ↦ u (p.1,x)) p.2 := hu.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hva : ContDiffAt ℝ 2 (fun x ↦ v (p.1,x)) p.2 := hv.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  rw [second_deriv_add_of_contDiffAt hur hvr,second_deriv_add_of_contDiffAt hua hva,
    deriv_fun_add (hur.differentiableAt (by norm_num)) (hvr.differentiableAt (by norm_num))] at hsum
  have h := (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd p.1)).ne'
  apply mul_left_cancel₀ h
  linear_combination hsum-hU-hV

theorem filledDoublingNativeGlobalConjugatedJacobi_zero {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (p : ℝ×ℝ) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun _ ↦ 0) p=0 := by
  have h := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd (u := fun _ : ℝ×ℝ ↦ (0:ℝ)) p contDiffAt_const
  simp only [deriv_const,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd p.1)).ne'

theorem filledDoublingNativeGlobalConjugatedJacobi_finset_sum {ι : Type*} {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (s : Finset ι) (u : ι→(ℝ×ℝ)→ℝ) (p : ℝ×ℝ)
    (hu : ∀ i∈s, ContDiffAt ℝ 2 (u i) p) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (fun q ↦ ∑ i∈s,u i q) p=
      ∑ i∈s,filledDoublingNativeGlobalConjugatedJacobi hd0 hd (u i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using filledDoublingNativeGlobalConjugatedJacobi_zero hd0 hd p
  | @insert i s hi ih =>
    have hreg : ContDiffAt ℝ 2 (fun q ↦ ∑ j∈s,u j q) p :=
      ContDiffAt.sum (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [filledDoublingNativeGlobalConjugatedJacobi_add hd0 hd p (hu i (Finset.mem_insert_self _ _)) hreg,
      ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))]

theorem filledDoublingNativeGlobalConjugatedJacobi_congr_nhds {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) {u v : (ℝ×ℝ)→ℝ} (p : ℝ×ℝ)
    (he : u =ᶠ[nhds p] v) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p=
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd v p := by
  have hU := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hu
  have hV := filledDoublingNativeGlobalConjugatedJacobi_formula hd0 hd p hv
  have hr := he.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto p.1)
  have ha := he.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto p.2)
  simp only [Function.comp_def,id_eq] at hr ha
  rw [hr.deriv.deriv_eq,ha.deriv.deriv_eq,hr.deriv_eq,he.eq_of_nhds] at hU
  exact mul_left_cancel₀ (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd p.1)).ne' (hU.trans hV.symm)

end Steklov.Realization.Analytic
