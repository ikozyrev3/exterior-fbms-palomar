module

public import SteklovLean.Realization.Analytic.FilledScheduledInteriorEstimate
public import SteklovLean.Realization.Analytic.Holder.GeometricSchauderIteration
public import SteklovLean.Realization.Analytic.Holder.SchauderGeometricCost

@[expose] public section

/-! Radially local interior Schauder estimate without a boundary hypothesis after genuine absorption of
the outer-cutoff remainder. Angular localization remains separate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledInterior_radially_local_schauder_norm_bound {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    ∃ C : ℝ, 0<C ∧ ∀ {a s A : ℝ} (hsheet : a+2≤s)
      (U : FilledC2HolderJet a α),
      0≤A →
      (∀ p : FilledCylinder a, p.1.val∈Icc (s-2) (s+3) → |values (U.val 0) p|≤A) →
      ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le 0) U‖≤
        C*(‖filledInteriorLocalSource s hα1.le (filledJetJacobiSource hα1.le U)‖+A) := by
  obtain ⟨D,hD,hbound⟩ := filledScheduled_interior_estimate hα hα1
  let B : ℝ := filledIntervalCutoffProfileBound
  have hB : 0<B := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) filledIntervalCutoffProfileBound_one_le
  let T : ℝ := 98304*D*B
  have hT : 0<T := by dsimp [T]; positivity
  obtain ⟨b,σ,q,hb,hb1,hs,hs1,hq,hsmall,hinitial,hqH,hq8⟩ :=
    exists_schauder_iteration_scales (sub_pos.mpr hα1) hT
  let H : ℝ := 8/b^2
  let L : ℝ := 2048*B+2+122880*B/σ^2
  have hH : 0≤H := by dsimp [H]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hden : 0<1-q*H := by change 0<1-q*(8/b^2); linarith
  let C : ℝ := D*L/(1-q*H)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a s A hsheet U hA hv
  let P : ℝ := ‖filledInteriorLocalSource s hα1.le (filledJetJacobiSource hα1.le U)‖
  let data : ℝ := P+A
  have hP : 0≤P := norm_nonneg _
  have hdata : 0≤data := add_nonneg hP hA
  let F : ℕ→ℝ := fun n => ‖filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le n) U‖
  have hstep (n : ℕ) : F n≤q*F (n+1)+(D*L*data)*H^n := by
    let ρ : ℝ := σ*b^n
    have hρ : 0<ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ≤1 := by
      have hp : b^n≤1 := pow_le_one₀ hb.le (le_trans hb1 (by norm_num))
      exact (mul_le_mul_of_nonneg_left hp hs.le).trans (by simpa only [mul_one] using hs1)
    have he := hbound hsheet hρ hρ1 U hA hv n
    have hr := schauder_geometric_remainder_coefficient hT.le hb.le hs.le hsmall hinitial n
    have hr' : 98304*D*B*(8 : ℝ)^n*ρ^(1-(α : ℝ))≤q := hr
    have hm := mul_le_mul_of_nonneg_right hr' (norm_nonneg
      (filledC2JetProduct (filledInteriorScheduledCutoff a s hα1.le (n+1)) U))
    have hf := schauder_geometric_forcing_bound hD.le hB.le (show 0≤P from norm_nonneg _)
      hA (by norm_num : (0 : ℝ)≤0) hs hb (le_trans hb1 (by norm_num)) n
    have hf' : D*((2048*B*(8 : ℝ)^n)*P+(1+122880*B*(8 : ℝ)^n/ρ^2)*A)≤
        (D*L*data)*H^n := by simpa only [add_zero] using hf
    exact he.trans (add_le_add hm hf')
  have hgrowth (n : ℕ) : F n≤(8192*B*‖U‖)*(8 : ℝ)^n :=
    norm_filledInteriorScheduledProduct_le a s hα1.le U n
  have hiter := geometric_schauder_iteration hq.le hH (by norm_num : (0 : ℝ)≤8)
    (show 0≤D*L*data by positivity) hqH hq8 F hstep hgrowth
  change F 0≤C*data
  calc
    F 0≤(D*L*data)/(1-q*H) := hiter
    _ = (D*L/(1-q*H))*data := by ring
    _ = C*data := rfl


theorem filledInterior_radially_local_chart_schauder_bound {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    ∃ C : ℝ, 0<C ∧ ∀ {a A : ℝ} (t : Ici a) (ht : a+2≤t.val)
      (U : FilledC2HolderJet a α), 0≤A →
      (∀ p : FilledCylinder a, p.1.val∈Icc (t.val-2) (t.val+3) → |values (U.val 0) p|≤A) → ∀ θ : ℝ,
      filledUnitC2Size U t θ≤
        C*(‖filledInteriorLocalSource t.val hα1.le (filledJetJacobiSource hα1.le U)‖+A) := by
  obtain ⟨D,hD,hbound⟩ := filledInterior_radially_local_schauder_norm_bound hα hα1
  refine ⟨18*D,by positivity,?_⟩
  intro a A t ht U hA hv θ
  have hn := hbound ht U hA hv
  have hunit := filledBoundaryCutoff_retains_unit t.val 0
  have he := filledIntervalCutoff_product_unit_size_eq hα1.le
    ((by norm_num : (0 : ℝ)≤1).trans (filledBoundaryCutoffInverseWidth_one_le 0))
    (filledBoundaryCutoff_ordered t.val 0) U t hunit.1 hunit.2 θ
  have hsize : filledUnitC2Size U t θ≤
      18*‖filledC2JetProduct (filledInteriorScheduledCutoff a t.val hα1.le 0) U‖ := by
    rw [← he]
    exact filledUnitC2Size_le _ _ _
  exact hsize.trans ((mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ)≤18)).trans_eq (by ring))

end Steklov.Realization.Analytic
