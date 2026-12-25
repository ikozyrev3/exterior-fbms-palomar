module

public import SteklovLean.Realization.Analytic.DyadicRadialCover
public import SteklovLean.Realization.Analytic.HoleResidualFiniteAnnularMass

@[expose] public section

/-! The actual physical band mass is O(R(1+|log R|)), using an explicit
finite family of admissible annuli, not a supplied cover premise. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_207c8924_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeResidual_logarithmic_band_mass_le {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR : 0<R) (hR1 : R≤1) {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) (q : Source ℂ α)
    (hq : ∀ s : Icc R 1, ∀ x : {z : ℂ //
        z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
        s.val≤‖z‖ ∧ ‖z‖≤2*s.val}, values q x.val=
      values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
        (holeAnnularEndInclusion _ (hR.trans_le s.property.1) x)) :
    (∫ z in {z : ℂ | z∈filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0) ∧
      R≤‖z‖ ∧ ‖z‖≤2}, |values q z| ∂volume)≤
      (2+|Real.log R|/Real.log 2)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*‖f‖) := by
  classical
  obtain ⟨n,hn,s,hcover⟩ := exists_logarithmic_admissible_radial_cover hR hR1
  let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
  have he : {z : ℂ | z∈S ∧ R≤‖z‖ ∧ ‖z‖≤2}=
      ⋃ i∈(Finset.univ : Finset (Option (Fin (n+1)))), {z : ℂ | z∈S ∧ (s i).val≤‖z‖ ∧ ‖z‖≤2*(s i).val} := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi0,hi1⟩ := hcover ‖z‖ hz.2.1 hz.2.2
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_univ i,hz.1,hi0,hi1⟩⟩
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨i,hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨_,hz⟩
      exact ⟨hz.1,(s i).property.1.trans hz.2.1,by nlinarith [hz.2.2,(s i).property.2]⟩
  rw [he]
  have hb := holeResidual_finite_annular_mass_le hd0 hd t θ0 hR hα hα1 f hf q hq Finset.univ s
  have hc : ((Finset.univ : Finset (Option (Fin (n+1)))).card : ℝ)≤2+|Real.log R|/Real.log 2 := by
    simp only [Finset.card_univ,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)))

end Steklov.Realization.Analytic
