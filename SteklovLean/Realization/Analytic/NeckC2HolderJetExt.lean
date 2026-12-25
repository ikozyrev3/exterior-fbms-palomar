module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetDerivatives

@[expose] public section

/-! # Genuine compatible closed neck C²,alpha jets are determined by their values -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_279c2490_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 800000 in
theorem neckC2HolderJet_ext_value {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (U V : NeckC2HolderJet hS.le α)
    (h : ∀ p : AngularCylinder S, values U.val.1 p = values V.val.1 p) : U = V := by
  have h0 : U.val.1 = V.val.1 := source_ext h
  have hR : U.val.2.1 = V.val.2.1 := by
    apply source_ext
    intro p
    rw [← neckC2HolderJet_radial_derivWithin hS U p.1 p.2,
      ← neckC2HolderJet_radial_derivWithin hS V p.1 p.2,h0]
  have hA : U.val.2.2.1 = V.val.2.2.1 := by
    apply source_ext
    intro p
    rcases p with ⟨t,φ⟩
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    have hf := (neckC2HolderJet_angular_hasDerivAt U t θ).deriv
    have hg := (neckC2HolderJet_angular_hasDerivAt V t θ).deriv
    rw [h0] at hf
    exact hf.symm.trans hg
  have hRR : U.val.2.2.2.1 = V.val.2.2.2.1 := by
    apply source_ext
    intro p
    have hu := (neckC2HolderJet_radial_first_hasDerivWithinAt U p.1 p.2).derivWithin
      (uniqueDiffOn_Icc (show -S < S by linarith) p.1.val p.1.property)
    have hv := (neckC2HolderJet_radial_first_hasDerivWithinAt V p.1 p.2).derivWithin
      (uniqueDiffOn_Icc (show -S < S by linarith) p.1.val p.1.property)
    rw [hR] at hu
    exact hu.symm.trans hv
  have hM : U.val.2.2.2.2.1 = V.val.2.2.2.2.1 := by
    apply source_ext
    intro p
    rcases p with ⟨t,φ⟩
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    have hf := (neckC2HolderJet_radial_first_angular_hasDerivAt U t θ).deriv
    have hg := (neckC2HolderJet_radial_first_angular_hasDerivAt V t θ).deriv
    rw [hR] at hf
    exact hf.symm.trans hg
  have hAA : U.val.2.2.2.2.2 = V.val.2.2.2.2.2 := by
    apply source_ext
    intro p
    rcases p with ⟨t,φ⟩
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    have hf := (neckC2HolderJet_angular_first_angular_hasDerivAt U t θ).deriv
    have hg := (neckC2HolderJet_angular_first_angular_hasDerivAt V t θ).deriv
    rw [hA] at hf
    exact hf.symm.trans hg
  apply Subtype.ext
  exact Prod.ext h0 (Prod.ext hR (Prod.ext hA (Prod.ext hRR (Prod.ext hM hAA))))

end Steklov.Realization.Analytic.Neck
