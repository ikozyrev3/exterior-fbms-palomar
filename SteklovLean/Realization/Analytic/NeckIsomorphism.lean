module

public import SteklovLean.Realization.Analytic.NeckLength
public import SteklovLean.Realization.Analytic.NeckOperatorRelation

@[expose] public section

/-! **prop:operator, lem:continuity: the spaces of the necks for two forces are isomorphic.** The lengths of the necks depend on the force. Composition with `neckStretch` identifies the spaces of heights
and of data of all necks for two families of lengths; the bounds are absolute. The amplitudes of the forces and the gauges are not changed. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set Filter Interface
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_a54dde9d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Two mutually inverse changes of variable between the necks of half lengths `S₀` and `S`. -/
structure NeckLink (S₀ S : ℝ) (h k : ℝ → ℝ) : Prop where
  forth : ∃ h1 h2, NeckChange S₀ S 512 h h1 h2
  back : ∃ k1 k2, NeckChange S S₀ 512 k k1 k2
  left : ∀ x, k (h x) = x
  right : ∀ x, h (k x) = x

theorem NeckChange.mono {S₀ S B B' : ℝ} {h h1 h2 : ℝ → ℝ} (H : NeckChange S₀ S B h h1 h2) (hB : B ≤ B') : NeckChange S₀ S B' h h1 h2 :=
  ⟨H.mapsTo, H.deriv1, H.deriv2, H.one_le.trans hB, fun x => (H.bound1 x).trans hB, fun x => (H.bound2 x).trans hB, fun x y => (H.lip2 x y).trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _))⟩

/-- **`neckStretch` links the necks of close lengths.** -/
theorem exists_neck_link : ∃ κ : ℝ, 0 < κ ∧ ∀ {S₀ S : ℝ}, 4 ≤ S₀ → 0 < S → |S - S₀| ≤ κ → ∃ k, NeckLink S₀ S (neckStretch S₀ S) k := by
  obtain ⟨κ, hκ, H⟩ := exists_neckStretch_change
  refine ⟨κ, hκ, fun {S₀ S} h0 hS hd => ?_⟩
  obtain ⟨h1, h2, c, low⟩ := H h0 hS hd
  obtain ⟨k, k1, k2, c', l, r, -⟩ := c.exists_inverse low (neckStretch_left (by linarith) S) (neckStretch_right (by linarith) S)
  exact ⟨k, ⟨h1, h2, c.mono (by norm_num)⟩, ⟨k1, k2, c'⟩, l, r⟩

namespace NeckLink
variable {S₀ S : ℝ} {h k : ℝ → ℝ} (H : NeckLink S₀ S h k)
include H

theorem symm : NeckLink S S₀ k h := ⟨H.back, H.forth, H.right, H.left⟩

theorem change : NeckChange S₀ S 512 h H.forth.choose H.forth.choose_spec.choose := H.forth.choose_spec.choose_spec

theorem point_point {Y : Type*} [MetricSpace Y] (p : Icc (-S₀) S₀ × Y) : H.symm.change.point (H.change.point p) = p := Prod.ext (Subtype.ext (H.left _)) rfl

variable {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)

/-- The sources on the full or the half neck. -/
def sourceEquiv {Y : Type*} [MetricSpace Y] : Source (Icc (-S) S × Y) α ≃L[ℝ] Source (Icc (-S₀) S₀ × Y) α :=
  ContinuousLinearEquiv.equivOfInverse (H.change.sourceCLM hα1) (H.symm.change.sourceCLM hα1)
    (fun q => source_ext fun p => congrArg (values q) (H.symm.point_point p)) (fun q => source_ext fun p => congrArg (values q) (H.point_point p))

theorem sourceEquiv_values {Y : Type*} [MetricSpace Y] (q : Source (Icc (-S) S × Y) α) (p : Icc (-S₀) S₀ × Y) : values (H.sourceEquiv hα1 q) p = values q (H.change.point p) := rfl

theorem norm_sourceEquiv_le {Y : Type*} [MetricSpace Y] (q : Source (Icc (-S) S × Y) α) : ‖H.sourceEquiv hα1 q‖ ≤ 512 * ‖q‖ := H.change.norm_sourceCLM_apply_le hα1 q


variable (hS₀ : 0 < S₀) (hS : 0 < S)

theorem jet_jet (U : NeckC2HolderJet hS.le α) : H.symm.change.jetCLM hα1 hS.le hS₀.le (H.change.jetCLM hα1 hS₀.le hS.le U) = U :=
  neckC2HolderJet_ext_value hS _ _ fun p => congrArg (values U.val.1) (H.symm.point_point p)

/-- The `C^{2,α}` jets on the full neck. -/
def jetEquiv : NeckC2HolderJet hS.le α ≃L[ℝ] NeckC2HolderJet hS₀.le α :=
  ContinuousLinearEquiv.equivOfInverse (H.change.jetCLM hα1 hS₀.le hS.le) (H.symm.change.jetCLM hα1 hS.le hS₀.le) (H.jet_jet hα1 hS₀ hS) (H.symm.jet_jet hα1 hS hS₀)

theorem jetEquiv_height (U : NeckC2HolderJet hS.le α) (p : AngularCylinder S₀) : values (H.jetEquiv hα1 hS₀ hS U).val.1 p = values U.val.1 (H.change.point p) := rfl

theorem norm_jet_le (U : NeckC2HolderJet hS.le α) : ‖H.change.jetCLM hα1 hS₀.le hS.le U‖ ≤ 20 * 512 ^ 3 * ‖U‖ :=
  (ContinuousLinearMap.le_opNorm _ U).trans (mul_le_mul_of_nonneg_right (H.change.norm_jetCLM_le hα1 hS₀.le hS.le) (norm_nonneg U))

/-- The change of the length commutes with the reflection of the angle, so it preserves the jets of the half necks. -/
theorem jet_invariant {U : NeckC2HolderJet hS.le α} (hU : U ∈ neckAngularInvariantJetSubmodule hS.le α) : H.change.jetCLM hα1 hS₀.le hS.le U ∈ neckAngularInvariantJetSubmodule hS₀.le α := by
  refine (mem_neckAngularInvariantJetSubmodule_iff hS₀.le α _).mpr (neckC2HolderJet_ext_value hS₀ _ _ fun p => ?_)
  have e := congrArg (fun V : NeckC2HolderJet hS.le α => values V.val.1 (H.change.point p)) ((mem_neckAngularInvariantJetSubmodule_iff hS.le α U).mp hU)
  exact e

def halfJetCLM : neckAngularInvariantJetSubmodule hS.le α →L[ℝ] neckAngularInvariantJetSubmodule hS₀.le α :=
  ((H.change.jetCLM hα1 hS₀.le hS.le).comp (Submodule.subtypeL _)).codRestrict _ fun U => H.jet_invariant hα1 hS₀ hS U.2

/-- The invariant jets, which are the heights of the half necks. -/
def halfJetEquiv : neckAngularInvariantJetSubmodule hS.le α ≃L[ℝ] neckAngularInvariantJetSubmodule hS₀.le α :=
  ContinuousLinearEquiv.equivOfInverse (H.halfJetCLM hα1 hS₀ hS) (H.symm.halfJetCLM hα1 hS hS₀) (fun U => Subtype.ext (H.jet_jet hα1 hS₀ hS U.val)) (fun U => Subtype.ext (H.symm.jet_jet hα1 hS hS₀ U.val))

theorem halfJetEquiv_height (U : neckAngularInvariantJetSubmodule hS.le α) (p : AngularCylinder S₀) : values (H.halfJetEquiv hα1 hS₀ hS U).val.val.1 p = values U.val.val.1 (H.change.point p) := rfl
end NeckLink

theorem norm_pi_map_le {ι : Type*} [Fintype ι] {X Y : ι → Type*} [∀ i, SeminormedAddCommGroup (X i)] [∀ i, SeminormedAddCommGroup (Y i)] {f : ∀ i, X i → Y i} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i x, ‖f i x‖ ≤ M * ‖x‖) (x : ∀ i, X i) : ‖fun i => f i (x i)‖ ≤ M * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (h i _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) hM)

section families
variable {EF EH : Type} [Fintype EF] [Fintype EH] {SF SF' : EF → ℝ} {SH SH' : EH → ℝ} {hf kf : EF → ℝ → ℝ} {hh kh : EH → ℝ → ℝ}
  (LF : ∀ e, NeckLink (SF e) (SF' e) (hf e) (kf e)) (LH : ∀ e, NeckLink (SH e) (SH' e) (hh e) (kh e)) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)

/-- **The data of all necks.** -/
def neckDataEquiv : NeckData SF' SH' α ≃L[ℝ] NeckData SF SH α :=
  (ContinuousLinearEquiv.piCongrRight fun e => (LF e).sourceEquiv hα1).prodCongr ((ContinuousLinearEquiv.refl ℝ _).prodCongr
    ((ContinuousLinearEquiv.piCongrRight fun e => (LH e).sourceEquiv hα1).prodCongr (ContinuousLinearEquiv.refl ℝ _)))

theorem norm_neckDataEquiv_le (x : NeckData SF' SH' α) : ‖neckDataEquiv LF LH hα1 x‖ ≤ 512 * ‖x‖ := by
  have n2 := norm_snd_le x
  have n3 := (norm_snd_le x.2).trans n2
  have one {t : ℝ} (ht : 0 ≤ t) (h : t ≤ ‖x‖) : t ≤ 512 * ‖x‖ := by linarith
  refine max_le ?_ (max_le (one (norm_nonneg _) ((norm_fst_le x.2).trans n2)) (max_le ?_ (one (norm_nonneg _) ((norm_snd_le x.2.2).trans n3))))
  · exact (norm_pi_map_le (by norm_num) (fun e q => (LF e).norm_sourceEquiv_le hα1 q) x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (by norm_num))
  · exact (norm_pi_map_le (by norm_num) (fun e q => (LH e).norm_sourceEquiv_le hα1 q) x.2.2.1).trans (mul_le_mul_of_nonneg_left ((norm_fst_le x.2.2).trans n3) (by norm_num))

theorem norm_neckDataEquiv_symm_le (x : NeckData SF SH α) : ‖(neckDataEquiv LF LH hα1).symm x‖ ≤ 512 * ‖x‖ := norm_neckDataEquiv_le (fun e => (LF e).symm) (fun e => (LH e).symm) hα1 x

variable (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (hF' : ∀ e, neckDNThreshold ≤ SF' e) (hH' : ∀ e, neckDNThreshold ≤ SH' e)

/-- **The heights of all necks, with the amplitudes of the forces.** -/
def neckHeightsEquiv : NeckHeights hF' hH' α ≃L[ℝ] NeckHeights hF hH α :=
  (ContinuousLinearEquiv.piCongrRight fun e => (LF e).jetEquiv hα1 (neckDN_pos (hF e)) (neckDN_pos (hF' e))).prodCongr ((ContinuousLinearEquiv.refl ℝ _).prodCongr
    ((ContinuousLinearEquiv.piCongrRight fun e => (LH e).halfJetEquiv hα1 (neckDN_pos (hH e)) (neckDN_pos (hH' e))).prodCongr (ContinuousLinearEquiv.refl ℝ _)))

theorem norm_neckHeightsEquiv_le (x : NeckHeights hF' hH' α) : ‖neckHeightsEquiv LF LH hα1 hF hH hF' hH' x‖ ≤ 20 * 512 ^ 3 * ‖x‖ := by
  have n2 := norm_snd_le x
  have n3 := (norm_snd_le x.2).trans n2
  have one {t : ℝ} (ht : 0 ≤ t) (h : t ≤ ‖x‖) : t ≤ 20 * 512 ^ 3 * ‖x‖ := by linarith
  refine max_le ?_ (max_le (one (norm_nonneg _) ((norm_fst_le x.2).trans n2)) (max_le ?_ (one (norm_nonneg _) ((norm_snd_le x.2.2).trans n3))))
  · exact (norm_pi_map_le (by norm_num) (fun e q => (LF e).norm_jet_le hα1 (neckDN_pos (hF e)) (neckDN_pos (hF' e)) q) x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (by norm_num))
  · exact (norm_pi_map_le (f := fun e => (LH e).halfJetEquiv hα1 (neckDN_pos (hH e)) (neckDN_pos (hH' e))) (by norm_num) (fun e q => (LH e).norm_jet_le hα1 (neckDN_pos (hH e)) (neckDN_pos (hH' e)) q.val) x.2.2.1).trans
      (mul_le_mul_of_nonneg_left ((norm_fst_le x.2.2).trans n3) (by norm_num))

theorem norm_neckHeightsEquiv_symm_le (x : NeckHeights hF hH α) : ‖(neckHeightsEquiv LF LH hα1 hF hH hF' hH').symm x‖ ≤ 20 * 512 ^ 3 * ‖x‖ :=
  norm_neckHeightsEquiv_le (fun e => (LF e).symm) (fun e => (LH e).symm) hα1 hF' hH' hF hH x
end families


end Steklov.Realization.Analytic.Neck
