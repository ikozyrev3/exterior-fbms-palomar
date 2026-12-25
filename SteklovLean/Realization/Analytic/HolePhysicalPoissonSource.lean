module

public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback
public import SteklovLean.Realization.Analytic.HolePolarChord

@[expose] public section

/-! Actual Euclidean annulus image and scale-uniform physical Hölder bound. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_7dc4b49f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holePolarMap (s : ℝ) : C(HoleDyadicCylinder,ℂ) :=
  ⟨fun p => holePolarPoint s p.1.val p.2, by
    have hc : Continuous (fun p : HoleDyadicCylinder => s*p.1.val*circleCosine (2*Real.pi) 1 p.2) := (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_circleCosine (2*Real.pi) 1).comp continuous_snd)
    have hi : Continuous (fun p : HoleDyadicCylinder => s*p.1.val*circleSine (2*Real.pi) 1 p.2) := (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_circleSine (2*Real.pi) 1).comp continuous_snd)
    have h : Continuous (fun p : HoleDyadicCylinder =>
      ((s*p.1.val*circleCosine (2*Real.pi) 1 p.2 : ℝ) : ℂ)+
      ((s*p.1.val*circleSine (2*Real.pi) 1 p.2 : ℝ) : ℂ)*Complex.I) :=
      (Complex.continuous_ofReal.comp hc).add
      ((Complex.continuous_ofReal.comp hi).mul continuous_const)
    convert h using 1
    ext p
    apply Complex.ext <;> simp [holePolarPoint]⟩

theorem holePolarMap_antilipschitz {s : ℝ} (hs : 0<s) :
    AntilipschitzWith ⟨Real.pi/s,by positivity⟩ (holePolarMap s) := by
  apply AntilipschitzWith.of_le_mul_dist
  exact holePolarPoint_dyadic_inverse hs

abbrev HolePhysicalAnnulus (s : ℝ) := range (holePolarMap s)

def holePhysicalAnnulusHomeomorph {s : ℝ} (hs : 0<s) :
    HoleDyadicCylinder ≃ₜ HolePhysicalAnnulus s :=
  ((holePolarMap_antilipschitz hs).isEmbedding (holePolarMap s).continuous).toHomeomorph

theorem holePhysicalAnnulusHomeomorph_symm_lipschitz {s : ℝ} (hs : 0<s) :
    LipschitzWith ⟨Real.pi/s,by positivity⟩ (holePhysicalAnnulusHomeomorph hs).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  let e := holePhysicalAnnulusHomeomorph hs
  have hp : holePolarMap s (e.symm p)=p.val := congrArg Subtype.val (e.apply_symm_apply p)
  have hq : holePolarMap s (e.symm q)=q.val := congrArg Subtype.val (e.apply_symm_apply q)
  have h := (holePolarMap_antilipschitz hs).le_mul_dist (e.symm p) (e.symm q)
  rw [hp,hq] at h
  exact h

def holePhysicalSource {s : ℝ} (hs : 0<s) {α : ℝ≥0} (q : Source HoleDyadicCylinder α) :
    Source (HolePhysicalAnnulus s) α :=
  lipschitzSourcePullback ⟨(holePhysicalAnnulusHomeomorph hs).symm,(holePhysicalAnnulusHomeomorph hs).symm.continuous⟩
    (holePhysicalAnnulusHomeomorph_symm_lipschitz hs) q

theorem holePhysicalSource_values {s : ℝ} (hs : 0<s) {α : ℝ≥0}
    (q : Source HoleDyadicCylinder α) (p : HoleDyadicCylinder) :
    values (holePhysicalSource hs q) (holePhysicalAnnulusHomeomorph hs p)=values q p := by
  change values q ((holePhysicalAnnulusHomeomorph hs).symm (holePhysicalAnnulusHomeomorph hs p))=_
  rw [Homeomorph.symm_apply_apply]

theorem holePhysicalSource_scaled_norm_le {s : ℝ} (hs : 0<s) {α : ℝ≥0}
    (q : Source HoleDyadicCylinder α) :
    sourceScaledHolderNorm s (holePhysicalSource hs q)≤(1+Real.pi^(α : ℝ))*‖q‖ := by
  have h := lipschitzSourcePullback_scaled_norm_le
    ⟨(holePhysicalAnnulusHomeomorph hs).symm,(holePhysicalAnnulusHomeomorph hs).symm.continuous⟩
    (holePhysicalAnnulusHomeomorph_symm_lipschitz hs) q hs.le
    (show s*(Real.pi/s)≤Real.pi by field_simp; exact le_rfl)
  apply h.trans
  rw [sourceScaledHolderNorm_eq]
  have hv : ‖values q‖≤‖q‖ := norm_fst_le q.val
  have hh : ‖quotient q‖≤‖q‖ := norm_snd_le q.val
  have hm := mul_le_mul_of_nonneg_left hh (show 0≤Real.pi^(α : ℝ) by positivity)
  nlinarith only [hv,hm]


end Steklov.Realization.Analytic
