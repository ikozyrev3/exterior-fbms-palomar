module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.NeckC2HolderJetExt
public import SteklovLean.Realization.Analytic.NeckCompatibleMomentEquation
public import SteklovLean.Realization.Analytic.NeckZeroGaugeProfiles

@[expose] public section

/-! Genuine bounded compatible homogeneous correction for arbitrary zero-mode waist data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_aad4821f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def zeroGaugeCylinderProfile (S a b : ℝ) (j : Fin 3) : C(AngularCylinder S,ℝ) :=
  ⟨fun p => zeroGaugeProfile a b j p.1.val,
    (zeroGaugeProfile a b j).continuous.comp (continuous_subtype_val.comp continuous_fst)⟩

theorem zeroGaugeCylinderProfile_bound {S : ℝ} (hS : 0 ≤ S) (a b : ℝ) (j : Fin 3)
    (p : AngularCylinder S) : |zeroGaugeCylinderProfile S a b j p| ≤ 8 * (1+S) * (|a|+|b|) := by
  have h := zeroGaugeProfile_pair_bound hS a b j p.1
  change |zeroGaugeProfile a b j p.1.val| ≤ _
  linarith [abs_nonneg (zeroGaugeNext a b j p.1.val)]

theorem zeroGaugeCylinderProfile_lipschitz {S : ℝ} (hS : 0 ≤ S) (a b : ℝ) (j : Fin 3)
    (p q : AngularCylinder S) :
    |zeroGaugeCylinderProfile S a b j p - zeroGaugeCylinderProfile S a b j q| ≤
      (8 * (1+S) * (|a|+|b|)) * dist p q := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x ∈ Icc (-S) S) => (hasDerivAt_zeroGaugeProfile a b j x).differentiableAt)
    (fun x hx => (show ‖deriv (zeroGaugeProfile a b j) x‖ ≤ 8 * (1+S) * (|a|+|b|) from by
      rw [Real.norm_eq_abs,(hasDerivAt_zeroGaugeProfile a b j x).deriv]
      have hb := zeroGaugeProfile_pair_bound hS a b j ⟨x,hx⟩
      linarith [abs_nonneg (zeroGaugeProfile a b j x)]))
    (convex_Icc (-S) S) q.1.property p.1.property
  have hd : |p.1.val-q.1.val| ≤ dist p q := le_max_left _ _
  change |zeroGaugeProfile a b j p.1.val-zeroGaugeProfile a b j q.1.val| ≤ _
  exact (show |_ - _| ≤ (8 * (1+S) * (|a|+|b|)) * |p.1.val-q.1.val| by
    simpa only [Real.norm_eq_abs] using h).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))

def zeroGaugeCoordinateSource {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (a b : ℝ) (j : Fin 3) : Source (AngularCylinder S) α :=
  frequencyHolderSource hα1 (zeroGaugeCylinderProfile S a b j)
    (8 * (1+S) * (|a|+|b|)) 1 (by positivity) (by norm_num)
    (zeroGaugeCylinderProfile_bound hS a b j)
    (by simpa only [mul_one] using! zeroGaugeCylinderProfile_lipschitz hS a b j)

theorem norm_zeroGaugeCoordinateSource_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (j : Fin 3) :
    ‖zeroGaugeCoordinateSource hS hα1 a b j‖ ≤ 16 * (1+S) * (|a|+|b|) := by
  exact (norm_frequencyHolderSource_le hα1 _ _ _ _ (by norm_num) _ _).trans_eq
    (by rw [Real.one_rpow,mul_one]; ring)

def zeroGaugeAmbient {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (a b : ℝ) : NeckC2HolderAmbient S α :=
  (zeroGaugeCoordinateSource hS hα1 a b 0,(zeroGaugeCoordinateSource hS hα1 a b 1,
    (0,(zeroGaugeCoordinateSource hS hα1 a b 2,(0,0)))))

theorem zeroGaugeAmbient_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (a b : ℝ) : zeroGaugeAmbient hS hα1 a b ∈ neckC2JetSubmodule hS α := by
  apply (mem_neckC2JetSubmodule_iff _ _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply neckRadialCompatible_of_global
    intro θ
    exact ⟨zeroGaugeProfile a b 0,zeroGaugeProfile a b 1,(by intro x; rfl),
      (by intro x; rfl),hasDerivAt_zeroGaugeValue a b⟩
  · apply neckRadialCompatible_of_global
    intro θ
    exact ⟨zeroGaugeProfile a b 1,zeroGaugeProfile a b 2,(by intro x; rfl),
      (by intro x; rfl),hasDerivAt_zeroGaugeFirst a b⟩
  · exact (neckRadialCompatibleSubmodule hS α).zero_mem
  · apply neckAngularCompatible_of_hasDerivAt
    intro t θ
    exact hasDerivAt_const θ (zeroGaugeValue a b t.val)
  · apply neckAngularCompatible_of_hasDerivAt
    intro t θ
    exact hasDerivAt_const θ (zeroGaugeFirst a b t.val)
  · exact (neckAngularCompatibleSubmodule S α).zero_mem

def zeroGaugeCompatibleJet {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (a b : ℝ) : NeckC2HolderJet hS α := ⟨zeroGaugeAmbient hS hα1 a b,zeroGaugeAmbient_mem hS hα1 a b⟩

@[simp] theorem zeroGaugeCompatibleJet_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) (p : AngularCylinder S) :
    values (zeroGaugeCompatibleJet hS hα1 a b).val.1 p = zeroGaugeValue a b p.1.val := rfl

theorem norm_zeroGaugeCompatibleJet_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (a b : ℝ) :
    ‖zeroGaugeCompatibleJet hS hα1 a b‖ ≤ 16 * (1+S) * (|a|+|b|) := by
  have h := norm_zeroGaugeCoordinateSource_le hS hα1 a b
  change max _ (max _ (max ‖(0 : Source (AngularCylinder S) α)‖
    (max _ (max ‖(0 : Source (AngularCylinder S) α)‖ ‖(0 : Source (AngularCylinder S) α)‖)))) ≤ _
  simp only [norm_zero]
  exact max_le (h 0) (max_le (h 1) (max_le (by positivity) (max_le (h 2) (max_le (by positivity) (by positivity)))))

def zeroGaugeCompatibleLinear {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    (ℝ × ℝ) →ₗ[ℝ] NeckC2HolderJet hS.le α where
  toFun g := zeroGaugeCompatibleJet hS.le hα1 g.1 g.2
  map_add' g k := by
    apply neckC2HolderJet_ext_value hS
    intro p
    change zeroGaugeValue (g.1+k.1) (g.2+k.2) p.1.val = zeroGaugeValue g.1 g.2 p.1.val + zeroGaugeValue k.1 k.2 p.1.val
    unfold zeroGaugeValue
    ring
  map_smul' c g := by
    apply neckC2HolderJet_ext_value hS
    intro p
    change zeroGaugeValue (c*g.1) (c*g.2) p.1.val = c * zeroGaugeValue g.1 g.2 p.1.val
    unfold zeroGaugeValue
    ring

theorem norm_zeroGaugeCompatibleLinear_apply_le {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (g : ℝ × ℝ) :
    ‖zeroGaugeCompatibleLinear hS hα1 g‖ ≤ 32 * (1+S) * ‖g‖ := by
  apply (norm_zeroGaugeCompatibleJet_le hS.le hα1 g.1 g.2).trans
  have h0 : |g.1| ≤ ‖g‖ := norm_fst_le g
  have h1 : |g.2| ≤ ‖g‖ := norm_snd_le g
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h0 h1) (show 0 ≤ 16 * (1+S) by positivity)]

def zeroGaugeCompatibleCLM {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    (ℝ × ℝ) →L[ℝ] NeckC2HolderJet hS.le α :=
  (zeroGaugeCompatibleLinear hS hα1).mkContinuous (32 * (1+S))
    (norm_zeroGaugeCompatibleLinear_apply_le hS hα1)

theorem zeroGaugeCompatibleCLM_coordinate_equation {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (g : ℝ × ℝ) (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (zeroGaugeCompatibleCLM hS hα1 g) t θ = 0 := by
  change zeroGaugeSecond g.1 g.2 t.val + 0 + (2 * neckPotential t.val) * zeroGaugeValue g.1 g.2 t.val = 0
  unfold zeroGaugeSecond
  ring

theorem zeroGaugeCompatibleCLM_waist {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (g : ℝ × ℝ) (θ : AddCircle (2 * Real.pi)) :
    values (zeroGaugeCompatibleCLM hS hα1 g).val.1 (⟨0,by linarith,hS.le⟩,θ) = g.1 ∧
    values (zeroGaugeCompatibleCLM hS hα1 g).val.2.1 (⟨0,by linarith,hS.le⟩,θ) = g.2 :=
  ⟨zeroGaugeValue_waist g.1 g.2,zeroGaugeFirst_waist g.1 g.2⟩

end Steklov.Realization.Analytic.Neck
