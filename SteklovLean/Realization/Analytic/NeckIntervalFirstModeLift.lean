module

public import SteklovLean.Realization.Analytic.Holder.ProductWeight
public import SteklovLean.Realization.Analytic.NeckC2HolderJetExt
public import SteklovLean.Realization.Analytic.NeckRadialJetLift

@[expose] public section

/-! First angular harmonic lifting of arbitrary genuine interval jets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_4108bf94_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def intervalFirstModeSource {S : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) (q : Source (Icc (-S) S) α) : Source (AngularCylinder S) α :=
  productWeightSource (realAngularMode (2 * Real.pi) sine 1) (continuous_realAngularMode sine 1)
    2 (by norm_num) (abs_realAngularMode_le_one sine 1)
    (by simpa only [Nat.cast_one,Real.one_rpow,mul_one] using realAngularMode_nat_holder sine 1 α hα1) q

@[simp] theorem intervalFirstModeSource_values {S : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) (q : Source (Icc (-S) S) α) (p : AngularCylinder S) :
    values (intervalFirstModeSource hα1 sine q) p = values q p.1 * realAngularMode (2 * Real.pi) sine 1 p.2 := rfl

theorem norm_intervalFirstModeSource_le {S : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) (q : Source (Icc (-S) S) α) :
    ‖intervalFirstModeSource hα1 sine q‖ ≤ 3 * ‖q‖ :=
  by simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using!
    norm_productWeightSource_le _ _ 2 (by norm_num) _ _ q

theorem intervalFirstModeSource_radial_compatible {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (sine : Bool) (c : ℝ) (u v : Source (Icc (-S) S) α)
    (h : ∀ x y : Icc (-S) S, values u y - values u x =
      intervalIntegralCLM (show -S ≤ S by linarith) x.val y.val (values v)) :
    (c • intervalFirstModeSource hα1 sine u,c • intervalFirstModeSource hα1 sine v) ∈
      neckRadialCompatibleSubmodule hS α := by
  apply (mem_neckRadialCompatibleSubmodule_iff hS _).mpr
  intro θ x y
  have he : neckSourceHeightSliceCLM S α θ (c • intervalFirstModeSource hα1 sine v) =
      (c * realAngularMode (2 * Real.pi) sine 1 θ) • values v := by
    ext t
    change c * (values v t * realAngularMode (2 * Real.pi) sine 1 θ) =
      (c * realAngularMode (2 * Real.pi) sine 1 θ) * values v t
    ring
  rw [he,map_smul]
  change c * (values u y * _) - c * (values u x * _) = (c * _) * _
  rw [← h x y]
  ring

def intervalFirstModeAmbient {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α) (sine : Bool) :
    NeckC2HolderAmbient S α :=
  (intervalFirstModeSource hα1 sine (intervalJetLowerSource hα1 f false),
  (intervalFirstModeSource hα1 sine (intervalJetLowerSource hα1 f true),
  (correctionAngularSign sine • intervalFirstModeSource hα1 (!sine) (intervalJetLowerSource hα1 f false),
  (intervalFirstModeSource hα1 sine f.val.2.2,
  (correctionAngularSign sine • intervalFirstModeSource hα1 (!sine) (intervalJetLowerSource hα1 f true),
  (-1 : ℝ) • intervalFirstModeSource hα1 sine (intervalJetLowerSource hα1 f false))))))

theorem intervalFirstModeAmbient_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α) (sine : Bool) :
    intervalFirstModeAmbient hS hα1 f sine ∈ neckC2JetSubmodule hS α := by
  have h0 (x y : Icc (-S) S) :
      values (intervalJetLowerSource hα1 f false) y - values (intervalJetLowerSource hα1 f false) x =
      intervalIntegralCLM (show -S ≤ S by linarith) x.val y.val (values (intervalJetLowerSource hα1 f true)) := by
    have he : values (intervalJetLowerSource hα1 f true) = f.val.2.1 := by ext t; rfl
    change f.val.1 y - f.val.1 x = _
    rw [he]
    exact (f.property x y).1
  have h1 (x y : Icc (-S) S) :
      values (intervalJetLowerSource hα1 f true) y - values (intervalJetLowerSource hα1 f true) x =
      intervalIntegralCLM (show -S ≤ S by linarith) x.val y.val (values f.val.2.2) := (f.property x y).2
  apply (mem_neckC2JetSubmodule_iff _ _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [one_smul,intervalFirstModeAmbient] using! intervalFirstModeSource_radial_compatible hS hα1 sine 1 _ _ h0
  · simpa only [one_smul,intervalFirstModeAmbient] using! intervalFirstModeSource_radial_compatible hS hα1 sine 1 _ _ h1
  · exact intervalFirstModeSource_radial_compatible hS hα1 (!sine) _ _ _ h0
  · apply neckAngularCompatible_of_hasDerivAt
    intro t θ
    change HasDerivAt (fun x : ℝ => f.val.1 t * realAngularMode (2 * Real.pi) sine 1 (x : AddCircle (2 * Real.pi)))
      (correctionAngularSign sine * (f.val.1 t * realAngularMode (2 * Real.pi) (!sine) 1 (θ : AddCircle (2 * Real.pi)))) θ
    have h := (hasDerivAt_realAngularMode sine 1 θ).const_mul (f.val.1 t)
    norm_num only [Nat.cast_one] at h
    convert! h using 1
    cases sine <;> simp only [correctionAngularSign,Bool.false_eq_true,ite_false,ite_true] <;> ring
  · apply neckAngularCompatible_of_hasDerivAt
    intro t θ
    change HasDerivAt (fun x : ℝ => f.val.2.1 t * realAngularMode (2 * Real.pi) sine 1 (x : AddCircle (2 * Real.pi)))
      (correctionAngularSign sine * (f.val.2.1 t * realAngularMode (2 * Real.pi) (!sine) 1 (θ : AddCircle (2 * Real.pi)))) θ
    have h := (hasDerivAt_realAngularMode sine 1 θ).const_mul (f.val.2.1 t)
    norm_num only [Nat.cast_one] at h
    convert! h using 1
    cases sine <;> simp only [correctionAngularSign,Bool.false_eq_true,ite_false,ite_true] <;> ring
  · apply neckAngularCompatible_of_hasDerivAt
    intro t θ
    change HasDerivAt (fun x : ℝ => correctionAngularSign sine *
      (f.val.1 t * realAngularMode (2 * Real.pi) (!sine) 1 (x : AddCircle (2 * Real.pi))))
      ((-1 : ℝ) * (f.val.1 t * realAngularMode (2 * Real.pi) sine 1 (θ : AddCircle (2 * Real.pi)))) θ
    have h := ((hasDerivAt_realAngularMode (!sine) 1 θ).const_mul (f.val.1 t)).const_mul (correctionAngularSign sine)
    norm_num only [Nat.cast_one] at h
    convert! h using 1
    cases sine <;> simp only [correctionAngularSign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> ring

def intervalFirstModeCompatibleJet {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α) (sine : Bool) :
    NeckC2HolderJet hS α :=
  ⟨intervalFirstModeAmbient hS hα1 f sine,intervalFirstModeAmbient_mem hS hα1 f sine⟩

@[simp] theorem intervalFirstModeCompatibleJet_value {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α)
    (sine : Bool) (p : AngularCylinder S) :
    values (intervalFirstModeCompatibleJet hS hα1 f sine).val.1 p =
      f.val.1 p.1 * realAngularMode (2 * Real.pi) sine 1 p.2 := rfl

theorem norm_intervalFirstModeCompatibleJet_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : IntervalJet (show -S ≤ S by linarith) α) (sine : Bool) :
    ‖intervalFirstModeCompatibleJet hS hα1 f sine‖ ≤ 6 * ‖f‖ := by
  have hlo (phase first : Bool) :
      ‖intervalFirstModeSource hα1 phase (intervalJetLowerSource hα1 f first)‖ ≤ 6 * ‖f‖ := by
    apply (norm_intervalFirstModeSource_le hα1 phase _).trans
    have h := mul_le_mul_of_nonneg_left (norm_intervalJetLowerSource_le hα1 f first)
      (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h]
  have hhi : ‖intervalFirstModeSource hα1 sine f.val.2.2‖ ≤ 6 * ‖f‖ := by
    apply (norm_intervalFirstModeSource_le hα1 sine _).trans
    have h := (norm_snd_le f.val.2).trans (norm_snd_le f.val)
    change ‖f.val.2.2‖ ≤ ‖f‖ at h
    nlinarith [norm_nonneg f]
  have hs (c : ℝ) (hc : |c| = 1) (phase first : Bool) :
      ‖c • intervalFirstModeSource hα1 phase (intervalJetLowerSource hα1 f first)‖ ≤ 6 * ‖f‖ := by
    rw [norm_smul,Real.norm_eq_abs,hc,one_mul]
    exact hlo phase first
  change max _ (max _ (max _ (max _ (max _ _)))) ≤ _
  exact max_le (hlo sine false) (max_le (hlo sine true)
    (max_le (hs _ (abs_correctionAngularSign sine) (!sine) false)
    (max_le hhi (max_le (hs _ (abs_correctionAngularSign sine) (!sine) true)
      (hs (-1) (by norm_num) sine false)))))

def intervalFirstModeCompatibleLinear {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (sine : Bool) :
    IntervalJet (show -S ≤ S by linarith) α →ₗ[ℝ] NeckC2HolderJet hS.le α where
  toFun f := intervalFirstModeCompatibleJet hS.le hα1 f sine
  map_add' f g := by
    apply neckC2HolderJet_ext_value hS
    intro p
    change (f.val.1 p.1 + g.val.1 p.1) * _ = f.val.1 p.1 * _ + g.val.1 p.1 * _
    ring
  map_smul' c f := by
    apply neckC2HolderJet_ext_value hS
    intro p
    change (c * f.val.1 p.1) * _ = c * (f.val.1 p.1 * _)
    ring

def intervalFirstModeCompatibleCLM {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (sine : Bool) :
    IntervalJet (show -S ≤ S by linarith) α →L[ℝ] NeckC2HolderJet hS.le α :=
  (intervalFirstModeCompatibleLinear hS hα1 sine).mkContinuous 6
    (fun f => norm_intervalFirstModeCompatibleJet_le hS.le hα1 f sine)


end Steklov.Realization.Analytic.Neck
