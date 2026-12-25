module

public import SteklovLean.Realization.Analytic.NeckAxisReflection
public import SteklovLean.Realization.Analytic.NeckInhomogeneous

@[expose] public section

/-! **The reflection `φ ↦ -φ` of the half necks** (prop:matrixzero): the maps on sources, heights and half traces, and the covariance of the
half neck problem. The source coefficient and the gauge of the first mode change sign, because `sin φ` is odd. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set Interface
local instance localInstance_54650a49_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `φ ↦ -φ` on `[-π/2, π/2]`. -/
def halfAngleNeg (x : NeckHalfAngle) : NeckHalfAngle := ⟨-x.val, by linarith [x.2.2], by linarith [x.2.1]⟩
@[simp] theorem halfAngleNeg_val (x : NeckHalfAngle) : (halfAngleNeg x).val = -x.val := rfl
@[simp] theorem halfAngleNeg_neg (x : NeckHalfAngle) : halfAngleNeg (halfAngleNeg x) = x := Subtype.ext (neg_neg _)

theorem halfAngleNeg_isometry : Isometry halfAngleNeg :=
  Isometry.of_dist_eq fun x y => by rw [Subtype.dist_eq, Subtype.dist_eq]; exact dist_neg_neg _ _

def halfAngleNegMap : C(NeckHalfAngle, NeckHalfAngle) := ⟨halfAngleNeg, halfAngleNeg_isometry.continuous⟩

theorem halfAngleNeg_endpoint (right : Bool) : halfAngleNeg (halfAngleEndpoint right) = halfAngleEndpoint (!right) := by
  cases right <;> exact Subtype.ext (by simp [halfAngleEndpoint])

/-- `(t, φ) ↦ (t, -φ)` on the half cylinder. -/
def halfNeckNegMap (S : ℝ) : C(HalfAngularCylinder S, HalfAngularCylinder S) :=
  ⟨fun p => (p.1, halfAngleNeg p.2), continuous_fst.prodMk (halfAngleNeg_isometry.continuous.comp continuous_snd)⟩

theorem halfNeckNegMap_isometry (S : ℝ) : Isometry (halfNeckNegMap S) :=
  Isometry.of_dist_eq fun p q => by
    change max (dist p.1 q.1) (dist (halfAngleNeg p.2) (halfAngleNeg q.2)) = _
    rw [halfAngleNeg_isometry.dist_eq]
    rfl

/-- The reflection of half neck sources. -/
def halfNeckSourceNegCLM (S : ℝ) (α : ℝ≥0) : HalfAngularSource S α →L[ℝ] HalfAngularSource S α :=
  nonexpandingSourcePullbackCLM α (halfNeckNegMap S) (halfNeckNegMap_isometry S).lipschitzWith

theorem halfNeckSourceNegCLM_values (S : ℝ) (α : ℝ≥0) (q : HalfAngularSource S α) (p : HalfAngularCylinder S) :
    values (halfNeckSourceNegCLM S α q) p = values q (p.1, halfAngleNeg p.2) := rfl

/-- The reflection of half neck heights. -/
def halfNeckHeightNegCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    neckAngularInvariantJetSubmodule hS α →L[ℝ] neckAngularInvariantJetSubmodule hS α :=
  ((neckC2AxisReflectionCLM hS α).domRestrict _).codRestrict _ fun U => by
    refine (mem_neckAngularInvariantJetSubmodule_iff hS α _).mpr ?_
    exact (neckC2AxisReflectionCLM_comm hS α U.val).trans
      (congrArg _ ((mem_neckAngularInvariantJetSubmodule_iff hS α U.val).mp U.property))

theorem halfNeckHeightNegCLM_val {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (U : neckAngularInvariantJetSubmodule hS α) :
    (halfNeckHeightNegCLM hS α U).val = neckC2AxisReflectionCLM hS α U.val := rfl

theorem halfNeckHeightNegCLM_values {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (U : neckAngularInvariantJetSubmodule hS α) (t : Icc (-S) S)
    (θ : AddCircle (2 * Real.pi)) : values (halfNeckHeightNegCLM hS α U).val.val.1 (t, θ) = values U.val.val.1 (t, -θ) := rfl

theorem sine_integral_neg (a : ℝ) (f : ℝ → ℝ) : ∫ θ in (-a)..a, Real.sin θ * f (-θ) = -∫ θ in (-a)..a, Real.sin θ * f θ := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) fun θ : ℝ => Real.sin θ * f θ
  rw [neg_neg] at h
  rw [← h, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.sin_neg]
  ring

/-- The first-mode gauge is odd. -/
theorem halfNeckGauge_neg {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : neckAngularInvariantJetSubmodule hS.le α) :
    halfNeckGauge hS (halfNeckHeightNegCLM hS.le α U).val = -halfNeckGauge hS U.val := by
  have h := sine_integral_neg (Real.pi / 2) fun θ : ℝ => values U.val.val.1 (⟨0, by linarith, hS.le⟩, (θ : AddCircle (2 * Real.pi)))
  have e (θ : ℝ) := (halfNeckHeightNegCLM_values hS.le α U ⟨0, by linarith, hS.le⟩ (θ : AddCircle (2 * Real.pi))).trans
    (congrArg (fun x => values U.val.val.1 (⟨0, by linarith, hS.le⟩, x)) (AddCircle.coe_neg (p := 2 * Real.pi) (x := θ)).symm)
  have e1 := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := -(Real.pi / 2)) (b := Real.pi / 2)
    fun θ _ => congrArg (Real.sin θ * ·) (e θ)
  exact (congrArg ((2 / Real.pi) * ·) (e1.trans h)).trans (mul_neg _ _)

theorem neckCompatibleJacobiSlice_neg {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (U : NeckC2HolderJet hS α) (t : Icc (-S) S)
    (θ : AddCircle (2 * Real.pi)) : neckCompatibleJacobiSlice (neckC2AxisReflectionCLM hS α U) t θ = neckCompatibleJacobiSlice U t (-θ) :=
  congrArg (fun f : AngularSource S α => values f (t, θ)) (neckClosedC2JacobiCLM_axisReflection hS hα1 U)

/-- **The reflected half neck solution**: the source coefficient and the gauge change sign. -/
theorem IsHalfNeckSolution.reflect {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {q : HalfAngularSource S α} {g : ℝ}
    {U : neckAngularInvariantJetSubmodule hS.le α} {z : ℝ} (hα1 : (α : ℝ) ≤ 1) (h : IsHalfNeckSolution χ hS q g U z) :
    IsHalfNeckSolution χ hS (halfNeckSourceNegCLM S α q) (-g) (halfNeckHeightNegCLM hS.le α U) (-z) := by
  refine ⟨fun t ht x => ?_, (halfNeckGauge_neg hS U).trans (congrArg _ h.gauge)⟩
  have h1 := h.equation t ht (halfAngleNeg x)
  rw [halfAngleNeg_val, AddCircle.coe_neg, Real.sin_neg] at h1
  rw [halfNeckHeightNegCLM_val, neckCompatibleJacobiSlice_neg hS.le hα1, h1, halfNeckSourceNegCLM_values]
  ring

/-! ### The half traces -/
theorem half_le : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]

/-- Composition with `φ ↦ -φ`. -/
def halfNegCLM : (NeckHalfAngle →ᵇ ℝ) →L[ℝ] (NeckHalfAngle →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.compContinuous halfAngleNegMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm (halfAngleNeg x)


theorem halfAngleNeg_projIcc (s : ℝ) : halfAngleNeg (projIcc _ _ half_le s) = projIcc _ _ half_le (-s) := by
  refine Subtype.ext ?_
  change -max (-(Real.pi / 2)) (min (Real.pi / 2) s) = max (-(Real.pi / 2)) (min (Real.pi / 2) (-s))
  have := Real.pi_pos
  rcases le_total s (Real.pi / 2) with h1 | h1
  · rcases le_total s (-(Real.pi / 2)) with h2 | h2
    · rw [min_eq_right h1, max_eq_left h2, min_eq_left (by linarith), max_eq_right (by linarith), neg_neg]
    · rw [min_eq_right h1, max_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_left h1, max_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]

theorem intervalIntegral_halfNeg (f : NeckHalfAngle →ᵇ ℝ) (x y : ℝ) :
    intervalIntegralCLM half_le x y (halfNegCLM f) = -intervalIntegralCLM half_le (-x) (-y) f := by
  change ∫ s in x..y, f (halfAngleNeg (projIcc _ _ half_le s)) = -∫ s in (-x)..(-y), f (projIcc _ _ half_le s)
  simp only [halfAngleNeg_projIcc]
  rw [intervalIntegral.integral_comp_neg (fun s => f (projIcc _ _ half_le s)), intervalIntegral.integral_symm]

/-- The reflection of the sources on the half circle. -/
def halfSourceNegCLM (α : ℝ≥0) : Source NeckHalfAngle α →L[ℝ] Source NeckHalfAngle α :=
  nonexpandingSourcePullbackCLM α halfAngleNegMap halfAngleNeg_isometry.lipschitzWith

/-- The reflection of the value traces: `(u, u', u'') ↦ (u, -u', u'')∘(-)`. -/
def halfC2NegCLM (α : ℝ≥0) : HalfNeumannC2Jet α →L[ℝ] HalfNeumannC2Jet α :=
  ((((halfNegCLM.prodMap ((-halfNegCLM).prodMap (halfSourceNegCLM α))).domRestrict _).codRestrict (jetSubmodule half_le α) fun F x y => by
    have h := F.property (halfAngleNeg x) (halfAngleNeg y)
    constructor
    · change F.val.1 (halfAngleNeg y) - F.val.1 (halfAngleNeg x) = intervalIntegralCLM half_le x y (-halfNegCLM F.val.2.1)
      rw [map_neg, intervalIntegral_halfNeg, neg_neg]
      exact h.1
    · change -(F.val.2.1 (halfAngleNeg y)) - -(F.val.2.1 (halfAngleNeg x)) = intervalIntegralCLM half_le x y (halfNegCLM (values F.val.2.2))
      rw [intervalIntegral_halfNeg]
      have h2 : F.val.2.1 (halfAngleNeg y) - F.val.2.1 (halfAngleNeg x) = intervalIntegralCLM half_le (-x.val) (-y.val) (values F.val.2.2) := h.2
      rw [← h2]
      ring).domRestrict _).codRestrict (halfNeumannC2Submodule α) fun F => by
    refine (mem_halfNeumannC2Submodule_iff α _).mpr fun right => ?_
    change -(F.val.val.2.1 (halfAngleNeg (halfAngleEndpoint right))) = 0
    rw [halfAngleNeg_endpoint, (mem_halfNeumannC2Submodule_iff α F.val).mp F.property, neg_zero]

/-- The reflection of the derivative traces. -/
def halfC1NegCLM (α : ℝ≥0) : HalfNeumannC1Jet α →L[ℝ] HalfNeumannC1Jet α :=
  ((((halfNegCLM.prodMap (-halfSourceNegCLM α)).domRestrict _).codRestrict (intervalC1Submodule half_le α) fun F x y => by
    have h := F.property (halfAngleNeg x) (halfAngleNeg y)
    change F.val.1 (halfAngleNeg y) - F.val.1 (halfAngleNeg x) = intervalIntegralCLM half_le x y (-halfNegCLM (values F.val.2))
    rw [map_neg, intervalIntegral_halfNeg, neg_neg]
    exact h).domRestrict _).codRestrict (halfNeumannC1Submodule α) fun F => by
    refine (mem_halfNeumannC1Submodule_iff α _).mpr fun right => ?_
    change -(values F.val.val.2 (halfAngleNeg (halfAngleEndpoint right))) = 0
    rw [halfAngleNeg_endpoint, (mem_halfNeumannC1Submodule_iff α F.val).mp F.property, neg_zero]


theorem neckHalfC1RadialTrace_neg {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S) (U : neckAngularInvariantJetSubmodule hS α) :
    neckHalfC1RadialTraceCLM hS α t (halfNeckHeightNegCLM hS α U) = halfC1NegCLM α (neckHalfC1RadialTraceCLM hS α t U) := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  · exact BoundedContinuousFunction.ext fun x => congrArg (fun θ => values U.val.val.2.1 (t, θ)) (AddCircle.coe_neg _).symm
  · exact source_ext fun x => congrArg (fun θ => -values U.val.val.2.2.2.2.1 (t, θ)) (AddCircle.coe_neg _).symm

/-- The normal trace commutes with the reflection. -/
theorem neckHalfC1NormalTrace_neg {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (right : Bool) (U : neckAngularInvariantJetSubmodule hS.le α) :
    neckHalfC1NormalTraceCLM hS α right (halfNeckHeightNegCLM hS.le α U) = halfC1NegCLM α (neckHalfC1NormalTraceCLM hS α right U) := by
  have h := neckHalfC1RadialTrace_neg hS.le α (cylinderEndpoint hS right) U
  cases right
  · exact (congrArg Neg.neg h).trans (map_neg (halfC1NegCLM α) _).symm
  · exact h


end Steklov.Realization.Analytic.Neck
