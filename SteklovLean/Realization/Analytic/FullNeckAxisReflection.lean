module

public import SteklovLean.Realization.Analytic.NeckHalfAxisReflection

@[expose] public section

/-! **The reflection `φ ↦ -φ` of the full necks**: the covariance of the full neck problem and of the traces at the cuts. The coefficient and the gauge of `cos φ` are kept, those of `sin φ` change sign. (For the half necks see `NeckHalfAxisReflection`.) -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set Interface
local instance localInstance_38f632e0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Circ" => AddCircle (2 * Real.pi)

/-- `(z₁, z₂) ↦ (z₁, -z₂)` on the coefficients of `cos φ` and `sin φ`. -/
def coefficientReflect (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

theorem circleCosine_neg_angle (n : ℤ) (θ : Circ) : circleCosine (2 * Real.pi) n (-θ) = circleCosine (2 * Real.pi) n θ := by
  unfold circleCosine
  rw [fourier_apply, fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_re]

theorem circleSine_neg_angle (n : ℤ) (θ : Circ) : circleSine (2 * Real.pi) n (-θ) = -circleSine (2 * Real.pi) n θ := by
  unfold circleSine
  rw [fourier_apply, fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_im]

/-- The first moments of the reflected function. -/
theorem angularMoment_neg_angle (f : Circ → ℝ) (sine : Bool) (n : ℤ) :
    angularMoment (2 * Real.pi) (fun θ => f (-θ)) sine n = if sine then -angularMoment (2 * Real.pi) f true n else angularMoment (2 * Real.pi) f false n := by
  unfold angularMoment
  rw [← MeasureTheory.integral_neg_eq_self]
  cases sine
  · simp only [neg_neg, realAngularMode, Bool.false_eq_true, ite_false, circleCosine_neg_angle]
  · simp only [neg_neg, realAngularMode, ite_true, circleSine_neg_angle, neg_mul]
    exact MeasureTheory.integral_neg _

theorem fullNeckGauge_axisReflection {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (sine : Bool) :
    fullNeckGauge hS (neckC2AxisReflectionCLM hS.le α U) sine = if sine then -fullNeckGauge hS U true else fullNeckGauge hS U false := by
  have h := angularMoment_neg_angle (fun θ => values U.val.1 (⟨0, by linarith, hS.le⟩, θ)) sine 1
  refine (congrArg (2 * ·) h).trans ?_
  cases sine
  · rfl
  · exact mul_neg _ _

/-- **The reflected full neck solution.** -/
theorem IsFullNeckSolution.reflect {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {q : AngularSource S α} {g : ℝ × ℝ} {U : NeckC2HolderJet hS.le α} {z : ℝ × ℝ} (hα1 : (α : ℝ) ≤ 1)
    (h : IsFullNeckSolution χ hS q g U z) : IsFullNeckSolution χ hS (neckAxisReflectionCLM S α q) (coefficientReflect g) (neckC2AxisReflectionCLM hS.le α U) (coefficientReflect z) := by
  refine ⟨fun t ht θ => ?_, fun sine => ?_⟩
  · rw [neckCompatibleJacobiSlice_neg hS.le hα1, h.equation t ht, circleCosine_neg_angle, circleSine_neg_angle, neckAxisReflectionCLM_values]
    change _ = fullCoreSource χ t.val * (z.1 * circleCosine (2 * Real.pi) 1 θ + -z.2 * circleSine (2 * Real.pi) 1 θ) + values q (t, -θ)
    ring
  · rw [fullNeckGauge_axisReflection, h.gauge, h.gauge]
    cases sine <;> rfl

/-! ### The traces at a full cut -/
/-- `θ ↦ -θ` on the circle. -/
def circleNegMap : C(Circ, Circ) := ⟨fun θ => -θ, continuous_neg⟩

theorem circleNegMap_lipschitz : LipschitzWith 1 circleNegMap := (isometry_neg (G := Circ)).lipschitzWith

/-- Composition with `θ ↦ -θ`. -/
def circleNegCLM : C(Circ, ℝ) →L[ℝ] C(Circ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp circleNegMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm (-x)

/-- The reflection of the sources on the circle. -/
def circleSourceNegCLM (α : ℝ≥0) : Source Circ α →L[ℝ] Source Circ α := nonexpandingSourcePullbackCLM α circleNegMap circleNegMap_lipschitz

theorem hasDerivAt_circle_neg {f : Circ → ℝ} {f' : ℝ} {θ : ℝ} (h : HasDerivAt (fun x : ℝ => f (x : Circ)) f' (-θ)) : HasDerivAt (fun x : ℝ => f (-(x : Circ))) (-f') θ := by
  have k := h.comp θ (hasDerivAt_neg θ)
  rw [mul_neg_one] at k
  exact k.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrArg f (AddCircle.coe_neg (p := 2 * Real.pi) (x := x)).symm)

/-- The reflection of the value traces: `(u, u', u'') ↦ (u, -u', u'') ∘ (-)`. -/
def circleC2NegCLM (α : ℝ≥0) : CircleC2Jet α →L[ℝ] CircleC2Jet α :=
  ((circleNegCLM.prodMap ((-circleNegCLM).prodMap (circleSourceNegCLM α))).domRestrict _).codRestrict (circleC2JetSubmodule α) fun F => by
    obtain h := (mem_circleC2JetSubmodule_iff _).mp F.property
    refine (mem_circleC2JetSubmodule_iff _).mpr ⟨fun θ => ?_, fun θ => ?_⟩
    · have k := hasDerivAt_circle_neg (h.1 (-θ))
      rw [AddCircle.coe_neg] at k
      exact k
    · have k := (hasDerivAt_circle_neg (h.2 (-θ))).neg
      rw [neg_neg, AddCircle.coe_neg] at k
      exact k

/-- The reflection of the derivative traces. -/
def circleC1NegCLM (α : ℝ≥0) : CircleC1Jet α →L[ℝ] CircleC1Jet α :=
  (((circleSourceNegCLM α).prodMap (-circleSourceNegCLM α)).domRestrict _).codRestrict (circleC1JetSubmodule α) fun F => by
    refine (mem_circleC1JetSubmodule_iff_derivative _).mpr fun θ => ?_
    have k := hasDerivAt_circle_neg ((mem_circleC1JetSubmodule_iff_derivative _).mp F.property (-θ))
    rw [AddCircle.coe_neg] at k
    exact k


theorem neckC2RadialTrace_neg {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S) (U : NeckC2HolderJet hS α) :
    neckC2RadialTraceCLM hS α t (neckC2AxisReflectionCLM hS α U) = circleC1NegCLM α (neckC2RadialTraceCLM hS α t U) :=
  Subtype.ext (Prod.ext (source_ext fun _ => rfl) (source_ext fun _ => rfl))

/-- The normal trace commutes with the reflection. -/
theorem neckC2NormalTrace_neg {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (right : Bool) (U : NeckC2HolderJet hS.le α) :
    neckC2NormalTraceCLM hS α right (neckC2AxisReflectionCLM hS.le α U) = circleC1NegCLM α (neckC2NormalTraceCLM hS α right U) := by
  have h := neckC2RadialTrace_neg hS.le α (cylinderEndpoint hS right) U
  cases right
  · exact (congrArg Neg.neg h).trans (map_neg (circleC1NegCLM α) _).symm
  · exact h


end Steklov.Realization.Analytic.Neck
