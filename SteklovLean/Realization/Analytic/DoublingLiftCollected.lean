module

public import SteklovLean.Realization.Analytic.DoublingHalfCutTraces
public import SteklovLean.Realization.Analytic.DoublingLiftComplements
public import SteklovLean.Realization.Analytic.HalfLiftHeightNormDoubling
public import SteklovLean.Realization.Analytic.SheetLiftRegular

@[expose] public section

/-! lem:lift for the doubling, in one statement: for every small `d` and for every cut, half or full, there is a
linear lift of the zero-mean data at this cut which is homogeneous off the holes, satisfies the Neumann condition on
`t = a`, has polynomially bounded height norm (also around all the other centres), and has the traces `f` and
`|∂_φ| f` at the given cut and zero at all the other cuts, up to errors `O*(R)‖f‖`. The derivative is the scaled
metric conormal derivative at every cut. The theorems assume the doubling data of the modules `Interface.ExactDoubling*`; they are constructed for the balanced data in `Analytic.DoublingInstance` and, for genus zero, in `Analytic.GenusZeroInstance`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter Interface
local instance localInstance_3d4481db_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The point `p` lies outside the closed hole of radius `R` around `(t₀, θ₀)` and all its periodic images. -/
def OutsideHole (d t0 θ0 R : ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ n : ℤ, R < ‖(⟨filledDoublingScale d t0 * (p.1 - t0), filledDoublingScale d t0 * (p.2 - θ0)⟩ : ℂ) +
    (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0) : ℝ) : ℂ) * Complex.I‖

/-- `u` solves the conjugated Jacobi equation off the hole and satisfies the Neumann condition on `t = a`. -/
def IsHomogeneousLift {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t0 θ0 R : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ s θ : ℝ, filledDoublingA d < s → OutsideHole d t0 θ0 R (s, θ) →
    ContDiffAt ℝ 2 u (s, θ) ∧ filledDoublingNativeGlobalConjugatedJacobi hd0.le hd u (s, θ) = 0) ∧
  ∀ θ : ℝ, OutsideHole d t0 θ0 R (filledDoublingA d, θ) →
    HasDerivWithinAt (fun s => u (s, θ)) 0 (Ici (filledDoublingA d)) (filledDoublingA d)

/-- The `C^{2,α}` bound in log-polar coordinates on the punctured disk of radius `g/4` around `(t₁, θ₁)`. -/
def OtherCentreBound (α : ℝ≥0) (d g t1 θ1 : ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  PatchC2Bound α {z | filledDoublingA d ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
    (fun z => u (centrePolar t1 θ1 z)) M

section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
  (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R) (hR1 : R ≤ 1)
  (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The lift from a full cut is regular on the closed sheet outside its hole. -/
theorem fullBoundaryLiftValue_regularAt (f : CircleMeanZeroC2Jet α) {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1)
    (hout : OutsideHole d t.val θ0 R p) :
    RegularAt (filledDoublingA d) (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) p :=
  regularAt_sub_correction hd0.le hd hα1.le hδ.le hδ1.le _ _ hp
    (filledPhysicalPeriodizedSeed_contDiffAt_exterior hd0.le hd hR t θ0 _ p hout)

theorem fullBoundaryLiftValue_periodic (f : CircleMeanZeroC2Jet α) (s θ : ℝ) :
    fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (s, θ + 2 * Real.pi) =
      fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f (s, θ) :=
  congrArg₂ (· - ·) (physicalCentrePeriodization_angular_periodic _ _ _ s θ)
    (filledCorrection_periodic hd0.le hd hα1.le hδ.le hδ1.le _ _ s θ)
end

/-- Linearity on the sheet `t ≥ a`. -/
def IsLinearOnSheet {X : Type*} [AddCommGroup X] [Module ℝ X] (a : ℝ) (E : X → ℝ × ℝ → ℝ) : Prop :=
  ∀ (c : ℝ) (f f' : X) (s θ : ℝ), a ≤ s → E (c • f + f') (s, θ) = c * E f (s, θ) + E f' (s, θ)

section
variable {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ)) (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi))
  (halfAngles : ExactDoublingHalfCentreAngles β) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (δ g B : ℝ) (n : ℕ)

/-- The factor `1 + |log R|` at the cut radius `R = (5/2)√τ`. -/
def cutLog (d : ℝ) : ℝ := 1 + |Real.log (articleDoublingCutRadius offsets d)|

/-- **All the properties required in lem:lift, for the lift `E` from the full cut `i`.** -/
structure FullCutLift {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (i : Fin γ) (θ0 : ℝ)
    (E : CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ) : Prop where
  linear : IsLinearOnSheet (filledDoublingA d) E
  homogeneous : ∀ f, IsHomogeneousLift hd0 hd (filledDoublingT d + offsets.shift d i) θ0
    (articleDoublingCutRadius offsets d) (E f)
  regular : ∀ f, ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
    OutsideHole d (filledDoublingT d + offsets.shift d i) θ0 (articleDoublingCutRadius offsets d) p →
    RegularAt (filledDoublingA d) (E f) p
  periodic : ∀ f s θ, E f (s, θ + 2 * Real.pi) = E f (s, θ)
  height : ∀ f, ∃ κ : ℝ, articleDoublingCutRadius offsets d < κ ∧ κ ≤ g / 4 ∧ κ⁻¹ ≤ B * cutLog offsets d ^ n ∧
    FullLiftHeightBound α δ (filledDoublingA d) (filledDoublingT d + offsets.shift d i) θ0
      (filledDoublingScale d (filledDoublingT d + offsets.shift d i)) (articleDoublingCutRadius offsets d) κ
      (filledDoublingT d + 12) (E f) (B * cutLog offsets d ^ n * ‖f‖)
  at_full_centres : ∀ f, ∀ j, i ≠ j → ∀ θ1 : ℝ, (θ1 : AddCircle (2 * Real.pi)) = fullAngle d j →
    OtherCentreBound α d g (filledDoublingT d + offsets.shift d j) θ1 (E f) (B * cutLog offsets d ^ n * ‖f‖)
  at_half_centres : ∀ f, ∀ (j : Fin β) (θ1 : ℝ), (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j →
    OtherCentreBound α d g (filledDoublingA d) θ1 (E f) (B * cutLog offsets d ^ n * ‖f‖)
  own_traces : ∀ f, FullCutTraces α d (filledDoublingT d + offsets.shift d i) θ0 (articleDoublingCutRadius offsets d)
    (E f) (fun θ => f.val.val.1 θ) (fun θ => values (poissonNormalHolderCLM hα hα1 f.val).val.1 θ)
    (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖)
  full_traces : ∀ f, ∀ j, i ≠ j → ∀ θ1 : ℝ, (θ1 : AddCircle (2 * Real.pi)) = fullAngle d j →
    FullCutTraces α d (filledDoublingT d + offsets.shift d j) θ1 (articleDoublingCutRadius offsets d) (E f) 0 0
      (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖)
  half_traces : ∀ f, ∀ (j : Fin β) (θ1 : ℝ), (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j →
    HalfCutTraces α d (filledDoublingA d) θ1 (articleDoublingCutRadius offsets d) (E f) 0 0
      (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖)

/-- **All the properties required in lem:lift, for the lift `E` from the half cut `i`.** The derivative trace is the
Poisson normal derivative of the even extension of the datum. -/
structure HalfCutLift {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (i : Fin β) (θ0 : ℝ)
    (E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ) : Prop where
  linear : IsLinearOnSheet (filledDoublingA d) E
  homogeneous : ∀ f, IsHomogeneousLift hd0 hd (filledDoublingA d) θ0 (articleDoublingCutRadius offsets d) (E f)
  regular : ∀ f, ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 →
    OutsideHole d (filledDoublingA d) θ0 (articleDoublingCutRadius offsets d) p → RegularAt (filledDoublingA d) (E f) p
  periodic : ∀ f s θ, E f (s, θ + 2 * Real.pi) = E f (s, θ)
  height : ∀ f, ∃ κ : ℝ, articleDoublingCutRadius offsets d < κ ∧ κ ≤ g / 4 ∧ κ⁻¹ ≤ B * cutLog offsets d ^ n ∧
    LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d (filledDoublingA d))
      (articleDoublingCutRadius offsets d) κ (filledDoublingT d + 12) (E f) (B * cutLog offsets d ^ n * ‖f‖)
  at_full_centres : ∀ f, ∀ (j : Fin γ) (θ1 : ℝ), (θ1 : AddCircle (2 * Real.pi)) = fullAngle d j →
    OtherCentreBound α d g (filledDoublingT d + offsets.shift d j) θ1 (E f) (B * cutLog offsets d ^ n * ‖f‖)
  at_half_centres : ∀ f, ∀ j, i ≠ j → ∀ θ1 : ℝ, (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j →
    OtherCentreBound α d g (filledDoublingA d) θ1 (E f) (B * cutLog offsets d ^ n * ‖f‖)
  own_traces : ∀ f, HalfCutTraces α d (filledDoublingA d) θ0 (articleDoublingCutRadius offsets d) (E f)
    (fun x => f.val.val.val.1 x)
    (fun x => values (poissonNormalHolderCLM hα hα1 (halfMeanZeroC2ExtensionCLM α f).val).val.1
      (x.val : AddCircle (2 * Real.pi)))
    (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖)
  full_traces : ∀ f, ∀ (j : Fin γ) (θ1 : ℝ), (θ1 : AddCircle (2 * Real.pi)) = fullAngle d j →
    FullCutTraces α d (filledDoublingT d + offsets.shift d j) θ1 (articleDoublingCutRadius offsets d) (E f) 0 0
      (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖)
  half_traces : ∀ f, ∀ j, i ≠ j → ∀ θ1 : ℝ, (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j →
    HalfCutTraces α d (filledDoublingA d) θ1 (articleDoublingCutRadius offsets d) (E f) 0 0
      (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖)

end

theorem FullLiftHeightBound.mono {α : ℝ≥0} {δ a t1 θ0 k R κ S M M' : ℝ} {u : ℝ × ℝ → ℝ}
    (h : FullLiftHeightBound α δ a t1 θ0 k R κ S u M) (hM : M ≤ M') :
    FullLiftHeightBound α δ a t1 θ0 k R κ S u M' := by
  obtain ⟨h1, h2, c, w, h3, h4, h5⟩ := h
  exact ⟨h1.mono hM, h2.mono hM, c, w, h3.trans hM, h4, h5.mono hM⟩

theorem LiftHeightBound.mono {α : ℝ≥0} {δ a θ0 k R κ S M M' : ℝ} {u : ℝ × ℝ → ℝ}
    (h : LiftHeightBound α δ a θ0 k R κ S u M) (hM : M ≤ M') : LiftHeightBound α δ a θ0 k R κ S u M' := by
  obtain ⟨h1, h2, c, w, h3, h4, h5⟩ := h
  exact ⟨h1.mono hM, h2.mono hM, c, w, h3.trans hM, h4, h5.mono hM⟩

/-- Comparison of two polynomial rates. -/
theorem rate_mono {b B K Y N N' : ℝ} {m n : ℕ} (hb : |b| * K ≤ B) (hmn : m ≤ n) (hY : 1 ≤ Y) (hN' : 0 ≤ N')
    (hN : 0 ≤ N) (hNN : N' ≤ K * N) : b * Y ^ m * N' ≤ B * Y ^ n * N := by
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  calc b * Y ^ m * N' ≤ |b| * Y ^ n * (K * N) := by
        have := pow_le_pow_right₀ hY hmn
        have := le_abs_self b
        gcongr
    _ = (|b| * K) * Y ^ n * N := by ring
    _ ≤ _ := by gcongr

theorem rate_mono_radius {b B K Y R N N' : ℝ} {m n : ℕ} (hb : |b| * K ≤ B) (hmn : m ≤ n) (hY : 1 ≤ Y) (hR : 0 ≤ R)
    (hN' : 0 ≤ N') (hN : 0 ≤ N) (hNN : N' ≤ K * N) : b * R * Y ^ m * N' ≤ B * R * Y ^ n * N := by
  have h := mul_le_mul_of_nonneg_left (rate_mono hb hmn hY hN' hN hNN) hR
  calc b * R * Y ^ m * N' = R * (b * Y ^ m * N') := by ring
    _ ≤ R * (B * Y ^ n * N) := h
    _ = _ := by ring

theorem rate_mono_inverse {b B K Y x : ℝ} {m n : ℕ} (hb : |b| * K ≤ B) (hK : 1 ≤ K) (hmn : m ≤ n) (hY : 1 ≤ Y)
    (hx : x ≤ b * Y ^ m) : x ≤ B * Y ^ n := by
  have h := rate_mono (N := 1) (N' := 1) hb hmn hY zero_le_one zero_le_one (by rwa [mul_one])
  rw [mul_one, mul_one] at h
  exact hx.trans h

theorem isLinearOnSheet_of_eval {X : Type*} [AddCommGroup X] [Module ℝ X] {a : ℝ} {E : X → ℝ × ℝ → ℝ}
    (Λ : FilledCylinder a → X →ₗ[ℝ] ℝ)
    (e : ∀ (h : X) (s : Ici a) (θ : ℝ), Λ (s, (θ : AddCircle (2 * Real.pi))) h = E h (s.val, θ)) :
    IsLinearOnSheet a E := by
  intro c f f' s θ hs
  have h0 := (Λ (⟨s, hs⟩, (θ : AddCircle (2 * Real.pi)))).map_add (c • f) f'
  have h1 := (Λ (⟨s, hs⟩, (θ : AddCircle (2 * Real.pi)))).map_smul c f
  have e0 := e (c • f + f') ⟨s, hs⟩ θ
  have e1 := e f ⟨s, hs⟩ θ
  have e2 := e f' ⟨s, hs⟩ θ
  rw [← e0, h0, h1, e1, e2, smul_eq_mul]

theorem IsLinearOnSheet.comp {X X' : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X'] {a : ℝ}
    {E : X → ℝ × ℝ → ℝ} (h : IsLinearOnSheet a E) (L : X' →ₗ[ℝ] X) : IsLinearOnSheet a (fun f => E (L f)) := by
  intro c f f' s θ hs
  have h1 := h c (L f) (L f') s θ hs
  rw [← map_smul, ← map_add] at h1
  exact h1

/-- Main part minus correction is linear in the datum whenever the correction is. -/
theorem seed_sub_correction_linear {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (Z : CircleMeanZeroC2Jet α →L[ℝ] ℝ × FilledC2HolderJet (filledDoublingA d) α) :
    IsLinearOnSheet (filledDoublingA d)
      (fun f => filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t θ0 R f.val (Z f).1 (Z f).2) :=
  isLinearOnSheet_of_eval
    (fun p => ((filledPhysicalQuotientSeedEvalCLM hd0 hd t θ0 R p).comp (circleMeanZeroC2Submodule α).subtypeL -
      (filledNativeQuotientCorrectionEvalCLM hd hα1 hδ hδ1 p).comp Z).toLinearMap)
    fun h s θ => filledHomogeneousQuotient_real hd0 hd hα1 hδ hδ1 t s θ0 R θ h.val _ _

theorem halfLift_linear {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsLinearOnSheet (filledDoublingA d) (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1) :=
  (seed_sub_correction_linear hd0.le hd hα1.le hδ.le hδ1.le t θ0
    (halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1)).comp (halfMeanZeroC2ExtensionCLM α).toLinearMap

theorem fullLift_linear {d δ R : ℝ} {α : ℝ≥0} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R) (hR1 : R ≤ 1)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    IsLinearOnSheet (filledDoublingA d) (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1) :=
  seed_sub_correction_linear hd0.le hd hα1.le hδ.le hδ1.le t θ0
    (fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1)

section
variable {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ)) (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi))
  (halfAngles : ExactDoublingHalfCentreAngles β)

/-- All the centres of the doubling, with their periodic images, are at distance at least `g`. -/
def CentreGap (g d : ℝ) : Prop :=
  (∀ i j : Fin γ, i ≠ j → ∀ θ0 θ1 : ℝ, (θ0 : AddCircle (2 * Real.pi)) = fullAngle d i →
    (θ1 : AddCircle (2 * Real.pi)) = fullAngle d j → ∀ (s : ℝ) (m : ℤ),
      g ≤ ‖(⟨s, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) ∧
  (∀ i j : Fin β, i ≠ j → ∀ θ0 θ1 : ℝ, (θ0 : AddCircle (2 * Real.pi)) = halfAngles.angle d i →
    (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j → ∀ (s : ℝ) (m : ℤ),
      g ≤ ‖(⟨s, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) ∧
  ∀ (i : Fin γ) (y : ℝ), g ≤ ‖(⟨filledDoublingT d + offsets.shift d i - filledDoublingA d, y⟩ : ℂ)‖ ∧
    g ≤ ‖(⟨filledDoublingA d - (filledDoublingT d + offsets.shift d i), y⟩ : ℂ)‖

theorem one_le_cutLog (d : ℝ) : 1 ≤ cutLog offsets d := le_add_of_nonneg_right (abs_nonneg _)

/-- **The lifts from the full cuts of the doubling, with the height norm for every admissible number `k` of excluded strips**:
`Bₛ Y^{nₛ} ≤ e^{5k} ≤ Eₛ Y^{eₛ}`, `Y = 1 + |log R|`; the radius `λ · stripRadius` is the same for all lifts. -/
theorem doubling_full_lifts_at (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg0 : 0 < g) (hg : g ≤ 1) (hgap : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), CentreGap offsets fullAngle halfAngles g d) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ, ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      ∀ (i : Fin γ) (θ0 : ℝ), (θ0 : AddCircle (2 * Real.pi)) = fullAngle d i →
        ∃ E : CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ,
          FullCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i θ0 E ∧
          ∀ f (k : ℕ), Bs * cutLog offsets d ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * cutLog offsets d ^ es →
            FullLiftHeightBound α δ (filledDoublingA d) (filledDoublingT d + offsets.shift d i) θ0
              (filledDoublingScale d (filledDoublingT d + offsets.shift d i)) (articleDoublingCutRadius offsets d)
              (filledDoublingScale d (filledDoublingT d + offsets.shift d i) * stripRadius d (filledDoublingT d + offsets.shift d i) k)
              (filledDoublingT d + 12) (E f) (B * cutLog offsets d ^ n * ‖f‖) := by
  have hat := doubling_fullLift_height_norm_at offsets hα hα1 (L := 12) hδ hδ1 (by norm_num) (κ0 := g / 4) (by linarith)
  obtain ⟨Bs, ns, hBs, hat⟩ := hat
  refine ⟨Bs, ns, hBs, fun {Es} hEs es => ?_⟩
  have hat := hat hEs es
  obtain ⟨Bh, nh, hat⟩ := hat
  have hBh0 := abs_nonneg Bh
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · refine ⟨0, 0, le_rfl, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with d hd
    exact ⟨hd.1, hd.2.le, fun i => absurd i.pos (by omega)⟩
  refine (hA hγ).elim fun A hAe => ?_
  subst hAe
  refine (doubling_fullLift_at_full_centres offsets hα hα1 hδ hδ1 (le_refl 12) hg0 hg).elim fun B1 h1 =>
    h1.elim fun n1 h1 => ?_
  refine (doubling_lift_other_cut_traces offsets A halfAngles.angle hα hα1 hδ hδ1).elim fun B2 h2 => ?_
  refine (half_to_half_small_d offsets halfAngles).elim fun _ h3 => h3.elim fun C h3 => ?_
  refine (half_own_trace_rate (L := 1) hα hδ hδ1 h3.2.1).elim fun B3 h4 => ?_
  have hB1 : |120 * B1| * 1 ≤ 120 * |B1| + |B2| + |B3| + |Bh| := by
    rw [abs_mul, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 120)]; linarith [abs_nonneg B2, abs_nonneg B3]
  have hB1' : |B1| * 1 ≤ 120 * |B1| + |B2| + |B3| + |Bh| := by linarith [abs_nonneg B1, abs_nonneg B2, abs_nonneg B3]
  have hB2 : |B2| * 1 ≤ 120 * |B1| + |B2| + |B3| + |Bh| := by linarith [abs_nonneg B1, abs_nonneg B3]
  have hB3 : |B3| * 1 ≤ 120 * |B1| + |B2| + |B3| + |Bh| := by linarith [abs_nonneg B1, abs_nonneg B2]
  have hBh : |Bh| * 1 ≤ 120 * |B1| + |B2| + |B3| + |Bh| := by linarith [abs_nonneg B1, abs_nonneg B2, abs_nonneg B3]
  refine ⟨120 * |B1| + |B2| + |B3| + |Bh|, n1 + 44 + nh, by positivity, ?_⟩
  refine (h1.and (h2.2.and (h3.2.2.and (hgap.and ((exact_doubling_centres_eventually_unit_bounded offsets).and hat))))).mono
    fun d hev => ?_
  refine hev.1.elim fun hd0 h1 => h1.elim fun hd h1 => h1.elim fun hR h1 => h1.elim fun hR1 h1 => ?_
  refine hev.2.1.elim fun _ h2 => h2.elim fun _ h2 => h2.elim fun _ h2 => h2.elim fun _ h2 => ?_
  have hpole := hev.2.2.1.2.2.1
  have hgp := hev.2.2.2.1
  have hx := hev.2.2.2.2.1
  have hat := hev.2.2.2.2.2
  obtain ⟨_, _, _, _, hat⟩ := hat
  have hY := one_le_cutLog offsets d
  have hAT := doublingA_le_T hd0 hd
  refine ⟨hd0, hd, fun i θ0 hθ0 => ?_⟩
  let t : Ici (filledDoublingA d) := ⟨filledDoublingT d + offsets.shift d i, (full_centre_far hd0 hd (hx i)).1⟩
  refine (h1 i t rfl).elim fun hfull h1 => ?_
  refine (h2.1 i t rfl).elim fun _ h2 => ?_
  have h2 := h2 θ0 hθ0
  refine ⟨fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1, ?_, fun f k hk1 hk2 =>
    ((hat t θ0 hfull (by change filledDoublingT d + offsets.shift d i + 11 ≤ _; linarith [(abs_le.mp (hx i)).2]) f k hk1 hk2).2.2.2).mono
      (rate_mono hBh (by omega) hY (norm_nonneg f) (norm_nonneg f) (one_mul _).ge)⟩
  refine
    { linear := fullLift_linear hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1
      homogeneous := fun f => ⟨fun s θ hs hout =>
          fullBoundaryLiftValue_homogeneous hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f ⟨s, hs.le⟩ θ hs hout,
        fun θ _ => (h1 θ0 f).1 θ⟩
      regular := fun f _ hp hout => fullBoundaryLiftValue_regularAt hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f hp hout
      periodic := fun f => fullBoundaryLiftValue_periodic hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
      height := fun f => ?_
      at_full_centres := fun f j hij θ1 hθ1 => ?_
      at_half_centres := fun f j θ1 hθ1 => ?_
      own_traces := fun f => ?_
      full_traces := fun f j hij θ1 hθ1 => ((h2 f).1 j hij θ1 hθ1).traces
        (rate_mono_radius hB2 (by omega) hY hR.le (norm_nonneg f) (norm_nonneg f) (one_mul _).ge)
      half_traces := fun f j θ1 hθ1 => ((h2 f).2 j θ1 hθ1).traces
        (rate_mono_radius hB2 (by omega) hY hR.le (norm_nonneg f) (norm_nonneg f) (one_mul _).ge) }
  · refine (h1 θ0 f).2.1.elim fun κ h => ⟨κ, h.1, h.2.1, ?_, ?_⟩
    · exact rate_mono_inverse hB1' le_rfl (by omega) hY h.2.2.1
    · exact h.2.2.2.mono (rate_mono hB1' (by omega) hY (norm_nonneg f) (norm_nonneg f) (one_mul _).ge)
  · refine ((h1 θ0 f).2.2 (filledDoublingT d + offsets.shift d j) θ1 (by linarith [(abs_le.mp (hx j)).2])
      (fun m => hgp.1 i j hij θ0 θ1 hθ0 hθ1 _ m)).mono ?_
    have h := rate_mono (m := n1) hB1 (by omega : n1 ≤ n1 + 44 + nh) hY (norm_nonneg f) (norm_nonneg f) (one_mul _).ge
    exact (le_of_eq (by unfold cutLog; ring)).trans h
  · refine ((h1 θ0 f).2.2 (filledDoublingA d) θ1 (by linarith) (fun m => (hgp.2.2 i _).2)).mono ?_
    have h := rate_mono (m := n1) hB1 (by omega : n1 ≤ n1 + 44 + nh) hY (norm_nonneg f) (norm_nonneg f) (one_mul _).ge
    exact (le_of_eq (by unfold cutLog; ring)).trans h
  · have htT : t.val ≤ filledDoublingT d + 1 := by
      change filledDoublingT d + offsets.shift d i ≤ _; linarith [(abs_le.mp (hx i)).2]
    refine FullCutTraces.mono (fullBoundaryLiftValue_own_conormal (L := 1) hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 hfull htT f)
      (((h4.2 hd0 hd t.property htT hR hR1 (by rwa [abs_of_pos hd0]) (norm_nonneg f)).2).trans ?_)
    exact rate_mono_radius hB3 (by omega) hY hR.le (norm_nonneg f) (norm_nonneg f) (one_mul _).ge


/-- At a half centre the conformal scale is less than one. -/
theorem stripRadius_boundary {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (k : ℕ) :
    stripRadius d (filledDoublingA d) k = Real.exp (-(5 * k)) := by
  have h := (boundary_scale_bounds hd0 hd ⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ rfl).2
  have h1 : centreScale d (filledDoublingA d) = 1 := max_eq_left (h.trans (by norm_num))
  unfold stripRadius
  rw [h1, Real.log_one, zero_add]

theorem one_le_halfExtensionConstant : 1 ≤ halfNeumannC2ExtensionConstant := by
  unfold halfNeumannC2ExtensionConstant
  have := Real.pi_pos
  nlinarith [sq_nonneg Real.pi]

theorem half_lift_constants (B1 B2 B3 B4 : ℝ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ |120 * B1| * K ≤ B ∧ |B1| * K ≤ B ∧ |B2| * K ≤ B ∧ |B3| * K ≤ B ∧ |B4| * 1 ≤ B := by
  have p1 : 0 ≤ |B1| * K := by positivity
  have p2 : 0 ≤ |B2| * K := by positivity
  have p3 : 0 ≤ |B3| * K := by positivity
  have p4 := abs_nonneg B4
  refine ⟨120 * (|B1| * K) + |B2| * K + |B3| * K + |B4|, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 120)]; linarith
  all_goals linarith

/-- Half cut to full cuts; for `γ = 0` there are no full cuts and no interface for their angles is needed. -/
theorem half_to_full_traces (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius offsets d) (hR1 : articleDoublingCutRadius offsets d ≤ 1),
      ∀ (j : Fin β) (t : Ici (filledDoublingA d)) (hcentre : t.val = filledDoublingA d) (θ0 : ℝ),
        (θ0 : AddCircle (2 * Real.pi)) = halfAngles.angle d j → ∀ f : CircleMeanZeroC2Jet α,
        ∀ (i : Fin γ) (θ1 : ℝ), (θ1 : AddCircle (2 * Real.pi)) = fullAngle d i →
          FullCutTraceBound α d (filledDoublingT d + offsets.shift d i) θ1 (articleDoublingCutRadius offsets d)
            (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
            (B * articleDoublingCutRadius offsets d *
              (1 + |Real.log (articleDoublingCutRadius offsets d)|) ^ 44 * ‖f‖) := by
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · refine ⟨0, le_rfl, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), offsets.waistScale_pos,
      exact_doubling_cut_radius_eventually_lt offsets one_pos] with d hd hτ hR1
    exact ⟨hd.1, hd.2.le, realizationArticleCutRadius_pos hτ,
      by linarith [realizationArticleCutRadius_pos hτ], fun _ _ _ _ _ _ i => absurd i.pos (by omega)⟩
  · refine (hA hγ).elim fun A hAe => ?_
    subst hAe
    refine (doubling_lift_other_cut_traces offsets A halfAngles.angle hα hα1 hδ hδ1).elim fun B h => ⟨B, h.1, ?_⟩
    refine h.2.mono fun d h => ?_
    exact h.elim fun hd0 h => h.elim fun hd h => h.elim fun hR h => h.elim fun hR1 h => ⟨hd0, hd, hR, hR1, h.2⟩

/-- The distance `g` between the centres, including the case `γ = 0`. -/
theorem exists_centreGap (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), CentreGap offsets fullAngle halfAngles g d := by
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · have h2 := exact_doubling_half_centres_eventually_uniformly_angle_separated halfAngles
    obtain ⟨g, hg, h2⟩ := h2
    refine ⟨min 1 g, lt_min one_pos hg, min_le_left _ _, h2.mono fun d h2 => ⟨fun i => absurd i.pos (by omega),
      fun i j hij θ0 θ1 e0 e1 s m => angle_gap_images ?_ m, fun i => absurd i.pos (by omega)⟩⟩
    rw [e0, e1]; exact (min_le_right _ _).trans (h2 j i hij.symm)
  · refine (hA hγ).elim fun A hAe => ?_
    subst hAe
    exact doubling_centre_gap offsets A halfAngles

set_option maxHeartbeats 1000000 in
/-- **The lifts from the half cuts of the doubling, with the height norm for every admissible number `k` of excluded strips**:
`Bₛ Y^{nₛ} ≤ e^{5k} ≤ Eₛ Y^{eₛ}`, `Y = 1 + |log R|`; the radius `λ · stripRadius` is the same for all lifts. -/
theorem doubling_half_lifts_at (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg0 : 0 < g) (hg : g ≤ 1) (hgap : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), CentreGap offsets fullAngle halfAngles g d) :
    ∃ (Bs : ℝ) (ns : ℕ), 1 ≤ Bs ∧ ∀ {Es : ℝ}, 1 ≤ Es → ∀ es : ℕ, ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      ∀ (i : Fin β) (θ0 : ℝ), (θ0 : AddCircle (2 * Real.pi)) = halfAngles.angle d i →
        ∃ E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ,
          HalfCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i θ0 E ∧
          ∀ f (k : ℕ), Bs * cutLog offsets d ^ ns ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ Es * cutLog offsets d ^ es →
            LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d (filledDoublingA d))
              (articleDoublingCutRadius offsets d) (filledDoublingScale d (filledDoublingA d) * stripRadius d (filledDoublingA d) k)
              (filledDoublingT d + 12) (E f) (B * cutLog offsets d ^ n * ‖f‖) := by
  have hat := doubling_halfLift_height_norm_at offsets hα hα1 (L := 12) hδ hδ1 (by norm_num) (κ0 := g / 4) (by linarith)
  obtain ⟨Bs, ns, hBs, hat⟩ := hat
  refine ⟨Bs, ns, hBs, fun {Es} hEs es => ?_⟩
  have hat := hat hEs es
  obtain ⟨Bh, nh, hat⟩ := hat
  have hBh0 := abs_nonneg Bh
  refine (doubling_halfLift_height_norm offsets hα hα1 (L := 12) hδ hδ1 (by norm_num) hg0 hg).elim fun B1 h1 =>
    h1.elim fun n1 h1 => ?_
  refine (half_to_full_traces offsets fullAngle halfAngles hA hα hα1 hδ hδ1).elim fun B2 h2 => ?_
  refine (half_to_half_small_d offsets halfAngles).elim fun _ h3 => h3.elim fun C h3 => ?_
  refine (half_own_trace_rate (L := 1) hα hδ hδ1 h3.2.1).elim fun B3 h4 => ?_
  refine (doubling_half_to_half_traces offsets halfAngles hα hα1 hδ hδ1).elim fun B4 h5 => ?_
  refine (half_lift_constants B1 B2 B3 B4 one_le_halfExtensionConstant).elim fun B hB => ?_
  have hext : ∀ f : HalfMeanZeroC2Jet α, ‖halfMeanZeroC2ExtensionCLM α f‖ ≤ halfNeumannC2ExtensionConstant * ‖f‖ :=
    fun f => norm_halfMeanZeroC2_even_extension_le f
  have hBhK : 0 ≤ |Bh| * halfNeumannC2ExtensionConstant := mul_nonneg hBh0 (zero_le_one.trans one_le_halfExtensionConstant)
  have hBh : |Bh| * halfNeumannC2ExtensionConstant ≤ B + |Bh| * halfNeumannC2ExtensionConstant := le_add_of_nonneg_left hB.1
  have hB1 := hB.2.1.trans (le_add_of_nonneg_right hBhK)
  have hB1' := hB.2.2.1.trans (le_add_of_nonneg_right hBhK)
  have hB2 := hB.2.2.2.1.trans (le_add_of_nonneg_right hBhK)
  have hB3 := hB.2.2.2.2.1.trans (le_add_of_nonneg_right hBhK)
  have hB4 := hB.2.2.2.2.2.trans (le_add_of_nonneg_right hBhK)
  refine ⟨B + |Bh| * halfNeumannC2ExtensionConstant, n1 + 44 + nh, add_nonneg hB.1 hBhK, ?_⟩
  refine (h1.and (h2.2.and (h3.2.2.and (hgap.and ((exact_doubling_centres_eventually_unit_bounded offsets).and
    (h5.2.and hat)))))).mono fun d hev => ?_
  refine hev.1.elim fun hd0 h1 => h1.elim fun hd h1 => h1.elim fun hR h1 => h1.elim fun hR1 h1 => ?_
  refine hev.2.1.elim fun _ h2 => h2.elim fun _ h2 => h2.elim fun _ h2 => h2.elim fun _ h2 => ?_
  have hpole := hev.2.2.1.2.2.1
  have hgp := hev.2.2.2.1
  have hx := hev.2.2.2.2.1
  have hhh := hev.2.2.2.2.2.1 hd0 hd hR hR1
  have hat := hev.2.2.2.2.2.2
  obtain ⟨_, _, _, _, hat⟩ := hat
  have hY := one_le_cutLog offsets d
  have hAT := doublingA_le_T hd0 hd
  refine ⟨hd0, hd, fun i θ0 hθ0 => ?_⟩
  let t : Ici (filledDoublingA d) := ⟨filledDoublingA d, le_refl (filledDoublingA d)⟩
  have h1 := h1 t θ0 rfl
  have h2 := h2 i t rfl θ0 hθ0
  have hhh := hhh t rfl i
  refine ⟨halfDataLiftValue hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1, ?_, fun f k hk1 hk2 => ?_⟩
  rotate_left
  · rw [stripRadius_boundary hd0 hd]
    exact ((hat t θ0 rfl (halfMeanZeroC2ExtensionCLM α f) k hk1 hk2).2.2.2).mono
      (rate_mono hBh (by omega) hY (norm_nonneg _) (norm_nonneg f) (hext f))
  refine
    { linear := halfLift_linear hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1
      homogeneous := fun f => ⟨fun s θ hs hout =>
          halfDataLiftValue_homogeneous hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 f ⟨s, hs.le⟩ θ hs hout,
        fun θ hout => halfDataLiftValue_neumann hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 rfl f θ hout⟩
      regular := fun f _ hp hout => halfDataLiftValue_regularAt hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 f hp hout
      periodic := fun f => halfDataLiftValue_periodic hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 f
      height := fun f => ?_
      at_full_centres := fun f j θ1 hθ1 => ?_
      at_half_centres := fun f j hij θ1 hθ1 => ?_
      own_traces := fun f => ?_
      full_traces := fun f j θ1 hθ1 => (h2 (halfMeanZeroC2ExtensionCLM α f) j θ1 hθ1).traces
        (rate_mono_radius hB2 (by omega) hY hR.le (norm_nonneg _) (norm_nonneg f) (hext f))
      half_traces := fun f j hij θ1 hθ1 => (hhh j hij θ0 θ1 hθ0 hθ1 f).mono
        (rate_mono_radius hB4 (by omega) hY hR.le (norm_nonneg f) (norm_nonneg f) (one_mul _).ge) }
  · refine (h1 (halfMeanZeroC2ExtensionCLM α f)).1.elim fun κ h => ⟨κ, h.1, h.2.1, ?_, ?_⟩
    · exact rate_mono_inverse hB1' one_le_halfExtensionConstant (by omega) hY h.2.2.1
    · exact h.2.2.2.mono (rate_mono hB1' (by omega) hY (norm_nonneg _) (norm_nonneg f) (hext f))
  · refine ((h1 (halfMeanZeroC2ExtensionCLM α f)).2 (filledDoublingT d + offsets.shift d j) θ1
      (by linarith [(abs_le.mp (hx j)).2]) (fun m => (hgp.2.2 j _).1)).mono ?_
    have h := rate_mono (m := n1) hB1 (by omega : n1 ≤ n1 + 44 + nh) hY (norm_nonneg _) (norm_nonneg f) (hext f)
    exact (le_of_eq (by unfold cutLog; ring)).trans h
  · refine ((h1 (halfMeanZeroC2ExtensionCLM α f)).2 (filledDoublingA d) θ1 (by linarith)
      (fun m => hgp.2.1 i j hij θ0 θ1 hθ0 hθ1 _ m)).mono ?_
    have h := rate_mono (m := n1) hB1 (by omega : n1 ≤ n1 + 44 + nh) hY (norm_nonneg _) (norm_nonneg f) (hext f)
    exact (le_of_eq (by unfold cutLog; ring)).trans h
  · have htT : t.val ≤ filledDoublingT d + 1 := by change filledDoublingA d ≤ _; linarith
    refine HalfCutTraces.mono (halfDataLiftValue_own_conormal (L := 1) hd0 hd t θ0 rfl hR hR1 hα hα1 hδ hδ1 htT f)
      (((h4.2 hd0 hd t.property htT hR hR1 (by rwa [abs_of_pos hd0]) (norm_nonneg _)).1).trans ?_)
    exact rate_mono_radius hB3 (by omega) hY hR.le (norm_nonneg _) (norm_nonneg f) (hext f)


end


end Steklov.Realization.Analytic
