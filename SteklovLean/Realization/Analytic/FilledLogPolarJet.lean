module

public import SteklovLean.Realization.Analytic.FilledFirstAngularC2Jet
public import SteklovLean.Realization.Analytic.FilledFlatStripSchauder
public import SteklovLean.Realization.Analytic.FilledPoissonCompatibleJet
public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! Log-polar coordinates around a cut, for lem:lift. A `C^{2,α}` function `w` on the closed disk of
radius `e^{-a}`, `a ≥ 0`, becomes the jet of `w(e^{-x} cos φ, e^{-x} sin φ)` on `{x ≥ a} × S¹`, and
`∂ₓ² + ∂_φ²` becomes `r² Δ`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d26200ef_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `e^{-x}` on `{x ≥ a}`, `a ≥ 0`. -/
def logPolarRadiusSource {a : ℝ} (ha : 0 ≤ a) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : Source (Ici a) α :=
  boundedLipschitzHolderSource hα1 ⟨fun x => Real.exp (-x.val), by fun_prop⟩ 1 1
    (fun x => by
      change |Real.exp (-x.val)| ≤ 1
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [show a ≤ x.val from x.property])
    zero_le_one (fun x y => by
      change |Real.exp (-x.val) - Real.exp (-y.val)| ≤ 1 * dist x y
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (0 : ℝ))
        (f := fun s : ℝ => Real.exp (-s)) (f' := fun s => -Real.exp (-s)) (C := 1)
        (fun s _ => by
          simpa using ((hasDerivAt_id s).neg.exp).hasDerivWithinAt)
        (fun s hs => by
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          linarith [show (0 : ℝ) ≤ s from hs])
        (convex_Ici 0) (show y.val ∈ Ici (0 : ℝ) from ha.trans y.property)
        (show x.val ∈ Ici (0 : ℝ) from ha.trans x.property)
      simpa only [Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq] using h)

/-- `e^{-x} cos φ`. -/
def logPolarX {a : ℝ} (ha : 0 ≤ a) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : FilledCylinderSource a α :=
  filledFirstAngularProductSource hα1 false (logPolarRadiusSource ha hα1)

/-- `e^{-x} sin φ`. -/
def logPolarY {a : ℝ} (ha : 0 ≤ a) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : FilledCylinderSource a α :=
  filledFirstAngularProductSource hα1 true (logPolarRadiusSource ha hα1)

theorem logPolarX_real {a : ℝ} (ha : 0 ≤ a) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Ici a) (φ : ℝ) :
    values (logPolarX ha hα1) (x, (φ : AddCircle (2 * Real.pi))) =
      Real.exp (-x.val) * Real.cos φ := by
  change Real.exp (-x.val) * circleCosine (2 * Real.pi) 1 (φ : AddCircle (2 * Real.pi)) = _
  rw [circleFirstCosine_real]

theorem logPolarY_real {a : ℝ} (ha : 0 ≤ a) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (x : Ici a) (φ : ℝ) :
    values (logPolarY ha hα1) (x, (φ : AddCircle (2 * Real.pi))) =
      Real.exp (-x.val) * Real.sin φ := by
  change Real.exp (-x.val) * circleSine (2 * Real.pi) 1 (φ : AddCircle (2 * Real.pi)) = _
  rw [circleFirstSine_real]

/-- The closed disk of radius `e^{-a}` in the plane with the maximum metric. -/
def logPolarDisk (a : ℝ) : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 ≤ Real.exp (-a) ^ 2}

/-- `(x, φ) ↦ (e^{-x} cos φ, e^{-x} sin φ)`. -/
def logPolarMap {a : ℝ} (ha : 0 ≤ a) : C(FilledCylinder a, logPolarDisk a) where
  toFun p := ⟨(values (logPolarX (α := 1) ha le_rfl) p, values (logPolarY (α := 1) ha le_rfl) p), by
    obtain ⟨x, θ⟩ := p
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hx := logPolarX_real (α := 1) ha le_rfl x φ
    have hy := logPolarY_real (α := 1) ha le_rfl x φ
    change values _ (x, (φ : AddCircle (2 * Real.pi))) ^ 2 +
      values _ (x, (φ : AddCircle (2 * Real.pi))) ^ 2 ≤ _
    rw [hx, hy]
    have h : Real.exp (-x.val) ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (by linarith [show a ≤ x.val from x.property])
    calc _ = Real.exp (-x.val) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = Real.exp (-x.val) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h 2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (values _).continuous.prodMk (values _).continuous

theorem logPolarMap_real {a : ℝ} (ha : 0 ≤ a) (x : Ici a) (φ : ℝ) :
    (logPolarMap ha (x, (φ : AddCircle (2 * Real.pi)))).val =
      (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) :=
  Prod.ext (logPolarX_real ha le_rfl x φ) (logPolarY_real ha le_rfl x φ)

theorem logPolarMap_lipschitz {a : ℝ} (ha : 0 ≤ a) : LipschitzWith 6 (logPolarMap ha) := by
  have hr : ‖logPolarRadiusSource (α := 1) ha le_rfl‖ ≤ 2 :=
    (norm_boundedLipschitzHolderSource_le _ _ 1 1 zero_le_one _ zero_le_one _).trans (by norm_num)
  have key (sine : Bool) (p q : FilledCylinder a) :
      |values (filledFirstAngularProductSource (α := 1) le_rfl sine (logPolarRadiusSource ha le_rfl)) p -
        values (filledFirstAngularProductSource (α := 1) le_rfl sine
          (logPolarRadiusSource ha le_rfl)) q| ≤ 6 * dist p q := by
    have h := values_holder_bound (filledFirstAngularProductSource (α := 1) le_rfl sine
      (logPolarRadiusSource ha le_rfl)) p q
    have hn := norm_filledFirstAngularProductSource_le (α := 1) le_rfl sine
      (logPolarRadiusSource ha le_rfl)
    simp only [NNReal.coe_one, Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hn.trans (by linarith)) dist_nonneg)
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Subtype.dist_eq, Prod.dist_eq]
  exact max_le (key false p q) (key true p q)

/-- A `C^{2,α}` function on the closed disk of radius `e^{-a}`: `f 0, …, f 5` are
`w, w₁, w₂, w₁₁, w₁₂, w₂₂`. -/
structure LogPolarDiskJet (a : ℝ) (α : ℝ≥0) where
  f : Fin 6 → ℝ × ℝ → ℝ
  source : Fin 6 → Source (logPolarDisk a) α
  source_values : ∀ i z, values (source i) z = f i z.val
  hasFDerivAt_zero : ∀ z ∈ logPolarDisk a, HasFDerivAt (f 0)
    (f 1 z • ContinuousLinearMap.fst ℝ ℝ ℝ + f 2 z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  hasFDerivAt_one : ∀ z ∈ logPolarDisk a, HasFDerivAt (f 1)
    (f 3 z • ContinuousLinearMap.fst ℝ ℝ ℝ + f 4 z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  hasFDerivAt_two : ∀ z ∈ logPolarDisk a, HasFDerivAt (f 2)
    (f 4 z • ContinuousLinearMap.fst ℝ ℝ ℝ + f 5 z • ContinuousLinearMap.snd ℝ ℝ ℝ) z

namespace LogPolarDiskJet
variable {a : ℝ} {α : ℝ≥0} (w : LogPolarDiskJet a α) (ha : 0 ≤ a) (hα1 : (α : ℝ) ≤ 1)

/-- `f i` in log-polar coordinates. -/
def pull (i : Fin 6) : FilledCylinderSource a α :=
  lipschitzSourcePullback (logPolarMap ha) (logPolarMap_lipschitz ha) (w.source i)

theorem pull_real (i : Fin 6) (x : Ici a) (φ : ℝ) :
    values (w.pull ha i) (x, (φ : AddCircle (2 * Real.pi))) =
      w.f i (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) := by
  rw [pull, lipschitzSourcePullback_values, w.source_values, logPolarMap_real]

/-- The six derivatives of `w(e^{-x} cos φ, e^{-x} sin φ)`. -/
def coordinates : FilledC2HolderAmbient a α :=
  let X := logPolarX ha hα1
  let Y := logPolarY ha hα1
  let G := w.pull ha
  let XX := sourceProduct X X
  let XY := sourceProduct X Y
  let YY := sourceProduct Y Y
  ![G 0,
    -(sourceProduct X (G 1) + sourceProduct Y (G 2)),
    sourceProduct X (G 2) - sourceProduct Y (G 1),
    sourceProduct XX (G 3) + (2 : ℝ) • sourceProduct XY (G 4) + sourceProduct YY (G 5) +
      (sourceProduct X (G 1) + sourceProduct Y (G 2)),
    sourceProduct Y (G 1) - sourceProduct X (G 2) + sourceProduct XY (G 3) - sourceProduct XX (G 4) +
      sourceProduct YY (G 4) - sourceProduct XY (G 5),
    sourceProduct YY (G 3) - (2 : ℝ) • sourceProduct XY (G 4) + sourceProduct XX (G 5) -
      (sourceProduct X (G 1) + sourceProduct Y (G 2))]

include ha in
theorem polar_mem {x : ℝ} (hx : a ≤ x) (φ : ℝ) :
    (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ) ∈ logPolarDisk a := by
  have h := (logPolarMap ha ((⟨x, hx⟩ : Ici a), (φ : AddCircle (2 * Real.pi)))).property
  rwa [logPolarMap_real] at h

theorem hasDerivAt_radial {g g₁ g₂ : ℝ × ℝ → ℝ} {x φ : ℝ}
    (h : HasFDerivAt g (g₁ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      g₂ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ)) :
    HasDerivAt (fun s => g (Real.exp (-s) * Real.cos φ, Real.exp (-s) * Real.sin φ))
      (-(Real.exp (-x) * Real.cos φ * g₁ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ) +
        Real.exp (-x) * Real.sin φ * g₂ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ))) x := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have hc := h.comp_hasDerivAt x ((he.mul_const (Real.cos φ)).prodMk (he.mul_const (Real.sin φ)))
  refine hc.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

theorem hasDerivAt_angular {g g₁ g₂ : ℝ × ℝ → ℝ} {x φ : ℝ}
    (h : HasFDerivAt g (g₁ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      g₂ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ)) :
    HasDerivAt (fun s => g (Real.exp (-x) * Real.cos s, Real.exp (-x) * Real.sin s))
      (Real.exp (-x) * Real.cos φ * g₂ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ) -
        Real.exp (-x) * Real.sin φ * g₁ (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ)) φ := by
  have hc := h.comp_hasDerivAt φ (((Real.hasDerivAt_cos φ).const_mul (Real.exp (-x))).prodMk
    ((Real.hasDerivAt_sin φ).const_mul (Real.exp (-x))))
  refine hc.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The values of the six coordinates at a real angle. -/
theorem coordinates_real (x : Ici a) (φ : ℝ) :
    let r := Real.exp (-x.val)
    let z : ℝ × ℝ := (r * Real.cos φ, r * Real.sin φ)
    let p : FilledCylinder a := (x, (φ : AddCircle (2 * Real.pi)))
    values (w.coordinates ha hα1 0) p = w.f 0 z ∧
    values (w.coordinates ha hα1 1) p = -(z.1 * w.f 1 z + z.2 * w.f 2 z) ∧
    values (w.coordinates ha hα1 2) p = z.1 * w.f 2 z - z.2 * w.f 1 z ∧
    values (w.coordinates ha hα1 3) p = z.1 * z.1 * w.f 3 z + 2 * (z.1 * z.2 * w.f 4 z) +
      z.2 * z.2 * w.f 5 z + (z.1 * w.f 1 z + z.2 * w.f 2 z) ∧
    values (w.coordinates ha hα1 4) p = z.2 * w.f 1 z - z.1 * w.f 2 z + z.1 * z.2 * w.f 3 z -
      z.1 * z.1 * w.f 4 z + z.2 * z.2 * w.f 4 z - z.1 * z.2 * w.f 5 z ∧
    values (w.coordinates ha hα1 5) p = z.2 * z.2 * w.f 3 z - 2 * (z.1 * z.2 * w.f 4 z) +
      z.1 * z.1 * w.f 5 z - (z.1 * w.f 1 z + z.2 * w.f 2 z) := by
  intro r z p
  have hX : values (logPolarX ha hα1) p = z.1 := logPolarX_real ha hα1 x φ
  have hY : values (logPolarY ha hα1) p = z.2 := logPolarY_real ha hα1 x φ
  have hG : ∀ i, values (w.pull ha i) p = w.f i z := fun i => w.pull_real ha i x φ
  refine ⟨hG 0, ?_, ?_, ?_, ?_, ?_⟩
  · change -(values (logPolarX ha hα1) p * values (w.pull ha 1) p +
      values (logPolarY ha hα1) p * values (w.pull ha 2) p) = _
    rw [hX, hY, hG, hG]
  · change values (logPolarX ha hα1) p * values (w.pull ha 2) p -
      values (logPolarY ha hα1) p * values (w.pull ha 1) p = _
    rw [hX, hY, hG, hG]
  · change values (logPolarX ha hα1) p * values (logPolarX ha hα1) p * values (w.pull ha 3) p +
      2 * (values (logPolarX ha hα1) p * values (logPolarY ha hα1) p * values (w.pull ha 4) p) +
      values (logPolarY ha hα1) p * values (logPolarY ha hα1) p * values (w.pull ha 5) p +
      (values (logPolarX ha hα1) p * values (w.pull ha 1) p +
        values (logPolarY ha hα1) p * values (w.pull ha 2) p) = _
    simp only [hX, hY, hG]
  · change values (logPolarY ha hα1) p * values (w.pull ha 1) p -
      values (logPolarX ha hα1) p * values (w.pull ha 2) p +
      values (logPolarX ha hα1) p * values (logPolarY ha hα1) p * values (w.pull ha 3) p -
      values (logPolarX ha hα1) p * values (logPolarX ha hα1) p * values (w.pull ha 4) p +
      values (logPolarY ha hα1) p * values (logPolarY ha hα1) p * values (w.pull ha 4) p -
      values (logPolarX ha hα1) p * values (logPolarY ha hα1) p * values (w.pull ha 5) p = _
    simp only [hX, hY, hG]
  · change values (logPolarY ha hα1) p * values (logPolarY ha hα1) p * values (w.pull ha 3) p -
      2 * (values (logPolarX ha hα1) p * values (logPolarY ha hα1) p * values (w.pull ha 4) p) +
      values (logPolarX ha hα1) p * values (logPolarX ha hα1) p * values (w.pull ha 5) p -
      (values (logPolarX ha hα1) p * values (w.pull ha 1) p +
        values (logPolarY ha hα1) p * values (w.pull ha 2) p) = _
    simp only [hX, hY, hG]

theorem coordinates_mem : w.coordinates ha hα1 ∈ filledC2JetSubmodule a α := by
  have hrad (i j : Fin 6) (F G : ℝ → ℝ → ℝ)
      (hF : ∀ (x : Ici a) (φ : ℝ), values (w.coordinates ha hα1 i)
        (x, (φ : AddCircle (2 * Real.pi))) = F x.val φ)
      (hG : ∀ (x : Ici a) (φ : ℝ), values (w.coordinates ha hα1 j)
        (x, (φ : AddCircle (2 * Real.pi))) = G x.val φ)
      (hd : ∀ x φ, a ≤ x → HasDerivAt (fun s => F s φ) (G x φ) x) :
      (w.coordinates ha hα1 i, w.coordinates ha hα1 j) ∈ filledRadialCompatibleSubmodule a α := by
    apply filledRadialCompatible_of_interior_hasDerivAt
    intro t ht θ
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change HasDerivAt (fun s => values (w.coordinates ha hα1 i)
      (halfLineRetraction a s, (φ : AddCircle (2 * Real.pi))))
      (values (w.coordinates ha hα1 j) ((⟨t, ht.le⟩ : Ici a), (φ : AddCircle (2 * Real.pi)))) t
    rw [hG]
    refine (hd t φ ht.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hF, halfLineRetraction_eq (le_of_lt hs)]
  have hang (i j : Fin 6) (F G : ℝ → ℝ → ℝ)
      (hF : ∀ (x : Ici a) (φ : ℝ), values (w.coordinates ha hα1 i)
        (x, (φ : AddCircle (2 * Real.pi))) = F x.val φ)
      (hG : ∀ (x : Ici a) (φ : ℝ), values (w.coordinates ha hα1 j)
        (x, (φ : AddCircle (2 * Real.pi))) = G x.val φ)
      (hd : ∀ x φ, a ≤ x → HasDerivAt (fun s => F x s) (G x φ) φ) :
      (w.coordinates ha hα1 i, w.coordinates ha hα1 j) ∈ filledAngularCompatibleSubmodule a α := by
    apply filledAngularCompatible_of_hasDerivAt
    intro t φ
    rw [hG]
    simp only [hF]
    exact hd t.val φ t.property
  have hz1 (x φ : ℝ) : HasDerivAt (fun s => Real.exp (-s) * Real.cos φ)
      (-(Real.exp (-x) * Real.cos φ)) x := by
    have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    simpa using h.mul_const (Real.cos φ)
  have hz2 (x φ : ℝ) : HasDerivAt (fun s => Real.exp (-s) * Real.sin φ)
      (-(Real.exp (-x) * Real.sin φ)) x := by
    have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    simpa using h.mul_const (Real.sin φ)
  have hy1 (x φ : ℝ) : HasDerivAt (fun s => Real.exp (-x) * Real.cos s)
      (-(Real.exp (-x) * Real.sin φ)) φ := by
    simpa using (Real.hasDerivAt_cos φ).const_mul (Real.exp (-x))
  have hy2 (x φ : ℝ) : HasDerivAt (fun s => Real.exp (-x) * Real.sin s)
      (Real.exp (-x) * Real.cos φ) φ := (Real.hasDerivAt_sin φ).const_mul (Real.exp (-x))
  have hc := w.coordinates_real ha hα1
  let z : ℝ → ℝ → ℝ × ℝ := fun x φ => (Real.exp (-x) * Real.cos φ, Real.exp (-x) * Real.sin φ)
  let F1 : ℝ → ℝ → ℝ := fun x φ => -((z x φ).1 * w.f 1 (z x φ) + (z x φ).2 * w.f 2 (z x φ))
  let F2 : ℝ → ℝ → ℝ := fun x φ => (z x φ).1 * w.f 2 (z x φ) - (z x φ).2 * w.f 1 (z x φ)
  let F3 : ℝ → ℝ → ℝ := fun x φ => (z x φ).1 * (z x φ).1 * w.f 3 (z x φ) +
    2 * ((z x φ).1 * (z x φ).2 * w.f 4 (z x φ)) + (z x φ).2 * (z x φ).2 * w.f 5 (z x φ) +
    ((z x φ).1 * w.f 1 (z x φ) + (z x φ).2 * w.f 2 (z x φ))
  let F4 : ℝ → ℝ → ℝ := fun x φ => (z x φ).2 * w.f 1 (z x φ) - (z x φ).1 * w.f 2 (z x φ) +
    (z x φ).1 * (z x φ).2 * w.f 3 (z x φ) - (z x φ).1 * (z x φ).1 * w.f 4 (z x φ) +
    (z x φ).2 * (z x φ).2 * w.f 4 (z x φ) - (z x φ).1 * (z x φ).2 * w.f 5 (z x φ)
  let F5 : ℝ → ℝ → ℝ := fun x φ => (z x φ).2 * (z x φ).2 * w.f 3 (z x φ) -
    2 * ((z x φ).1 * (z x φ).2 * w.f 4 (z x φ)) + (z x φ).1 * (z x φ).1 * w.f 5 (z x φ) -
    ((z x φ).1 * w.f 1 (z x φ) + (z x φ).2 * w.f 2 (z x φ))
  refine (mem_filledC2JetSubmodule_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hrad 0 1 _ _ (fun x φ => (hc x φ).1) (fun x φ => (hc x φ).2.1)
      fun x φ hx => hasDerivAt_radial (w.hasFDerivAt_zero _ (polar_mem ha hx φ))
  · refine hrad 1 3 F1 F3 (fun x φ => (hc x φ).2.1) (fun x φ => (hc x φ).2.2.2.1) fun x φ hx => ?_
    have h1 := hasDerivAt_radial (w.hasFDerivAt_one _ (polar_mem ha hx φ))
    have h2 := hasDerivAt_radial (w.hasFDerivAt_two _ (polar_mem ha hx φ))
    exact (((hz1 x φ).mul h1).add ((hz2 x φ).mul h2)).neg.congr_deriv (by simp only [F1, F2, F3, F4, F5, z]; ring)
  · refine hrad 2 4 F2 F4 (fun x φ => (hc x φ).2.2.1) (fun x φ => (hc x φ).2.2.2.2.1) fun x φ hx => ?_
    have h1 := hasDerivAt_radial (w.hasFDerivAt_one _ (polar_mem ha hx φ))
    have h2 := hasDerivAt_radial (w.hasFDerivAt_two _ (polar_mem ha hx φ))
    exact (((hz1 x φ).mul h2).sub ((hz2 x φ).mul h1)).congr_deriv (by simp only [F1, F2, F3, F4, F5, z]; ring)
  · exact hang 0 2 _ _ (fun x φ => (hc x φ).1) (fun x φ => (hc x φ).2.2.1)
      fun x φ hx => hasDerivAt_angular (w.hasFDerivAt_zero _ (polar_mem ha hx φ))
  · refine hang 1 4 F1 F4 (fun x φ => (hc x φ).2.1) (fun x φ => (hc x φ).2.2.2.2.1) fun x φ hx => ?_
    have h1 := hasDerivAt_angular (w.hasFDerivAt_one _ (polar_mem ha hx φ))
    have h2 := hasDerivAt_angular (w.hasFDerivAt_two _ (polar_mem ha hx φ))
    exact (((hy1 x φ).mul h1).add ((hy2 x φ).mul h2)).neg.congr_deriv (by simp only [F1, F2, F3, F4, F5, z]; ring)
  · refine hang 2 5 F2 F5 (fun x φ => (hc x φ).2.2.1) (fun x φ => (hc x φ).2.2.2.2.2) fun x φ hx => ?_
    have h1 := hasDerivAt_angular (w.hasFDerivAt_one _ (polar_mem ha hx φ))
    have h2 := hasDerivAt_angular (w.hasFDerivAt_two _ (polar_mem ha hx φ))
    exact (((hy1 x φ).mul h2).sub ((hy2 x φ).mul h1)).congr_deriv (by simp only [F1, F2, F3, F4, F5, z]; ring)

/-- `w` in log-polar coordinates as a `C^{2,α}` jet on `{x ≥ a} × S¹`. -/
def jet : FilledC2HolderJet a α := ⟨w.coordinates ha hα1, w.coordinates_mem ha hα1⟩

/-- `(∂ₓ² + ∂_φ²) w = r² Δw`. -/
theorem jet_flatSource_real (x : Ici a) (φ : ℝ) :
    values (filledJetFlatSource (w.jet ha hα1)) (x, (φ : AddCircle (2 * Real.pi))) =
      Real.exp (-x.val) ^ 2 *
        (w.f 3 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) +
          w.f 5 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ)) := by
  have h := w.coordinates_real ha hα1 x φ
  change values (w.coordinates ha hα1 3) _ + values (w.coordinates ha hα1 5) _ = _
  rw [h.2.2.2.1, h.2.2.2.2.2]
  linear_combination (Real.exp (-x.val) ^ 2 *
    (w.f 3 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) +
      w.f 5 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ))) *
    Real.sin_sq_add_cos_sq φ

end LogPolarDiskJet


end Steklov.Realization.Analytic
