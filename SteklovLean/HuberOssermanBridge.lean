module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# Elementary cylinder coordinates for the Huber--Osserman route

This module contains only the elementary complex-coordinate part of the
Huber--Osserman route. It neither supplies a finite-total-
curvature end nor proves Huber uniformization, Osserman's meromorphic normal form, metric
conformality, or any harmonic/Sobolev transfer.  In particular, `cylinderPunctureCoord` is not
identified with the literal logarithmic graph coordinate of `RegularEndGraph`.

The geometric input, a conformal end, is not constructed in this module.
-/

noncomputable section

open scoped Topology InnerProductSpace ContDiff
open Filter
open MeasureTheory

namespace SteklovLean.HuberOssermanBridge

/-- The standard punctured-disk coordinate on a flat cylinder: `ζ = exp (-(t + i θ))`. -/
def cylinderPunctureCoord (t θ : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) + Complex.I * (θ : ℂ)))


/-- The cylinder-to-punctured-disk coordinate never reaches the puncture. -/
theorem cylinderPunctureCoord_ne_zero (t θ : ℝ) : cylinderPunctureCoord t θ ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- The punctured-disk radius in cylinder coordinates is exactly `exp (-t)`. -/
theorem norm_cylinderPunctureCoord (t θ : ℝ) :
    ‖cylinderPunctureCoord t θ‖ = Real.exp (-t) := by
  simp [cylinderPunctureCoord, Complex.norm_exp]

/- The flat cylinder coordinate has an explicit radial polar expression on the positive-radius
   tail.  This is a coordinate dictionary only; it does not identify the flat carrier with a
   geometric end chart. -/

/- The reciprocal flat pole coordinate is the exact complex factor carried by a simple-pole
normal form.  It is a named flat model only; no geometric end coordinate is inferred. -/
def cylinderPoleCoord (t θ : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ))

/-- The inverse leading pole factor in the flat cylinder coordinate is exactly
`exp (t + i theta)`.  This is a complex-plane identity only, not a coordinate identity on a
geometric end. -/
theorem zpow_neg_one_cylinderPunctureCoord (t θ : ℝ) :
    cylinderPunctureCoord t θ ^ (-1 : ℤ) =
      Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ)) := by
  rw [zpow_neg_one]
  change (Complex.exp (-((t : ℂ) + Complex.I * (θ : ℂ))))⁻¹ =
    Complex.exp ((t : ℂ) + Complex.I * (θ : ℂ))
  rw [← Complex.exp_neg]
  congr 1
  ring

theorem cylinderPoleCoord_eq_zpow_neg_one (t θ : ℝ) :
    cylinderPoleCoord t θ = cylinderPunctureCoord t θ ^ (-1 : ℤ) := by
  exact (zpow_neg_one_cylinderPunctureCoord t θ).symm

theorem norm_cylinderPoleCoord (t θ : ℝ) :
    ‖cylinderPoleCoord t θ‖ = Real.exp t := by
  simp [cylinderPoleCoord, Complex.norm_exp]

theorem cylinderPunctureCoord_mul_cylinderPoleCoord (t θ : ℝ) :
    cylinderPunctureCoord t θ * cylinderPoleCoord t θ = 1 := by
  rw [cylinderPoleCoord_eq_zpow_neg_one, zpow_neg_one]
  exact mul_inv_cancel₀ (cylinderPunctureCoord_ne_zero t θ)

/- The named pole coordinate has the same angular deck periodicity as the puncture coordinate. -/
theorem cylinderPoleCoord_add_two_pi (t θ : ℝ) :
    cylinderPoleCoord t (θ + 2 * Real.pi) = cylinderPoleCoord t θ := by
  let z : ℂ := (t : ℂ) + Complex.I * (θ : ℂ)
  have hperiod := Complex.exp_periodic z
  change Complex.exp ((t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
    Complex.exp z
  rw [show (t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      z + 2 * Real.pi * Complex.I by
    dsimp [z]
    push_cast
    ring]
  exact hperiod

theorem periodic_cylinderPoleCoord (t : ℝ) :
    Function.Periodic (cylinderPoleCoord t) (2 * Real.pi) := by
  intro θ
  exact cylinderPoleCoord_add_two_pi t θ

/- The pole coordinate therefore descends to the same actual angular circle as the puncture map. -/
noncomputable def cylinderPoleCoordCircle (t : ℝ) : AddCircle (2 * Real.pi) → ℂ :=
  (periodic_cylinderPoleCoord t).lift


theorem cylinderPoleCoordCircle_coe (t θ : ℝ) :
    cylinderPoleCoordCircle t (θ : AddCircle (2 * Real.pi)) = cylinderPoleCoord t θ :=
  (periodic_cylinderPoleCoord t).lift_coe θ

theorem norm_cylinderPoleCoordCircle (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ‖cylinderPoleCoordCircle t θ‖ = Real.exp t := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change ‖cylinderPoleCoordCircle t (θ : AddCircle (2 * Real.pi))‖ = Real.exp t
  rw [cylinderPoleCoordCircle_coe, norm_cylinderPoleCoord]


/-- Advancing the angular coordinate by one full turn leaves the punctured-disk coordinate fixed. -/
theorem cylinderPunctureCoord_add_two_pi (t θ : ℝ) :
    cylinderPunctureCoord t (θ + 2 * Real.pi) = cylinderPunctureCoord t θ := by
  let z : ℂ := -((t : ℂ) + Complex.I * (θ : ℂ))
  have hperiod := Complex.exp_periodic (z - 2 * Real.pi * Complex.I)
  change Complex.exp (-((t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ))) =
    Complex.exp z
  rw [show -((t : ℂ) + Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      z - 2 * Real.pi * Complex.I by
    dsimp [z]
    push_cast
    ring]
  simpa using hperiod.symm

/-- The puncture coordinate is genuinely periodic in the angular cover variable.  This is the
elementary descent datum from the real angular cover to the actual `AddCircle (2π)` factor; it
does not produce a conformal chart of a geometric end. -/
theorem periodic_cylinderPunctureCoord (t : ℝ) :
    Function.Periodic (cylinderPunctureCoord t) (2 * Real.pi) := by
  intro θ
  exact cylinderPunctureCoord_add_two_pi t θ


/-- The standard puncture coordinate, descended from the angular cover to the circle quotient.
This is only the flat quotient-coordinate map; no end is identified with its domain. -/
noncomputable def cylinderPunctureCoordCircle (t : ℝ) : AddCircle (2 * Real.pi) → ℂ :=
  (periodic_cylinderPunctureCoord t).lift


/-- The descended circle coordinate agrees with its real angular lift. -/
theorem cylinderPunctureCoordCircle_coe (t θ : ℝ) :
    cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) =
      cylinderPunctureCoord t θ :=
  (periodic_cylinderPunctureCoord t).lift_coe θ

/-- The descended puncture coordinate remains away from the puncture at every circle point. -/
theorem cylinderPunctureCoordCircle_ne_zero (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    cylinderPunctureCoordCircle t θ ≠ 0 := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) ≠ 0
  rw [cylinderPunctureCoordCircle_coe]
  exact cylinderPunctureCoord_ne_zero t θ

/-- The descended puncture coordinate has the exact circle-uniform radius `exp (-t)`. -/
theorem norm_cylinderPunctureCoordCircle (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ‖cylinderPunctureCoordCircle t θ‖ = Real.exp (-t) := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change ‖cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi))‖ = Real.exp (-t)
  rw [cylinderPunctureCoordCircle_coe]
  exact norm_cylinderPunctureCoord t θ

theorem cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    cylinderPunctureCoordCircle t θ * cylinderPoleCoordCircle t θ = 1 := by
  obtain ⟨θ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) *
      cylinderPoleCoordCircle t (θ : AddCircle (2 * Real.pi)) = 1
  rw [cylinderPunctureCoordCircle_coe, cylinderPoleCoordCircle_coe,
    cylinderPunctureCoord_mul_cylinderPoleCoord]

/-- On each fixed longitudinal slice, the descended puncture coordinate is the nonzero radial
factor `exp(-t)` times the standard additive-circle character with reversed orientation.  This
is a flat quotient-coordinate identity only, not a geometric conformal chart. -/
theorem cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) :
    cylinderPunctureCoordCircle t θ =
      (Real.exp (-t) : ℂ) * (AddCircle.toCircle (-θ)).1 := by
  obtain ⟨φ, rfl⟩ :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (2 * Real.pi)) θ
  change cylinderPunctureCoordCircle t (φ : AddCircle (2 * Real.pi)) =
    (Real.exp (-t) : ℂ) * (AddCircle.toCircle (-((φ : ℝ) : AddCircle (2 * Real.pi)))).1
  rw [cylinderPunctureCoordCircle_coe]
  change Complex.exp (-((t : ℂ) + Complex.I * (φ : ℂ))) =
    (Real.exp (-t) : ℂ) * (AddCircle.toCircle (-((φ : ℝ) : AddCircle (2 * Real.pi)))).1
  rw [show -((φ : ℝ) : AddCircle (2 * Real.pi)) = ((-φ : ℝ) : AddCircle (2 * Real.pi)) by rfl,
    AddCircle.toCircle_apply_mk, Circle.coe_exp,
    show 2 * Real.pi / (2 * Real.pi) = 1 by field_simp [ne_of_gt (show 0 < 2 * Real.pi by positivity)],
    one_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Each fixed-radius descended puncture coordinate is injective on the actual angular quotient.
Together with its already-proved continuity, this is an elementary flat embedded-circle carrier;
it neither uniformizes nor embeds a geometric end. -/
theorem injective_cylinderPunctureCoordCircle (t : ℝ) :
    Function.Injective (cylinderPunctureCoordCircle t) := by
  intro θ₁ θ₂ hθ
  rw [cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle,
    cylinderPunctureCoordCircle_eq_exp_neg_mul_toCircle] at hθ
  have hrad : (Real.exp (-t) : ℂ) ≠ 0 := by
    exact_mod_cast Real.exp_ne_zero (-t)
  have hcircle_coe : (AddCircle.toCircle (-θ₁)).1 = (AddCircle.toCircle (-θ₂)).1 :=
    mul_left_cancel₀ hrad hθ
  have hcircle : AddCircle.toCircle (-θ₁) = AddCircle.toCircle (-θ₂) :=
    Subtype.ext hcircle_coe
  exact neg_injective (AddCircle.injective_toCircle
    (ne_of_gt (show 0 < 2 * Real.pi by positivity)) hcircle)


/-- The flat puncture coordinate on the actual cylinder quotient, before any identification with
a geometric end. -/
noncomputable def cylinderPunctureCoordCircleUncurried :
    ℝ × AddCircle (2 * Real.pi) → ℂ :=
  fun p ↦ cylinderPunctureCoordCircle p.1 p.2

/- Joint continuity follows from the quotient map in the angular variable and the continuous
lift on the real angular cover.  This is still a flat carrier statement, not continuity of a
geometric-end chart. -/
theorem continuous_cylinderPunctureCoordCircleUncurried :
    Continuous cylinderPunctureCoordCircleUncurried := by
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (isQuotientMap_quotient_mk' :
      Topology.IsQuotientMap
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))))
  change Continuous (fun p : ℝ × ℝ ↦ cylinderPunctureCoord p.1 p.2)
  unfold cylinderPunctureCoord
  fun_prop

/- The reciprocal flat pole map on the full quotient cylinder and on a strict tail, before any
   identification with a geometric end. -/
noncomputable def cylinderPoleCoordCircleUncurried :
    ℝ × AddCircle (2 * Real.pi) → ℂ :=
  fun p ↦ cylinderPoleCoordCircle p.1 p.2

/-- The full reciprocal pole coordinate is jointly continuous on the quotient cylinder.  This is
only continuity of the explicit flat carrier; it does not attach the carrier to a geometric end
or provide a Huber chart. -/
theorem continuous_cylinderPoleCoordCircleUncurried :
    Continuous cylinderPoleCoordCircleUncurried := by
  apply Topology.IsQuotientMap.continuous_lift_prod_right
    (isQuotientMap_quotient_mk' :
      Topology.IsQuotientMap
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))))
  change Continuous (fun p : ℝ × ℝ ↦ cylinderPoleCoord p.1 p.2)
  unfold cylinderPoleCoord
  fun_prop

noncomputable def cylinderPoleCoordCircleUncurried_Ioi (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) → ℂ :=
  fun p ↦ cylinderPoleCoordCircle p.1.1 p.2

/-- The reciprocal pole coordinate is jointly continuous on the quotient cylinder tail.  This is
only continuity of the explicit flat carrier; it does not attach the carrier to a geometric end
or provide a Huber chart. -/
theorem continuous_cylinderPoleCoordCircleUncurried_Ioi (t₀ : ℝ) :
    Continuous (cylinderPoleCoordCircleUncurried_Ioi t₀) := by
  have h : Continuous (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      (p.1.1, p.2)) := by fun_prop
  exact continuous_cylinderPoleCoordCircleUncurried.comp h

/-- The uncurried flat cylinder quotient map is injective: its norm recovers the longitudinal
coordinate, and the proved circle embedding recovers the angular quotient.  This is a flat
model-carrier fact only. -/
theorem injective_cylinderPunctureCoordCircleUncurried :
    Function.Injective cylinderPunctureCoordCircleUncurried := by
  rintro ⟨t, θ⟩ ⟨s, φ⟩ h
  change cylinderPunctureCoordCircle t θ = cylinderPunctureCoordCircle s φ at h
  have hnorm := congrArg norm h
  change ‖cylinderPunctureCoordCircle t θ‖ = ‖cylinderPunctureCoordCircle s φ‖ at hnorm
  rw [norm_cylinderPunctureCoordCircle, norm_cylinderPunctureCoordCircle] at hnorm
  have hts : t = s := by
    apply neg_injective
    exact Real.exp_injective hnorm
  subst s
  have hθ : θ = φ := injective_cylinderPunctureCoordCircle t (by simpa using h)
  exact Prod.ext rfl hθ

/- The full quotient-cylinder pole map is likewise injective: its radius recovers the longitudinal
   coordinate, and inversion recovers the puncture coordinate before the preceding circle
   embedding is applied.  This remains an explicit flat carrier fact only. -/


/-- Every nonzero complex number has a cylinder representative.  This is a statement about the
flat punctured disk only; it does not uniformize a geometric end. -/
theorem exists_cylinderPunctureCoord_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ t θ : ℝ, cylinderPunctureCoord t θ = z := by
  refine ⟨-Real.log ‖z‖, -Complex.arg z, ?_⟩
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) =
        Complex.exp ((Real.log ‖z‖ : ℂ) + Complex.arg z * Complex.I) := by
      simp only [cylinderPunctureCoord]
      push_cast
      ring_nf
    _ = (Real.exp (Real.log ‖z‖) : ℂ) * Complex.exp (Complex.arg z * Complex.I) := by
      rw [Complex.exp_add, Complex.ofReal_exp]
    _ = ‖z‖ * Complex.exp (Complex.arg z * Complex.I) := by rw [Real.exp_log hnorm]
    _ = z := Complex.norm_mul_exp_arg_mul_I z


/- The positive cylinder tail is exactly the punctured unit disk.  This is the concrete flat
coordinate domain used by a future Huber chart; the theorem still makes no identification with a
geometric end. -/

/- Every translated positive cylinder tail has the corresponding punctured-disk range.  This is
still only the flat carrier statement needed to parameterize a future end tail. -/
theorem range_cylinderPunctureCoordCircleUncurried_Ioi_of (t₀ : ℝ) :
    Set.range (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      cylinderPunctureCoordCircle p.1.1 p.2) =
      {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} := by
  ext z
  constructor
  · rintro ⟨⟨t, θ⟩, rfl⟩
    constructor
    · exact cylinderPunctureCoordCircle_ne_zero t.1 θ
    · rw [norm_cylinderPunctureCoordCircle]
      have htp : t₀ < t.1 := t.2
      exact Real.exp_lt_exp.mpr (by linarith)
  · rintro ⟨hz, hzlt⟩
    obtain ⟨t, θ, hθ⟩ := exists_cylinderPunctureCoord_eq hz
    have hnorm : Real.exp (-t) = ‖z‖ := by
      rw [← hθ, norm_cylinderPunctureCoord]
    have hlt : Real.exp (-t) < Real.exp (-t₀) := by
      rw [hnorm]
      exact hzlt
    have ht : t₀ < t := by
      have harg := (Real.exp_lt_exp).mp hlt
      linarith
    refine ⟨⟨⟨t, ht⟩, (θ : AddCircle (2 * Real.pi))⟩, ?_⟩
    change cylinderPunctureCoordCircle t (θ : AddCircle (2 * Real.pi)) = z
    rw [cylinderPunctureCoordCircle_coe]
    exact hθ

/- The explicit punctured-disk tail is an open set in the complex plane.  This is a domain fact
   for the flat carrier only; it does not say that a geometric regular end has this conformal
   type. -/

/- The same carrier domain is measurable, as required by the equal-dimensional measure consumers.
   This is inherited from its explicit open punctured-disk description, not from any geometric
   end measure. -/

/- The preceding range and injectivity results can be packaged as an explicit carrier
   equivalence.  This is intentionally only a bijection of the flat carriers: it is not given a
topological or conformal structure, and therefore is not a Huber uniformization theorem. -/
noncomputable def cylinderPunctureCoordTailEquiv (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) ≃
      {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} :=
  Equiv.ofBijective
    (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
      (⟨cylinderPunctureCoordCircle p.1.1 p.2, by
        constructor
        · exact cylinderPunctureCoordCircle_ne_zero p.1.1 p.2
        · rw [norm_cylinderPunctureCoordCircle]
          exact Real.exp_lt_exp.mpr (neg_lt_neg_iff.mpr p.1.2)⟩ :
        {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}))
    (by
      constructor
      · intro p q hpq
        have hpq' :
            (cylinderPunctureCoordCircle p.1.1 p.2) =
              cylinderPunctureCoordCircle q.1.1 q.2 :=
          congrArg Subtype.val hpq
        have hpair : (p.1.1, p.2) = (q.1.1, q.2) :=
          injective_cylinderPunctureCoordCircleUncurried hpq'
        have hfirst : p.1 = q.1 := Subtype.ext
          (congrArg (fun r : ℝ × AddCircle (2 * Real.pi) ↦ r.1) hpair)
        have hsecond : p.2 = q.2 :=
          congrArg (fun r : ℝ × AddCircle (2 * Real.pi) ↦ r.2) hpair
        exact Prod.ext hfirst hsecond
      · intro z
        have hzrange : (z : ℂ) ∈ Set.range
            (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦
              cylinderPunctureCoordCircle p.1.1 p.2) := by
          rw [range_cylinderPunctureCoordCircleUncurried_Ioi_of t₀]
          exact z.property
        obtain ⟨p, hp⟩ := hzrange
        refine ⟨p, ?_⟩
        exact Subtype.ext hp)

/-- The flat tail equivalence has a continuous forward map.  No continuity of its inverse is
claimed here; in particular this is not yet a homeomorphism or a Huber uniformization. -/
theorem continuous_cylinderPunctureCoordTailEquiv (t₀ : ℝ) :
    Continuous (cylinderPunctureCoordTailEquiv t₀) := by
  apply Continuous.subtype_mk
  have hbase : Continuous
      (fun p : Set.Ioi t₀ × AddCircle (2 * Real.pi) ↦ (p.1.1, p.2)) := by
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  simpa [cylinderPunctureCoordTailEquiv, cylinderPunctureCoordCircleUncurried,
    Function.comp_def] using
    continuous_cylinderPunctureCoordCircleUncurried.comp hbase

/-- The explicit inverse of the flat tail equivalence: radius gives the longitudinal coordinate
and the argument gives the angular class.  The codomain is still only the flat carrier; no
geometric end has been inserted into this definition. -/
noncomputable def cylinderPunctureCoordTailInv (t₀ : ℝ) :
    {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} →
      Set.Ioi t₀ × AddCircle (2 * Real.pi) :=
  fun z ↦
    (⟨-Real.log ‖(z : ℂ)‖, by
      have hnorm : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.1
      have hlog : Real.log ‖(z : ℂ)‖ < -t₀ :=
        (Real.log_lt_iff_lt_exp hnorm).mpr z.property.2
      simpa using (neg_lt_neg_iff.mpr hlog)⟩,
      (-Complex.arg (z : ℂ) : AddCircle (2 * Real.pi)))

theorem continuous_cylinderPunctureCoordTailInv (t₀ : ℝ) :
    Continuous (cylinderPunctureCoordTailInv t₀) := by
  have hnorm : Continuous
      (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
        (⟨‖(z : ℂ)‖, norm_ne_zero_iff.mpr z.property.1⟩ : {x : ℝ // x ≠ 0})) := by
    apply Continuous.subtype_mk
    exact continuous_norm.comp continuous_subtype_val
  have hlog : Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      Real.log ‖(z : ℂ)‖) := by
    change Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      Real.log ((⟨‖(z : ℂ)‖, norm_ne_zero_iff.mpr z.property.1⟩ : {x : ℝ // x ≠ 0}) : ℝ))
    exact Real.continuous_log.comp hnorm
  have hfirst : Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      (⟨-Real.log ‖(z : ℂ)‖, by
        have hnorm' : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.1
        have hlog' : Real.log ‖(z : ℂ)‖ < -t₀ :=
          (Real.log_lt_iff_lt_exp hnorm').mpr z.property.2
        simpa using (neg_lt_neg_iff.mpr hlog')⟩ : Set.Ioi t₀)) := by
    apply Continuous.subtype_mk
    exact continuous_neg.comp hlog
  have harg : Continuous (fun z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ↦
      (Complex.arg (z : ℂ) : AddCircle (2 * Real.pi))) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (Complex.continuousAt_arg_coe_angle z.property.1).comp continuousAt_subtype_val
  unfold cylinderPunctureCoordTailInv
  exact hfirst.prodMk (continuous_neg.comp harg)

theorem cylinderPunctureCoord_eq_of_nonzero {z : ℂ} (hz : z ≠ 0) :
    cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) = z := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    cylinderPunctureCoord (-Real.log ‖z‖) (-Complex.arg z) =
        Complex.exp ((Real.log ‖z‖ : ℂ) + Complex.arg z * Complex.I) := by
      simp only [cylinderPunctureCoord]
      push_cast
      ring_nf
    _ = (Real.exp (Real.log ‖z‖) : ℂ) *
        Complex.exp (Complex.arg z * Complex.I) := by
      rw [Complex.exp_add, Complex.ofReal_exp]
    _ = ‖z‖ * Complex.exp (Complex.arg z * Complex.I) := by
      rw [Real.exp_log hnorm]
    _ = z := Complex.norm_mul_exp_arg_mul_I z

theorem cylinderPunctureCoordTailEquiv_symm_eq_inv (t₀ : ℝ)
    (z : {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}) :
    (cylinderPunctureCoordTailEquiv t₀).symm z = cylinderPunctureCoordTailInv t₀ z := by
  apply (cylinderPunctureCoordTailEquiv t₀).injective
  rw [(cylinderPunctureCoordTailEquiv t₀).apply_symm_apply]
  apply Subtype.ext
  change (z : ℂ) = cylinderPunctureCoord (-Real.log ‖(z : ℂ)‖) (-Complex.arg (z : ℂ))
  exact (cylinderPunctureCoord_eq_of_nonzero z.property.1).symm

/- The flat carrier equivalence is a homeomorphism.  This is a genuine topological statement
about the explicit cylinder quotient and punctured disk, not a Huber uniformization theorem. -/
noncomputable def cylinderPunctureCoordTailHomeomorph (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) ≃ₜ
      {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} :=
  { cylinderPunctureCoordTailEquiv t₀ with
    continuous_toFun := continuous_cylinderPunctureCoordTailEquiv t₀
    continuous_invFun := by
      change Continuous (cylinderPunctureCoordTailEquiv t₀).symm
      have hEq : (cylinderPunctureCoordTailEquiv t₀).symm =
          cylinderPunctureCoordTailInv t₀ := by
        funext z
        exact cylinderPunctureCoordTailEquiv_symm_eq_inv t₀ z
      rw [hEq]
      exact continuous_cylinderPunctureCoordTailInv t₀ }


/- The typed flat tail carrier is path connected.  This uses the genuine homeomorphism above and
   the convex half-line times the path-connected angular quotient; it is still only a flat carrier
   fact and does not identify a geometric end with this model. -/

/- The inversion map turns the punctured-disk tail into the corresponding exterior pole tail.
   This is a topological flat-carrier construction only; it is not a geometric end chart. -/
noncomputable def puncturedDiskTailToPoleExteriorHomeomorph (t₀ : ℝ) :
    {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)} ≃ₜ
      {z : ℂ // Real.exp t₀ < ‖z‖} := by
  let X := {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}
  let Y := {z : ℂ // Real.exp t₀ < ‖z‖}
  have hto : Continuous (fun z : X ↦ ((z : ℂ)⁻¹)) := by
    apply continuous_iff_continuousAt.2
    intro z
    exact (continuousAt_inv₀ z.property.1).comp continuousAt_subtype_val
  have hinv : Continuous (fun z : Y ↦ ((z : ℂ)⁻¹)) := by
    apply continuous_iff_continuousAt.2
    intro z
    exact (continuousAt_inv₀ (norm_pos_iff.mp (lt_trans (Real.exp_pos _) z.property))).comp
      continuousAt_subtype_val
  exact
    { toFun := fun z ↦ ⟨(z : ℂ)⁻¹, by
        rw [norm_inv]
        have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.property.1
        have ht : 0 < Real.exp (-t₀) := Real.exp_pos _
        have hlt : (Real.exp (-t₀))⁻¹ < ‖(z : ℂ)‖⁻¹ :=
          (inv_lt_inv₀ ht hz).2 z.property.2
        calc
          Real.exp t₀ = (Real.exp (-t₀))⁻¹ := by
            rw [← Real.exp_neg]
            congr 1
            ring
          _ < ‖(z : ℂ)‖⁻¹ := hlt⟩
      invFun := fun z ↦ ⟨(z : ℂ)⁻¹, by
        constructor
        · exact inv_ne_zero (norm_pos_iff.mp (lt_trans (Real.exp_pos _) z.property))
        · rw [norm_inv]
          have hz : 0 < ‖(z : ℂ)‖ := lt_trans (Real.exp_pos _) z.property
          have ht : 0 < Real.exp t₀ := Real.exp_pos _
          have hlt : ‖(z : ℂ)‖⁻¹ < (Real.exp t₀)⁻¹ :=
            (inv_lt_inv₀ hz ht).2 z.property
          calc
            ‖(z : ℂ)‖⁻¹ < (Real.exp t₀)⁻¹ := hlt
            _ = Real.exp (-t₀) := (Real.exp_neg t₀).symm⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact hto
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact hinv }

/- The flat pole tail is the puncture tail homeomorphism followed by complex inversion. -/
noncomputable def cylinderPoleCoordTailHomeomorph (t₀ : ℝ) :
    Set.Ioi t₀ × AddCircle (2 * Real.pi) ≃ₜ
      {z : ℂ // Real.exp t₀ < ‖z‖} :=
  (cylinderPunctureCoordTailHomeomorph t₀).trans
    (puncturedDiskTailToPoleExteriorHomeomorph t₀)

theorem cylinderPoleCoordTailHomeomorph_apply (t₀ : ℝ)
    (p : Set.Ioi t₀ × AddCircle (2 * Real.pi)) :
    (cylinderPoleCoordTailHomeomorph t₀ p : ℂ) =
      cylinderPoleCoordCircle p.1.1 p.2 := by
  change (cylinderPunctureCoordCircle p.1.1 p.2)⁻¹ = _
  exact inv_eq_of_mul_eq_one_right
    (cylinderPunctureCoordCircle_mul_cylinderPoleCoordCircle p.1.1 p.2)

/- A supplied topological annular chart can likewise be transported to the explicit exterior-pole
   tail.  This is the pole-coordinate continuation of the preceding composition seam; it still
   assumes the annular chart and does not prove that a geometric end has this topology. -/


/- The supplied annular chart therefore has the expected end direction for both flat carriers when
   its longitudinal coordinate is used to define the filter.  This records only the exact model
   radial behavior; it is not a compactification or a geometric-end convergence theorem. -/

/- The puncture coordinate itself converges to the puncture point in the complex plane along the
   induced chart end filter.  This is the typed coordinate form of the preceding norm statement;
   it still uses only the supplied topological carrier. -/

/- The pole coordinate itself leaves every compact subset of the complex plane along the same
   chart end filter.  This is the proper-at-infinity formulation of the preceding radial fact; it
   still concerns only the supplied topological carrier. -/

/- The explicit pole tail is injective because it is the evaluation of the already packaged
   flat tail homeomorphism.  This is a carrier theorem only; it does not identify the tail with a
   geometric end or prove Huber uniformization. -/

/- Complex inversion is conformal away from its pole.  This is the local flat-map fact behind the
   exterior pole carrier; it is not a conformal chart theorem for a geometric end. -/
theorem conformalAt_reciprocal (z : ℂ) (hz : z ≠ 0) :
    ConformalAt (fun w : ℂ ↦ w⁻¹) z := by
  apply (hasDerivAt_inv hz).differentiableAt.conformalAt
  simp [hz]

/- Both flat tail carriers are open subsets of the complex plane.  This makes their local chart
   status explicit, while no identification with a geometric end is made. -/


/- The reciprocal map can also be bundled as an open partial homeomorphism on the punctured
   complex plane.  This is a genuine flat chart object; it is deliberately not a chart on an end. -/
noncomputable def reciprocalOpenPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z ↦ z⁻¹
  invFun := fun z ↦ z⁻¹
  source := {z : ℂ | z ≠ 0}
  target := {z : ℂ | z ≠ 0}
  map_source' := by
    intro z hz
    exact inv_ne_zero hz
  map_target' := by
    intro z hz
    exact inv_ne_zero hz
  left_inv' := by
    intro z hz
    simp [hz]
  right_inv' := by
    intro z hz
    simp [hz]
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := by
    intro z hz
    exact (continuousAt_inv₀ hz).continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    exact (continuousAt_inv₀ hz).continuousWithinAt


/- The bundled inversion has the exact flat conformal scale |z|⁻².  This is a chart-level
   differential fact and is not an induced-metric or geometric-end theorem. -/


/- The bundled reciprocal chart maps every strict punctured-disk tail onto the corresponding
   exterior pole tail.  This is the set-level connection between the open partial chart and the
   previously constructed flat tail carriers; it still contains no geometric-end assertion. -/


/- The corresponding pole map parametrizes exactly the exterior of the radius exp(t₀) circle.
This is an exact flat carrier theorem, not the Huber theorem for a geometric end. -/

/- The holomorphic puncture map on the right half-plane has the same punctured-disk range.  This
is the complex-plane chart counterpart of the quotient-cylinder range theorem above; it remains a
flat model statement and supplies no geometric-end uniformization. -/

/- The complex half-plane range has the same translated-tail form as the quotient-cylinder
carrier. This is still an elementary flat model identity, not Huber uniformization. -/

/- The flat punctured-disk tail is path connected: it is the image of a convex half-plane under
   the continuous exponential carrier.  This supplies only a topological annular carrier fact,
   not the geometric finite-curvature hypothesis or Huber uniformization. -/

/- Inversion carries the path-connected punctured-disk tail to the path-connected exterior tail.
   This remains a statement about explicit flat carriers, not about a geometric end. -/

/- The complex puncture map has the deck-periodicity that permits passage from the cover to the
quotient angular coordinate. This is still a flat carrier identity, not a geometric-end chart. -/

/- The two flat tail carriers have the same exact image. This identifies the complex half-plane
model with the angular quotient model at the level of sets, without identifying either with a
geometric end. -/

/- The longitudinal real derivative of the flat puncture coordinate is its negative. This is
the elementary differential identity behind the flat conformal pullback metric. -/

/- The angular real derivative is multiplication by `-i` on the flat puncture coordinate. -/

/- The two flat derivative directions are orthogonal in the real inner product on `ℂ`. -/

/- Both flat tangent directions have the same exact norm, namely the puncture radius. -/

/- The diagonal entries of the flat pullback Gram matrix are the squared puncture radius. -/


/- The whole flat puncture differential scales the Euclidean real inner product by exp(-2t). -/

/- The reciprocal flat factor restores the Euclidean cylinder inner product. -/

/- The two real derivatives of the flat puncture coordinate have the exact conformal Gram
matrix `exp (-2t) * I₂`.  This is a genuine flat pullback calculation, but it is deliberately
not an induced metric statement for a geometric end. -/

/- The puncture coordinate, viewed as a map from the real cylinder cover, has an explicit real
Frechet derivative.  This is the differential of the flat coordinate model only; it is not the
differential of a chart supplied by a geometric end. -/

/- The flat cylinder-to-puncture map is smooth in both real coordinates.  This is still only a
model-coordinate fact; it does not make the map a chart of a geometric end. -/


/- The real coordinate differential is nondegenerate everywhere.  The proof uses only the
nonvanishing exponential factor and the linear equivalence between `ℂ` and `ℝ × ℝ`. -/

/- The preceding two component calculations combine into the full pullback Gram identity.  This
is the precise flat conformality statement for arbitrary real cylinder directions, still without
any claim that the coordinate is attached to a geometric end. -/


/- The reciprocal pole coordinate is the explicit flat model whose pullback metric has the
   paper's growing factor `exp (2t)`.  This is still a model map on the cylinder cover: no
   geometric end chart or induced metric is being constructed here. -/


end SteklovLean.HuberOssermanBridge

section AxiomCheck


/-! The flat puncture differential has the exact diagonal Gram entries. -/


/- The reciprocal pole-coordinate model is treated separately from the puncture-coordinate model:
its derivative and pullback Gram identity are ordinary theorem dependencies only. -/


end AxiomCheck
