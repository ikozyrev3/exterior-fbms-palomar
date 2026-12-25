module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# The six-dimensional model of the asymptotic data of one end

`OneEndData` is the space of the six coefficients of one end, grouped into the growing triple
`(b0, a1, at1)` and the conjugate triple `(a0, c1, ct1)`. With this grouping

`omega(u,v) = 2*pi*(g_u dot d_v - d_u dot g_v)`.

The module proves that `omega` is alternating and separating. It is finite-dimensional algebra: it
does not prove that a harmonic function on a surface has such an expansion, nor that `omega` is the
limit of cut fluxes.
-/

open LinearMap (BilinForm)
open Matrix
open Module (finrank)

noncomputable section

namespace SteklovLean.EndAsymptoticData

/-- The paper's six coefficients on one end, grouped as growing and conjugate triples.

LIMITATION: this is the concrete coefficient model `R^3 x R^3`, not a quotient of harmonic
function spaces and not the image of a constructed asymptotic-data map. -/
abbrev OneEndData := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Insert coefficients in the paper's printed order
`(a0,b0,a1,c1,at1,ct1)` into the sign-safe grouped representation.

LIMITATION: this constructor records six supplied numbers; it does not extract them from a
function. -/
def ofPaperCoeffs (a₀ b₀ a₁ c₁ at₁ ct₁ : ℝ) : OneEndData :=
  (![b₀, a₁, at₁], ![a₀, c₁, ct₁])

/-- The exact algebraic form displayed in `paper:390-393`.

LIMITATION: the paper additionally proves that this formula is the limit of geometric cut fluxes.
That analytic limit statement is not asserted here. -/
def omega : BilinForm ℝ OneEndData :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ 2 * Real.pi * (dotProduct u.1 v.2 - dotProduct u.2 v.1))
    (by intros; simp [add_dotProduct]; ring)
    (by intros; simp [smul_dotProduct]; ring)
    (by intros; simp [dotProduct_add]; ring)
    (by intros; simp [dotProduct_smul]; ring)

/-- Evaluation of the model form in grouped coordinates.

LIMITATION: this is an algebraic evaluation, not the geometric cut-flux limit. -/
@[simp] theorem omega_apply (u v : OneEndData) :
    omega u v = 2 * Real.pi * (dotProduct u.1 v.2 - dotProduct u.2 v.1) := rfl


/-- The exact model form is alternating.

LIMITATION: this proves a property of the displayed coefficient form, not existence of asymptotic
data for geometric harmonic functions. -/
theorem omega_isAlt : omega.IsAlt := by
  intro u
  rw [omega_apply, dotProduct_comm u.1 u.2]
  ring

/-- The exact model form separates its left argument.

LIMITATION: the test vectors are concrete coefficient vectors, not harmonic functions realizing
those data on the paper's surface. -/
theorem omega_separatingLeft : omega.SeparatingLeft := by
  intro u hu
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hg0 : dotProduct u.1 u.1 = 0 := by
    have h := hu (0, u.1)
    rw [omega_apply] at h
    simp only [dotProduct_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hpi
  have hd0 : dotProduct u.2 u.2 = 0 := by
    have h := hu (u.2, 0)
    rw [omega_apply] at h
    simp only [dotProduct_zero, zero_sub] at h
    have : -(2 * Real.pi) * dotProduct u.2 u.2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hpi)
  exact Prod.ext (dotProduct_self_eq_zero.mp hg0) (dotProduct_self_eq_zero.mp hd0)


end SteklovLean.EndAsymptoticData

section AxiomCheck


end AxiomCheck
