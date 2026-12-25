module

public import SteklovLean.Realization.Finite.LimitingDoublingResiduals

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true

/-- Actual complex source vertex, with no abstract replacement of the phase. -/
def regularPolygonVertex (n : ℕ) [NeZero n] (i : ZMod n) : ℂ :=
  Complex.exp ((regularPolygonPhase n i : ℂ)*Complex.I)

/-- The native circle embedding gives the multiplicative law of the actual
complex vertices, including wraparound of cyclic representatives. -/
theorem regularPolygonVertex_add (n : ℕ) [NeZero n] (i k : ZMod n) :
    regularPolygonVertex n (i+k) = regularPolygonVertex n i * regularPolygonVertex n k := by
  have h (j : ZMod n) : regularPolygonVertex n j =
      (AddCircle.toCircle (regularPolygonCircleHom n j) : ℂ) := by
    rw [← regularPolygonPhase_coe]
    simp [AddCircle.toCircle_apply_mk, Circle.coe_exp, regularPolygonVertex, Real.two_pi_pos.ne']
  rw [h, h, h, map_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem regularPolygonVertex_ne_zero (n : ℕ) [NeZero n] (i : ZMod n) :
    regularPolygonVertex n i ≠ 0 := Complex.exp_ne_zero _

/-- Reflection in the radial axis through vertex i is the ORIGINAL cyclic
involution k -> 2*i-k, and its actual complex vertices satisfy this identity. -/
theorem regularPolygonVertex_mirror_product (n : ℕ) [NeZero n] (i k : ZMod n) :
    regularPolygonVertex n (i+i-k) * regularPolygonVertex n k = regularPolygonVertex n i ^ 2 := by
  rw [← regularPolygonVertex_add, sub_add_cancel, regularPolygonVertex_add, pow_two]

/-- The individual source full-force sum at EVERY regular-polygon vertex.
The proof pairs original cyclic indices by reflection through that vertex,
including possible antipodal fixed vertices and the singleton polygon. -/
theorem regularPolygonVertex_interaction_sum (n : ℕ) [NeZero n] (i : ZMod n) :
    (∑ k : ZMod n, if i = k then (0 : ℂ) else
      regularPolygonVertex n i / (regularPolygonVertex n i-regularPolygonVertex n k)) =
      ((n : ℂ)-1)/2 := by
  classical
  let z := regularPolygonVertex n
  let e : ZMod n ≃ ZMod n := Function.Involutive.toPerm (fun k => i+i-k) (by intro k; dsimp; abel)
  let f : ZMod n → ℂ := fun k => if i = k then 0 else z i / (z i-z k)
  have he (k : ZMod n) : i = e k ↔ i = k := by
    change i = i+i-k ↔ i = k
    constructor
    · intro h; linear_combination -h
    · intro h; subst k; abel
  have hp (k : ZMod n) : f k + f (e k) = if i = k then 0 else 1 := by
    by_cases h : i = k
    · have hm := (he k).mpr h
      simp only [f, ite_eq_left h, ite_eq_left hm, add_zero]
    · have hm : i ≠ e k := (he k).not.mpr h
      have h1 : z i-z k ≠ 0 := sub_ne_zero.mpr (fun hh => h (regularPolygonComplex_injective n hh))
      have h2 : z i-z (e k) ≠ 0 := sub_ne_zero.mpr (fun hh => hm (regularPolygonComplex_injective n hh))
      have hprod : z (e k)*z k = z i ^ 2 := regularPolygonVertex_mirror_product n i k
      have hz := regularPolygonVertex_ne_zero n i
      simp only [f, ite_eq_right h, ite_eq_right hm]
      field_simp
      linear_combination -hprod
  have hs : (∑ k, f k)+(∑ k, f k) = (n : ℂ)-1 := by
    calc
      _ = (∑ k, f k)+(∑ k, f (e k)) := by rw [e.sum_comp f]
      _ = ∑ k, (f k+f (e k)) := (Finset.sum_add_distrib).symm
      _ = ∑ k, (1 - if i = k then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hp]
        split_ifs <;> norm_num
      _ = _ := by simp [Finset.sum_sub_distrib, ZMod.card]
  change (∑ k, f k) = _
  linear_combination (1/2 : ℂ)*hs

/-- The equivalent source sum with its original erased diagonal. -/
theorem regularPolygonVertex_interaction_sum_erase (n : ℕ) [NeZero n] (i : ZMod n) :
    (∑ k ∈ Finset.univ.erase i,
      regularPolygonVertex n i / (regularPolygonVertex n i-regularPolygonVertex n k)) =
      ((n : ℂ)-1)/2 := by
  classical
  have h := regularPolygonVertex_interaction_sum n i
  have he : (∑ k ∈ Finset.univ.erase i, if i = k then (0 : ℂ) else
      regularPolygonVertex n i / (regularPolygonVertex n i-regularPolygonVertex n k)) =
      ∑ k : ZMod n, if i = k then (0 : ℂ) else
      regularPolygonVertex n i / (regularPolygonVertex n i-regularPolygonVertex n k) := by
    simpa using Finset.sum_erase_add Finset.univ
      (fun k => if i = k then (0 : ℂ) else
        regularPolygonVertex n i / (regularPolygonVertex n i-regularPolygonVertex n k))
      (Finset.mem_univ i)
  rw [← he] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k hk
  have hne : i ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
  rw [ite_eq_right hne]

/-- BOTH full-force components vanish at EVERY exact polygon source point.
This proves the original complex force equation, not only its real part
or its average over the centres. -/
theorem regularPolygon_limiting_full_force_zero (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (i : ZMod gamma) :
    limitingDoublingFullForce (regularPolygonDoublingCoordinates gamma b) i = 0 := by
  classical
  have hp (k : ZMod gamma) :
      doublingComplexPoint (regularPolygonDoublingCoordinates gamma b) k =
        regularPolygonVertex gamma k := by
    simp only [doublingComplexPoint, regularPolygonDoublingCoordinates,
      doublingOffset, doublingAngle, Complex.ofReal_zero, zero_add, regularPolygonVertex]
  simp only [limitingDoublingFullForce]
  simp only [hp]
  simp only [regularPolygonDoublingCoordinates,
    doublingFullWeight, doublingBackground, Complex.ofReal_one, one_mul, div_one]
  rw [regularPolygonVertex_interaction_sum_erase]
  push_cast
  ring

end SteklovLean.Realization.Finite


