module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.Holder.CircleRadialMoments
public import SteklovLean.Realization.Analytic.Holder.CircleWeakSecond
public import SteklovLean.Realization.Analytic.WholeCylinderFlatRadialDerivatives
public import SteklovLean.Realization.Analytic.WholeLineFlatUniqueness

@[expose] public section

/-! Genuine whole-cylinder Fourier moment equations and bounded Green
representation, derived from the actual coordinate derivative edges. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e2a1d275_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem wholeCylinderSourceMoment_hasDerivAt {α : ℝ≥0}
    (u v : Source GlobalAngularCylinder α)
    (hd : ∀ (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values u (x,θ)) (values v (t,θ)) t)
    (sine : Bool) (n : ℤ) (t : ℝ) :
    HasDerivAt (globalSourceMomentBounded u sine n) (globalSourceMomentBounded v sine n t) t := by
  change HasDerivAt (fun x => angularMoment (2*Real.pi) (fun θ => values u (x,θ)) sine n)
    (angularMoment (2*Real.pi) (fun θ => values v (t,θ)) sine n) t
  exact hasDerivAt_angularMoment_radial
    (F := fun s θ => values u (s,θ)) (G := fun s θ => values v (s,θ))
    (by simpa only [Function.uncurry_def] using! (values u).continuous)
    (by simpa only [Function.uncurry_def] using! (values v).continuous) hd sine n t

def wholeCylinderSourceLaplacian {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α) :
    Source GlobalAngularCylinder α := U 3+U 5

section
variable {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α)
    (hR : ∀ (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
        (values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t)
    (hA : ∀ (i : Fin 3) (t x : ℝ),
      HasDerivAt (fun y : ℝ => values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1)
        (t,(y : AddCircle (2*Real.pi))))
        (values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(x : AddCircle (2*Real.pi)))) x)

include hA

theorem wholeCylinderSourceMoment_flat_equation (sine : Bool) (n : ℤ) (t : ℝ) :
    globalSourceMomentBounded (U 3) sine n t-(n : ℝ)^2*globalSourceMomentBounded (U 0) sine n t =
      globalSourceMomentBounded (wholeCylinderSourceLaplacian U) sine n t := by
  have ha := angularMoment_second_coordinate_derivative (globalSourceAngularSlice (U 0) t)
    (globalSourceAngularSlice (U 2) t) (globalSourceAngularSlice (U 5) t)
    (hA 0 t) (hA 2 t) sine n
  have ha' : globalSourceMomentBounded (U 5) sine n t =
      -(n : ℝ)^2*globalSourceMomentBounded (U 0) sine n t := ha
  have hq : globalSourceMomentBounded (wholeCylinderSourceLaplacian U) sine n t =
      globalSourceMomentBounded (U 3) sine n t+globalSourceMomentBounded (U 5) sine n t := by
    change continuousAngularMomentCLM sine n (globalSourceAngularSlice (U 3) t+globalSourceAngularSlice (U 5) t) = _
    exact map_add _ _ _
  linarith only [ha',hq]

include hR

theorem wholeCylinderSourceMoment_eq_green (sine : Bool) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    globalSourceMomentBounded (U 0) sine (n : ℤ) t =
      wholeLineFlatGreen (n : ℝ) (globalSourceMomentBounded (wholeCylinderSourceLaplacian U) sine (n : ℤ)) t := by
  apply bounded_wholeLine_flat_solution_eq_green (M := ‖U 0‖) (by exact_mod_cast hn)
    (globalSourceMomentBounded (wholeCylinderSourceLaplacian U) sine (n : ℤ))
    (wholeCylinderSourceMoment_hasDerivAt (U 0) (U 1) (hR 0) sine (n : ℤ))
    (wholeCylinderSourceMoment_hasDerivAt (U 1) (U 3) (hR 1) sine (n : ℤ))
  · intro x
    simpa only [Int.cast_natCast] using wholeCylinderSourceMoment_flat_equation U hA sine (n : ℤ) x
  · exact abs_globalSourceMoment_le (U 0) sine (n : ℤ)


theorem wholeCylinderSourceLaplacian_mean_zero
    (hmean : ∀ sine t, globalSourceMomentBounded (U 0) sine 0 t=0) (sine : Bool) (t : ℝ) :
    globalSourceMomentBounded (wholeCylinderSourceLaplacian U) sine 0 t=0 := by
  have h0 : (fun x => globalSourceMomentBounded (U 0) sine 0 x)=(fun _ : ℝ => (0 : ℝ)) :=
    funext (hmean sine)
  have h1 (x : ℝ) : globalSourceMomentBounded (U 1) sine 0 x=0 := by
    have hd := wholeCylinderSourceMoment_hasDerivAt (U 0) (U 1) (hR 0) sine 0 x
    change HasDerivAt (fun s => globalSourceMomentBounded (U 0) sine 0 s) _ x at hd
    rw [h0] at hd
    exact hd.unique (hasDerivAt_const x (0 : ℝ))
  have h1eq : (fun x => globalSourceMomentBounded (U 1) sine 0 x)=(fun _ : ℝ => (0 : ℝ)) := funext h1
  have hd := wholeCylinderSourceMoment_hasDerivAt (U 1) (U 3) (hR 1) sine 0 t
  change HasDerivAt (fun s => globalSourceMomentBounded (U 1) sine 0 s) _ t at hd
  rw [h1eq] at hd
  have h3 := hd.unique (hasDerivAt_const t (0 : ℝ))
  have he := wholeCylinderSourceMoment_flat_equation U hA sine 0 t
  simpa only [Int.cast_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_mul,sub_zero,h3] using he.symm

theorem wholeCylinderSourceCircle_eq_flat_of_mean_zero (hα : 0 < (α : ℝ))
    (hmean : ∀ sine t, globalSourceMomentBounded (U 0) sine 0 t=0) (t : ℝ) :
    globalSourceAngularSlice (U 0) t=wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) false t := by
  apply sub_eq_zero.mp
  apply circleReal_eq_zero_of_angularMoments (2*Real.pi)
  intro sine n
  change continuousAngularMomentCLM sine (n : ℤ)
    (globalSourceAngularSlice (U 0) t-wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) false t)=0
  rw [map_sub]
  cases n with
  | zero =>
      simp only [Nat.cast_zero]
      rw [wholeCylinderFlatCircle_moment_zero hα]
      exact sub_eq_zero.mpr (hmean sine t)
  | succ k =>
      rw [wholeCylinderFlatCircle_moment hα]
      simp only [Bool.false_eq_true,ite_false]
      exact sub_eq_zero.mpr (wholeCylinderSourceMoment_eq_green U hR hA sine (k+1) (by omega) t)

end
end Steklov.Realization.Analytic
