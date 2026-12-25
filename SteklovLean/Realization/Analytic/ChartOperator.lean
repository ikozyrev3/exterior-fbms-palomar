module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.BridgeFactor
public import SteklovLean.Realization.Analytic.SheetPatch

@[expose] public section

/-! **The operator of a chart as a function on the sheet.** For a chart `Y` of a surface over the coordinates `(t, θ)` the conjugated Jacobi operator at a
point does not depend on the patch `(t + r v₁, θ + r v₂)` in which it is computed. Hence the comparisons of two charts on patches (`ChartComparison`) are estimates of
one function on the sheet, the difference of the two operators. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_2cd11896_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **A dilation of the coordinates** does not change the conjugated Jacobi operator. -/
theorem conjJacobi_dilate {a b : Entry → ℝ} {r : ℝ} (hr : 0 < r) (hb : ∀ k j, b (.inl (k, j)) = r ^ jetOrder j.succ * a (.inl (k, j)))
    (hw : ∀ j, b (.inr j) = r ^ jetOrder j * a (.inr j)) (u : Fin 6 → ℝ) : conjJacobi b (fun m => r ^ jetOrder m * u m) = conjJacobi a u := by
  have o0 : jetOrder (0 : Fin 5).succ = 1 := rfl
  have o1 : jetOrder (1 : Fin 5).succ = 1 := rfl
  have o2 : jetOrder (2 : Fin 5).succ = 2 := rfl
  have o3 : jetOrder (3 : Fin 5).succ = 2 := rfl
  have o4 : jetOrder (4 : Fin 5).succ = 2 := rfl
  have q0 : jetOrder 0 = 0 := rfl
  have q1 : jetOrder 1 = 1 := rfl
  have q2 : jetOrder 2 = 1 := rfl
  have q3 : jetOrder 3 = 2 := rfl
  have q4 : jetOrder 4 = 2 := rfl
  have q5 : jetOrder 5 = 2 := rfl
  have hr0 := hr.ne'
  have d (i j : Fin 5) : dot b i j = r ^ jetOrder i.succ * r ^ jetOrder j.succ * dot a i j := by simp only [dot, hb]; ring
  have g : gdet b = (r ^ 2) ^ 2 * gdet a := by simp only [gdet, d, o0, o1]; ring
  have gi : (gdet b)⁻¹ = (r⁻¹ ^ 2) ^ 2 * (gdet a)⁻¹ := by rw [g, mul_inv, ← inv_pow, ← inv_pow]
  have e : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0
  have j1 : i11 b = r⁻¹ ^ 2 * i11 a := by simp only [i11, d, gi, o1]; field_simp
  have j2 : i12 b = r⁻¹ ^ 2 * i12 a := by simp only [i12, d, gi, o0, o1]; field_simp
  have j3 : i22 b = r⁻¹ ^ 2 * i22 a := by simp only [i22, d, gi, o0]; field_simp
  have sq : (Real.sqrt (gdet b))⁻¹ = r⁻¹ ^ 2 * (Real.sqrt (gdet a))⁻¹ := by
    rw [g, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_inv, inv_pow]
  have s (i : Fin 5) : sff b i = r ^ jetOrder i.succ * sff a i := by
    have t : trip b i = r ^ 2 * r ^ jetOrder i.succ * trip a i := by simp only [trip, hb, o0, o1]; ring
    simp only [sff, t, sq]
    field_simp
  have k1 (i : Fin 5) : chr1 b i = r⁻¹ * r ^ jetOrder i.succ * chr1 a i := by simp only [chr1, d, j1, j2, o0, o1]; field_simp
  have k2 (i : Fin 5) : chr2 b i = r⁻¹ * r ^ jetOrder i.succ * chr2 a i := by simp only [chr2, d, j3, j2, o0, o1]; field_simp
  have n : normA b = normA a := by
    simp only [normA, j1, j2, j3, s, o2, o3, o4]
    field_simp
  have rc (m : Fin 6) : Jets.recip b m = r ^ jetOrder m * Jets.recip a m := by
    fin_cases m <;> simp only [Jets.recip, hw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, q0, q1, q2, q3, q4, q5, pow_zero, one_mul, pow_one] <;> ring
  have pr (m : Fin 6) : prodJet (Jets.recip b) (fun m => r ^ jetOrder m * u m) m = r ^ jetOrder m * prodJet (Jets.recip a) u m := by
    fin_cases m <;> simp only [prodJet, rc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, q0, q1, q2, q3, q4, q5, pow_zero, one_mul, pow_one] <;> ring
  simp only [conjJacobi, jacobi, hw, pr, j1, j2, j3, k1, k2, n, o2, o3, o4, q0, q1, q2, q3, q4, q5, pow_zero, one_mul, pow_one]
  field_simp

section dilation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- The derivative in the coordinates of a patch. -/
theorem fderiv_patch (f : ℝ × ℝ → E) (t θ r : ℝ) (v : ℝ × ℝ) : fderiv ℝ (fun v => f (patchPoint t θ r v)) v = r • fderiv ℝ f (patchPoint t θ r v) := by
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := fun x => f ((t, θ) + x)) (x := v) (c := r)
  rw [fderiv_comp_add_left] at h
  exact h

/-- The jet in the coordinates of a patch. -/
theorem jetOf_patch {ι : Type*} [Fintype ι] (f : ℝ × ℝ → EuclideanSpace ℝ ι) (t θ r : ℝ) (k : ι) (m : Fin 6) (v : ℝ × ℝ) :
    jetOf (fun v => f (patchPoint t θ r v)) k m v = r ^ jetOrder m * jetOf f k m (patchPoint t θ r v) := by
  have h1 : fderiv ℝ (fun v => f (patchPoint t θ r v)) = fun v => r • fderiv ℝ f (patchPoint t θ r v) := funext (fderiv_patch f t θ r)
  have h2 (v) : fderiv ℝ (fun v => r • fderiv ℝ f (patchPoint t θ r v)) v = r • (r • fderiv ℝ (fderiv ℝ f) (patchPoint t θ r v)) := by
    rw [← fderiv_patch (fderiv ℝ f)]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun v => fderiv ℝ f (patchPoint t θ r v)) r) v
  fin_cases m <;> simp [jetOf, jetOrder, h1, h2] <;> ring
end dilation

/-- **The conjugated Jacobi operator of the surface with the chart `Y`** on the height `u`, at the point `p` of the coordinate plane. -/
def chartJacobi (Y : ℝ × ℝ → ExteriorAmbient) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  conjJacobi (entries (jetOf Y) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)) p) fun m => smoothJet u m p

/-- **The operator in a patch.** -/
theorem chartJacobi_patch (Y : ℝ × ℝ → ExteriorAmbient) (u : ℝ × ℝ → ℝ) (t θ : ℝ) {r : ℝ} (hr : 0 < r) (v : ℝ × ℝ) :
    conjJacobi (entries (jetOf fun v => Y (patchPoint t θ r v)) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y (patchPoint t θ r v))) v)
      (fun m => patchJet t θ r u m v) = chartJacobi Y u (patchPoint t θ r v) :=
  conjJacobi_dilate hr (fun k j => jetOf_patch Y t θ r k j.succ v)
    (fun j => jetOf_patch (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v))) t θ r 0 j v) _


end Steklov.Realization.Analytic
