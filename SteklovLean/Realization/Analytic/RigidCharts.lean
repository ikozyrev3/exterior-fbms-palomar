module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import SteklovLean.Realization.Analytic.CutCoefficients
public import SteklovLean.Realization.Analytic.NeckActualOperator

@[expose] public section

/-! **The operators of a chart do not change under rigid motions.** The conjugated Jacobi operator and the auxiliary conormal of the chart `P + Q Y`, with the conformal factor read in space, are those of `Y` with the placed factor
`neckFactor P Q Y`. The necks are described in the second way in `PieceDifferences.Reads` and in the first way in the theorems on continuity. -/
noncomputable section
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Filter Jets Metric
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A product of two triple products is a Gram determinant. -/
theorem trip_mul (a : Entry → ℝ) (i j : Fin 5) : trip a i * trip a j =
    dot a i j * (dot a 0 0 * dot a 1 1 - dot a 0 1 * dot a 0 1) - dot a i 0 * (dot a j 0 * dot a 1 1 - dot a 0 1 * dot a j 1) + dot a i 1 * (dot a j 0 * dot a 0 1 - dot a 0 0 * dot a j 1) := by
  simp only [trip, dot]; ring

/-- The conjugated Jacobi operator depends on the inner products of the derivatives and on the factor only. -/
theorem conjJacobi_congr_dot {a b : Entry → ℝ} (h : ∀ i j, dot a i j = dot b i j) (h' : ∀ j, a (.inr j) = b (.inr j)) (u : Fin 6 → ℝ) : conjJacobi a u = conjJacobi b u := by
  have g : gdet a = gdet b := by simp only [gdet, h]
  have e1 : i11 a = i11 b := by simp only [i11, h, g]
  have e2 : i12 a = i12 b := by simp only [i12, h, g]
  have e3 : i22 a = i22 b := by simp only [i22, h, g]
  have c1 (i) : chr1 a i = chr1 b i := by simp only [chr1, h, e1, e2]
  have c2 (i) : chr2 a i = chr2 b i := by simp only [chr2, h, e2, e3]
  have r : recip a = recip b := by simp only [recip, h']
  have t (i j) : sff a i * sff a j = sff b i * sff b j := by
    have := (trip_mul a i j).trans ((by simp only [h] : _ = _).trans (trip_mul b i j).symm)
    simp only [sff, g]
    linear_combination (Real.sqrt (gdet b))⁻¹ * (Real.sqrt (gdet b))⁻¹ * this
  have n : normA a = normA b := by
    simp only [normA, e1, e2, e3]
    linear_combination (i11 b) ^ 2 * t 2 2 + 2 * i11 b * i12 b * t 2 3 + (i12 b) ^ 2 * t 3 3 + 2 * (i11 b * i12 b * t 3 2 + i11 b * i22 b * t 3 3 + i12 b * i12 b * t 4 2 + i12 b * i22 b * t 4 3) + (i12 b) ^ 2 * t 3 3 +
      2 * i12 b * i22 b * t 3 4 + (i22 b) ^ 2 * t 4 4
  simp only [conjJacobi, jacobi, h', r, e1, e2, e3, c1, c2, n]

theorem conormal_congr_dot {a b : Entry → ℝ} (h : ∀ i j, dot a i j = dot b i j) (u : Fin 6 → ℝ) : conormal a u = conormal b u := by
  have g : gdet a = gdet b := by simp only [gdet, h]
  simp only [conormal, con1, con2, i11, i12, h, g]

/-- The derivatives of a chart are turned by the rigid motion. -/
theorem jetOf_rigid (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (q : ℝ × ℝ) (j : Fin 5) :
    ∃ v : ExteriorAmbient, (∀ k, jetOf Y k j.succ q = v k) ∧ ∀ k, jetOf (fun q => P + Q (Y q)) k j.succ q = Q v k := by
  have d1 (x) : fderiv ℝ (fun q => P + Q (Y q)) x = (Q.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp (fderiv ℝ Y x) := by
    rw [fderiv_const_add]; exact Q.toContinuousLinearEquiv.comp_fderiv
  have d2 (x v v' : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q => P + Q (Y q)) x v v' = Q (fderiv ℝ (fderiv ℝ Y) x v v') := by
    have : (fderiv ℝ fun q => P + Q (Y q)) = (ContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) Q.toContinuousLinearEquiv) ∘ fderiv ℝ Y := by
      funext x; rw [d1]; rfl
    rw [this, ContinuousLinearEquiv.comp_fderiv]; rfl
  fin_cases j
  · exact ⟨fderiv ℝ Y q (1, 0), fun k => rfl, fun k => by simp [jetOf, d1]⟩
  · exact ⟨fderiv ℝ Y q (0, 1), fun k => rfl, fun k => by simp [jetOf, d1]⟩
  · exact ⟨fderiv ℝ (fderiv ℝ Y) q (1, 0) (1, 0), fun k => rfl, fun k => by simp [jetOf, d2]⟩
  · exact ⟨fderiv ℝ (fderiv ℝ Y) q (0, 1) (1, 0), fun k => rfl, fun k => by simp [jetOf, d2]⟩
  · exact ⟨fderiv ℝ (fderiv ℝ Y) q (0, 1) (0, 1), fun k => rfl, fun k => by simp [jetOf, d2]⟩

theorem dot_rigid (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (w w' : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) (i j : Fin 5) :
    dot (entries (jetOf fun q => P + Q (Y q)) w q) i j = dot (entries (jetOf Y) w' q) i j := by
  obtain ⟨v, v1, v2⟩ := jetOf_rigid P Q Y q i
  obtain ⟨x, x1, x2⟩ := jetOf_rigid P Q Y q j
  have h := Q.inner_map_map v x
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
  simp only [dot, entries, Sum.elim_inl, v1, v2, x1, x2]
  linarith

/-- **The operator of the placed chart.** -/
theorem conjJacobi_rigid (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (q : ℝ × ℝ) (u : Fin 6 → ℝ) :
    conjJacobi (chartEntries (fun q => P + Q (Y q)) q) u = conjJacobi (entries (jetOf Y) (neckFactor P Q Y) q) u :=
  conjJacobi_congr_dot (dot_rigid P Q Y _ _ q) (fun _ => rfl) u

theorem conormal_rigid (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (q : ℝ × ℝ) (u : Fin 6 → ℝ) :
    conormal (chartEntries (fun q => P + Q (Y q)) q) u = conormal (entries (jetOf Y) (neckFactor P Q Y) q) u :=
  conormal_congr_dot (dot_rigid P Q Y _ _ q) u

theorem gdet_rigid (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (w w' : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    gdet (entries (jetOf fun q => P + Q (Y q)) w q) = gdet (entries (jetOf Y) w' q) := by
  simp only [gdet, dot_rigid P Q Y w w' q]


end Steklov.Realization.Analytic
