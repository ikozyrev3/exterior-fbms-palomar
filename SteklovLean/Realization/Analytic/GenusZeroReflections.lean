module

public import SteklovLean.Realization.Analytic.BrokenReflection
public import SteklovLean.Realization.Analytic.GenusZeroInstance

@[expose] public section

/-! **prop:matrixzero: the dihedral symmetry of the doubling with genus zero.** The reflection through the half centre `k` maps the centre `j`
to `2k - j` mod `b`. These reflections commute with `𝒜₀`, and on the invariant subspace all first-mode source coefficients and gauges vanish. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_e0b2d050_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The reflection through the vertex `k` of the regular polygon: `j ↦ 2k - j` mod `b`. -/
def polygonReflect {b : ℕ} (k j : Fin b) : Fin b := ⟨(2 * k.val + (b - j.val)) % b, Nat.mod_lt _ (Fin.pos k)⟩

theorem polygonReflect_angle {b : ℕ} (k j : Fin b) : articleRegularPolygonAngle b (polygonReflect k j) =
    articleRegularPolygonAngle b k + articleRegularPolygonAngle b k - articleRegularPolygonAngle b j := by
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have h1 : ((2 * k.val + (b - j.val)) % b : ℕ) + b * ((2 * k.val + (b - j.val)) / b) = 2 * k.val + (b - j.val) := Nat.mod_add_div _ _
  change ((2 * Real.pi * (((2 * k.val + (b - j.val)) % b : ℕ) : ℝ) / b : ℝ) : AddCircle (2 * Real.pi)) = _
  generalize (2 * k.val + (b - j.val)) % b = m at h1 ⊢
  generalize (2 * k.val + (b - j.val)) / b = n at h1
  have h2 : (m : ℝ) = 2 * k.val + (b - j.val) - b * n := by
    have h3 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub j.isLt.le] at h3
    linarith
  unfold articleRegularPolygonAngle
  rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
  have e : 2 * Real.pi * (m : ℝ) / b = 2 * Real.pi * k.val / b + 2 * Real.pi * k.val / b - 2 * Real.pi * j.val / b +
      ((1 - n : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [h2]
    push_cast
    field_simp
    ring
  rw [e, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem polygonReflect_invol {b : ℕ} (k j : Fin b) : polygonReflect k (polygonReflect k j) = j := by
  refine articleRegularPolygonAngle_injective (Fin.pos k) ?_
  rw [polygonReflect_angle, polygonReflect_angle]
  abel

theorem polygonReflect_self {b : ℕ} (k : Fin b) : polygonReflect k k = k := by
  refine articleRegularPolygonAngle_injective (Fin.pos k) ?_
  rw [polygonReflect_angle]
  abel

theorem reflect_angle {b : ℕ} {θH : Fin b → ℝ} (hθ : ∀ j, (θH j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j) (k j : Fin b) :
    (θH (polygonReflect k j) : AddCircle (2 * Real.pi)) = ((θH k + θH k - θH j : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.coe_sub, AddCircle.coe_add, hθ, hθ, hθ, polygonReflect_angle]

/-- **The dihedral symmetry of the data of prop:genuszero.** -/
theorem genusZero_isBrokenReflection {b : ℕ} (hb : 1 ≤ b) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ)
    (θH : Fin b → ℝ) (hθ : ∀ j, (θH j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j) (M : Matrix (Fin 0 ⊕ Fin b) (Fin 0 ⊕ Fin b) ℝ)
    (κ : Bool → Fin 0 ⊕ Fin b → ℝ) (G : Bool → (Fin 0 ⊕ Fin b → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin b → ℝ)) (k : Fin b) :
    IsBrokenReflection (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e))
      (fun i : Bool => (doublingSheetData hd0 hd tF θF θH M).toSheet (κ i) (G i)) (doublingEquiv b) (polygonReflect k) (fun _ => θH k + θH k)
      (fun _ => polygonReflect k) where
  length _ := rfl
  sheet _ :=
    { no_full := rfl
      angle := reflect_angle hθ k
      invol := polygonReflect_invol k }
  compat _ _ := rfl


end Steklov.Realization.Analytic
