module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Assembly.SheetGraph
public import SteklovLean.Realization.Flux.SheetRegion

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Embedding
end SteklovLean.Realization.Embedding

@[expose] public section

/-! # Convergence of the sheets of the stackings to the critical annulus

Away from the limits of the marks every sheet of the minimal stacking is a graph over `𝒞_{4/5}` that converges to `𝒞_{4/5}` in `C^{2,α}`, up to
the free boundary. The estimates of the second derivatives of the height on the sheets are the hypothesis `sheetHeights`. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter Metric Function
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Embedding SteklovLean.Realization.Flux

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)


/-- The distance to a mark is comparable to the separation of the parameters. -/
theorem region_distance {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {ell k : ℕ} {r : ℝ} {x : Plane}
    (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) r) (j : stackMarks ell N k) {t : ℝ} (ht : x.1 ≤ t) :
    r ≤ 8*centreDistance (stackCentre a j) (cylinderPoint T₀ (t,x.2)) := by
  have h := ambient_chord_lower stack_neck (stackCentre a j) (cylinderPoint T₀ (t,x.2))
  refine le_trans ?_ h
  have e : ((-markAngle a j+x.2 : ℝ) : Real.Angle) =
      HSub.hSub (α := Real.Angle) (β := Real.Angle) (cylinderPoint T₀ (t,x.2)).2 (a j.1.val.val j.2) := by
    change ((-(a j.1.val.val j.2).toReal+x.2 : ℝ) : Real.Angle) = (x.2 : Real.Angle)-_
    rw [Real.Angle.coe_add,Real.Angle.coe_neg,Real.Angle.coe_toReal]
    abel
  have h₂ := hx.2 j
  rw [e] at h₂
  refine h₂.trans (add_le_add ?_ le_rfl)
  rw [cylinderPoint_eq (hx.1.trans ht)]
  exact (sub_le_sub_right ht _).trans (le_abs_self _)

theorem region_sheet {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell k : ℕ} {f : stackCylinder → ℝ}
    {r ρ : ℝ} (hρ : 0 < ρ) (hr : 128*ρ < r) {x : Plane} (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) r) :
    x ∈ sheetRegion a o p ell ρ k f := by
  refine ⟨hx.1,fun t ht j => ?_⟩
  have := region_distance hx j ht
  exact ⟨by linarith,fun h => by linarith⟩

/-- **The second derivatives of the height on the sheets** (proved in `stackingHeightsSharp_all`): at the distance `r` from the marks `v`,
outside the bridges of size `ρ`, and in bounded sets of the parameters `(t,θ)`, the `C^{2,α}` norm of the height `w ∘ X` is at most `K(r) μ`. This is a part of the weighted
`C^{2,α}` estimate of thm:existence. -/
def sheetHeights {J : Type} (α : ℝ) (v : J → ℝ) (X : Plane → E3) (w : E3 → ℝ) (K : ℝ → ℝ) (ρ μ : ℝ) : Prop :=
  ∀ r : ℝ, 128*ρ < r → r ≤ 1 → heightJets α r (upperHalf T₀) (wallRegion v r ∩ {x | x.1 ≤ T₀+1/r}) (K r*μ) (w ∘ X)


variable {ι : Type} {l : Filter ι}


end SteklovLean.Realization.Assembly
