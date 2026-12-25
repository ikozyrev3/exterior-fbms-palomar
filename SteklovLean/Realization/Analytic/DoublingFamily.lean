module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.InitialDoublingInner
public import SteklovLean.Realization.Finite.InitialHalfWide

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.FieldChord
end SteklovLean.Realization.Finite.FieldChord
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

@[expose] public section

/-! **The two families of doublings.** The estimates for the outer sheets, the collars and the cuts of the doubling use the balanced data only through the facts collected in
`DoublingFamily`: the size of the waist and of the weights, the position and the separation of the centres, the smallness of the field between the centres and the gap at the half centres.
They hold for the data of thm:finitedoubling with forces `|F| ≤ d²` (`matched_doublingFamily`) and for the data of prop:genuszero (`genusZero_doublingFamily`). -/
noncomputable section
open Set Filter Topology
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- A family of doubling data `A` with the waist scale `τ = exp (v/d)`, for small `d`. -/
abbrev DoublingDataFamily (U W : Type) [Fintype U] [Fintype W] : Type := ∀ d : ℝ, FiniteDoublingData (realizationCriticalParameter d) U W → ℝ → Prop

/-- **What the estimates near the sheets use of the balanced data**, uniformly on the family for small `d`. All fields are properties of the finite data and of the explicit field. -/
structure DoublingFamily {U W : Type} [Fintype U] [Fintype W] (G : ℝ) (P : DoublingDataFamily U W) : Prop where
  pos : 0 < G
  waist : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → v ≤ -G
  weights : ∃ L : ℝ, 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L
  centres : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → ∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1
  above : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → ∀ i, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole i).1.1 : ℝ)
  window : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → smallWindow d (finiteDoublingWaistScale v d) 1 A
  shells : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → separateShells A (finiteDoublingWaistScale v d)
  seam : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → seamGap A ε
  wide : ∀ {α r₀ : ℝ}, 0 < α → α < 1 → 0 < r₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v, P d A v → ∀ j : W, wideHalfGap A (finiteDoublingWaistScale v d) α r₀ C j

/-- The data of the construction with a force `F`, `|F| ≤ d²`, and the waist scale at `F = 0`. -/
def matchedFamily (γ b : ℕ) [NeZero γ] [NeZero b] : DoublingDataFamily (ZMod γ) (ZMod b) := fun d A v =>
  (∃ (F : IndependentDoublingForces γ b) (z : AdmissibleCriticalDoublingCoordinates γ b d), ‖F‖ ≤ d ^ 2 ∧ z.val = input γ b (branchRadius γ b) d F ∧ A = referenceData γ b d z) ∧
    v = doublingVarsigma (input γ b (branchRadius γ b) d 0)

/-- The data of prop:genuszero. -/
def genusZeroFamily (b : ℕ) [NeZero b] : DoublingDataFamily (Fin 0) (ZMod b) := fun d A v => A = genusZeroNativeData b d ∧ v = -genusZeroGamma b

theorem matched_doublingFamily (γ b : ℕ) [NeZero γ] [NeZero b] : DoublingFamily (doublingSourceGamma γ b / 2) (matchedFamily γ b) := by
  obtain ⟨L, hL, win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨half_pos (doublingSourceGamma_pos γ b), ?_, ⟨L, hL, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [win] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact (h F hF z hz).1
  · filter_upwards [win] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact ⟨(h F hF z hz).2.1, (h F hF z hz).2.2.1, (h F hF z hz).2.2.2.1⟩
  · filter_upwards [matched_centres γ b] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact h F hF z hz
  · filter_upwards [win] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact (h F hF z hz).2.2.2.2.1
  · filter_upwards [win] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact (h F hF z hz).2.2.2.2.2.2.2.2.1
  · filter_upwards [win] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact (h F hF z hz).2.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨ε, hε, -, seam⟩ := matched_seam_gap γ b
    refine ⟨ε, hε, ?_⟩
    filter_upwards [seam] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact (h F hF z hz).1
  · intro α r₀ ha ha1 hr
    obtain ⟨C, hC, wide⟩ := wide_half_gap γ b ha ha1 hr
    refine ⟨C, hC, ?_⟩
    filter_upwards [wide] with d h
    rintro _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩
    exact h F hF z hz

theorem genusZero_doublingFamily (b : ℕ) [NeZero b] : DoublingFamily (genusZeroGamma b) (genusZeroFamily b) := by
  refine ⟨genusZeroGamma_pos b, .of_forall ?_, ⟨|(-genusZeroGamma b)| + b + 1, by positivity, ?_⟩, .of_forall fun d A v _ i => i.elim0, .of_forall fun d A v _ i => i.elim0, ?_, ?_, ?_, ?_⟩
  · rintro d _ _ ⟨rfl, rfl⟩
    exact le_rfl
  · filter_upwards [(genusZeroBackground_tendsto b).abs.eventually_lt_const (show |(-genusZeroGamma b)| < |(-genusZeroGamma b)| + b + 1 by linarith [Nat.cast_nonneg (α := ℝ) b])] with d h
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨h.le, ?_, ?_⟩
    · simp only [genusZeroNativeData, abs_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      linarith [abs_nonneg (-genusZeroGamma b)]
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
  · filter_upwards [genusZero_window_height b one_pos one_pos] with d h
    rintro _ _ ⟨rfl, rfl⟩
    exact h.2.2
  · filter_upwards [genusZero_rimIncidence b] with d h
    rintro _ _ ⟨rfl, rfl⟩
    exact h.1
  · obtain ⟨ε, hε, -, seam⟩ := genusZero_seam_gap b
    refine ⟨ε, hε, ?_⟩
    filter_upwards [seam] with d h
    rintro _ _ ⟨rfl, rfl⟩
    exact h.1
  · intro α r₀ ha ha1 hr
    obtain ⟨C, hC, wide⟩ := genusZero_wide_gap b ha ha1 hr
    refine ⟨C, hC, ?_⟩
    filter_upwards [wide] with d h
    rintro _ _ ⟨rfl, rfl⟩
    exact h


end Steklov.Realization.Analytic
