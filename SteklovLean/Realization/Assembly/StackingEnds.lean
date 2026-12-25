module

public import SteklovLean.Realization.Assembly.DoublingEnds
public import SteklovLean.Realization.Assembly.StackingRetained

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The pieces of a stacking form the surface.** `stacking_sheet_ends`: the edges of the sheets lie on the unit sphere, and far out the sheets are injective up to the period and disjoint. `stacking_piecesOn`: for small `τ` the charts of the necks and sheets satisfy all conditions `PiecesOn`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_a15aa523_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
private abbrev Plane := ℝ × ℝ
private abbrev E3 := ExteriorAmbient


/-- **The edge of a sheet lies on the unit sphere.** -/
theorem stackChart_rim {J : Type} {τ C : ℝ} {v : J → ℝ} {u : stackCylinder → ℝ} {Z : J → ℂ → E3} (ht : 0 < τ) (hv : MarksApart τ v) (hZ : ∀ j, CollarPiece (1 / 20) C τ (v j) u (Z j)) {q : Plane} (hq : q.1 = T₀)
    (hO : (∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (v j) q‖) → ‖outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ q)‖ = 1) (out : ∀ j, 5 / 2 * Real.sqrt τ ≤ ‖markCoord (v j) q‖) : ‖stackChart τ v u Z q‖ = 1 := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  by_cases h : ∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (v j) q‖
  · rw [stackChart_away hZ hq.ge fun j => by linarith [h j]]
    exact hO h
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [stackChart_near hv (j := j) (by linarith)]
    have re : (markCoord (v j) q).re = 0 := by
      change 4 / 5 * (q.1 - T₀) = 0
      rw [hq, sub_self, mul_zero]
    exact ((hZ j).1.2 _ re (by linarith [out j]) (by linarith)).1

/-- Far out every point belongs to the kept part of the sheet. -/
theorem stack_kept_far {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (u : stackCylinder → ℝ) :
    ∃ b : ℝ, ∀ q : Plane, b < q.1 → StackOuter.cylinderPoint T₀ q ∈ stackCut a o p ell ρ k u := by
  have K := stackCut_cocompact (k := k) (ell := ell) a o p hρ u
  obtain ⟨b, hb⟩ := (K.image (continuous_subtype_val.comp continuous_fst)).bddAbove
  refine ⟨b, fun q h1 => ?_⟩
  by_contra n
  have h : max T₀ q.1 ≤ b := hb ⟨StackOuter.cylinderPoint T₀ q, subset_closure n, rfl⟩
  linarith [le_max_right T₀ q.1]

/-- **Far out the sheets of a stacking are injective and disjoint.** -/
theorem stack_sheets_apart {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {m : ℕ} {ρ ζ : ℝ} (hρ : 0 < ρ) {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge}
    (H : ∀ k ∈ Finset.Icc 1 (m + 2), sheetSetting a o p (m + 2) ρ ζ u D k) :
    ∃ B : ℝ, ∀ (i i' : Fin (m + 2)) (q q' : Plane), B ≤ q.1 → B ≤ q'.1 → outerSheet (4 / 5) (u (i.val + 1)) (StackOuter.cylinderPoint T₀ q) = outerSheet (4 / 5) (u (i'.val + 1)) (StackOuter.cylinderPoint T₀ q') → i = i' ∧ SamePoint q q' := by
  choose b hb using fun i : Fin (m + 2) => stack_kept_far a o p (m + 2) (i.val + 1) hρ (u (i.val + 1))
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  have mem (i : Fin (m + 2)) : i.val + 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨max (B + 1) T₀, fun i i' q q' h h' e => ?_⟩
  have l1 := (le_max_left _ _).trans h
  have l2 := (le_max_left _ _).trans h'
  have m1 := hb i q (by linarith [hB ⟨i, rfl⟩])
  have m2 := hb i' q' (by linarith [hB ⟨i', rfl⟩])
  have ii : i = i' := by
    by_contra ne
    exact ((H _ (mem i)).disjoint _ (mem i') fun k => ne (Fin.ext (by omega))).le_bot ⟨mem_image_of_mem _ m1, by rw [e]; exact mem_image_of_mem _ m2⟩
  subst ii
  have k := (H _ (mem i)).embedding.injective (a₁ := ⟨_, m1⟩) (a₂ := ⟨_, m2⟩) e
  exact ⟨rfl, cylinderPoint_same ((le_max_right _ _).trans h) ((le_max_right _ _).trans h') (congrArg Subtype.val k)⟩

/-- **The rims of the sheets of the stackings.** -/
theorem stacking_sheet_rim (n : ℕ → ℕ) (m : ℕ) {C d : ℝ} (hd : 0 < d) {q₀ : ℝ} (hq : 0 < q₀) (hq1 : q₀ ≤ 1) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 4 ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q₀ τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q₀ ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q₀ τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount n i) → StackHalfBridge, ∀ k, sheetSetting a o p (m + 2) (Real.sqrt τ) ζ u D k →
        ∀ y : Plane, y.1 = T₀ → (∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (markAngle (ell := m + 2) (k := k) a j) y‖) → ‖outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ y)‖ = 1 := by
  obtain ⟨ζ, μ, hζ, hζ1, -, ret⟩ := stacking_sheets_retained n m (C := C) hd hq hq1
  obtain ⟨κ, hκ, sphere⟩ := stack_sheet_exterior
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨ζ, hζ, hζ1, ?_⟩
  filter_upwards [ret, stack_sheet_size n m hκ, lt.eventually_gt_atTop C, self_mem_nhdsWithin] with τ ret size lg (ht : 0 < τ) v z hz sep data β a s u o p D k set y hy far
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have mem := (ret v z hz sep data D k set).1 y hy.ge (fun j => by linarith [far j]) fun j => .inl (by linarith [far j])
  refine (sphere _ _ (size v q₀ z hq hq1 (hz.trans lg) data k set.mem _ mem.1)).2.mpr ?_
  change max T₀ y.1 = T₀
  rw [hy, max_self]


end SteklovLean.Realization.Assembly
