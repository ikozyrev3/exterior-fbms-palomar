module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.ArticleStackingChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! The actual boundary curves of the physical stacking sheets.

The curve of a sheet is its outer auxiliary graph over the circle
`t = artanh (4/5)`. The field is singular at the centres, so all regularity is
stated on the angles retained by the cuts: there the curves are continuous,
jointly injective over all sheets, and lie on the unit sphere. These are the
curve hypotheses of `DistinctRibbon.stacking_boundary_count`. -/

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The outer sheet over the boundary circle of the base annulus. -/
def stackBoundaryCurve (u : stackCylinder → ℝ) (θ : Real.Angle) : ExteriorAmbient :=
  outerSheet (4/5) u (boundaryCylinderPoint (4/5) θ)

/-- Boundary angles whose cylinder point is retained. -/
def retainedAngles (D : Set stackCylinder) : Set Real.Angle :=
  boundaryCylinderPoint (4/5) ⁻¹' D

theorem boundaryCylinderPoint_continuous (c : ℝ) :
    Continuous fun θ : Real.Angle => boundaryCylinderPoint c θ :=
  continuous_const.prodMk continuous_id

section Embedding

variable {J : Type} {u : J → stackCylinder → ℝ} {D : J → Set stackCylinder}

theorem stackBoundaryCurve_continuousOn
    (h : IsClosedEmbedding (fun x : Σ i, ↥(D i) => outerSheet (4/5) (u x.1) x.2.val)) (i : J) :
    ContinuousOn (stackBoundaryCurve (u i)) (retainedAngles (D i)) := by
  have hc : ContinuousOn (outerSheet (4/5) (u i)) (D i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he := h.continuous.comp (continuous_sigmaMk (σ := fun j => ↥(D j)) (i := i))
    exact he
  have hp : MapsTo (fun θ : Real.Angle => boundaryCylinderPoint (4/5) θ)
      (retainedAngles (D i)) (D i) := fun _ hx => hx
  exact ContinuousOn.comp hc (boundaryCylinderPoint_continuous (4/5)).continuousOn hp

theorem stackBoundaryCurve_jointly_injective
    (h : IsClosedEmbedding (fun x : Σ i, ↥(D i) => outerSheet (4/5) (u x.1) x.2.val))
    {i j : J} {θ φ : Real.Angle} (hθ : θ ∈ retainedAngles (D i)) (hφ : φ ∈ retainedAngles (D j))
    (e : stackBoundaryCurve (u i) θ = stackBoundaryCurve (u j) φ) : i = j ∧ θ = φ := by
  have H := h.injective (a₁ := ⟨i,⟨_,hθ⟩⟩) (a₂ := ⟨j,⟨_,hφ⟩⟩) e
  refine ⟨congrArg Sigma.fst H,?_⟩
  exact congrArg (fun x : Σ i, ↥(D i) => x.2.val.2) H

end Embedding

/-- On the retained boundary angles every physical stacking sheet lies on the
unit sphere, uniformly for small `τ`. -/
theorem stackBoundaryCurve_sphere (n : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ k ∈ Finset.Icc 1 (m+2),
      ∀ θ ∈ retainedAngles (stackBase a (m+2) (Real.sqrt τ) k),
        ‖stackBoundaryCurve (u k) θ‖ = 1 := by
  obtain ⟨ε,hε,sph⟩ := outerSheet_sphere
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_physical_small n m (half_pos hε),self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-12))]
    with τ small ht ht1 hlog
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k hk θ hθ
  have et := stacking_exp_neg_abs_log τ ht ht1
  have hl : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
  have sub := stackBase_retained a ht ht1 hl hθ
  have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
    et.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have keep : boundaryCylinderPoint (4/5) θ ∈
      stackRetained (m+2) (stackingHeightSourceCount n) a τ k :=
    ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs et data
  have := stackSize_pos n m
  have bd := (stack_relative ht ht1.le (by positivity) bm k (ba k hk) _ keep).2
  rw [stack_centre_unit,mul_one] at bd
  exact sph (by norm_num) (by norm_num) _ θ (by linarith [bd.trans small])

/-- The three curve facts for the actual cut sheets of the physical stacking,
for all offsets and slopes of the cut frames. -/
theorem stack_physical_boundary_curves (N : ℕ → ℕ) (m : ℕ) {q C d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N m), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N m v z.2.1 d →
      stackingPhysicalNormalizedEndData N m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N m v z) |Real.log τ|
      let angle := stackingPhysicalAngle N m v z
      let u := fun i : Fin (m+2) => stackingSheetField (m+2) (stackingHeightSourceCount N) angle
        (stackingPhysicalWaist N m v q τ z) α (i.val+1)
      ∀ (offset slope : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ),
      let D := fun i : Fin (m+2) => stackCut angle offset slope (m+2) (Real.sqrt τ) (i.val+1) (u i)
      (∀ i, ContinuousOn (stackBoundaryCurve (u i)) (retainedAngles (D i))) ∧
      (∀ i j, ∀ θ ∈ retainedAngles (D i), ∀ φ ∈ retainedAngles (D j),
        stackBoundaryCurve (u i) θ = stackBoundaryCurve (u j) φ → i = j ∧ θ = φ) ∧
      ∀ i, ∀ θ ∈ retainedAngles (D i), ‖stackBoundaryCurve (u i) θ‖ = 1 := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stackCut_geometry (E := Fin 0) (C := C) N m hq hq1 hd,
    stackBoundaryCurve_sphere N m,self_mem_nhdsWithin,
    h.eventually_lt_const (Real.exp_pos (-C))] with τ geo sph ht small
  change 0 < τ at ht
  have hs : C < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr small,neg_le_abs (Real.log τ)]
  intro v z hz sep data α angle u offset slope D
  have emb := (geo v z hz sep data offset slope).2.1
  exact ⟨stackBoundaryCurve_continuousOn emb,
    fun i j θ hθ φ hφ e => stackBoundaryCurve_jointly_injective emb hθ hφ e,
    fun i θ hθ => sph v q z hq hq1 (hz.trans hs) data _
      (Finset.mem_Icc.mpr (by omega)) θ hθ.1⟩

end SteklovLean.Realization.Finite.BridgeScale

namespace SteklovLean.Realization.Finite.DistinctRibbon
open BridgeScale

variable {N K : ℕ} {a : Fin (K + 1) ↪ Fin (N + 1)} {e : Equiv.Perm (Fin (K + 1))}
  {uL uR : Bool → Fin (N + 1) → ℝ} {zL zR : Bool → Fin (K + 1) → ℝ}


end SteklovLean.Realization.Finite.DistinctRibbon
