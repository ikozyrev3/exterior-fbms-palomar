module

public import SteklovLean.Realization.Nonlinear.CollarMembership
public import SteklovLean.Realization.Nonlinear.CollarPieces
public import SteklovLean.Realization.Nonlinear.GluedEdgeChart

@[expose] public section

/-! **lem:nonlinear, first assertion: the sheets of the doublings are charts with edge.** For every family of doublings the glued chart of a sheet, outside the disks of radius `R = 5√τ/2` around the centres, is a chart with edge of the constructed surface;
the lower bound of its derivative is a fixed multiple of the conformal factor `λ(t)`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem doubling_sheet_edgeChart {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ P : U ⊕ W → Set ExteriorAmbient, doublingSetting A τ d P → nearCentres A τ d → sheetExterior A τ d → (∀ X ∈ doublingSurface A τ d P, 1 ≤ ‖X‖) →
      ∀ (i : Fin 2) {J : Type} [Finite J] (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ → ∀ (Z : J → ℂ → ExteriorAmbient) (ε : ℝ), ε ≤ 1 / 20 → CollarPieces ε c R t θ (doublingOuter d τ A i) Z →
        (SheetRetained A τ e t θ i (doublingSurface A τ d P) → (∀ j, 0 < annulusRadius c (t j)) → CentresApart (5 * Real.sqrt τ) t θ (fun j => annulusRadius c (t j)) →
          ∀ j, ∀ y : ℂ, (t j = Real.artanh c → y ∈ side true) → 17 / 20 * R ≤ ‖y‖ → ‖y‖ < 7 / 4 * R → Z j y ∈ doublingSurface A τ d P) →
        ∀ q : ℝ × ℝ, Real.artanh c ≤ q.1 → (∀ j, R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) →
          EdgeChart (doublingSurface A τ d P) {q | Real.artanh c ≤ q.1} (1, 0) (m * annulusRadius c q.1) (gluedChart R t θ (fun j => annulusRadius c (t j)) (doublingOuter d τ A i) Z) q := by
  obtain ⟨m, hm, away⟩ := doubling_sheets_away DF
  obtain ⟨ε₁, hε₁, seam⟩ := DF.seam
  refine ⟨min m (1 / 2), lt_min hm (by norm_num), ?_⟩
  filter_upwards [away, seam, DF.waist, waist_power DF.pos (show 0 < min (ε₁ / 15) (1 / 10) by positivity) 0 0, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d away seam wv small hd hd1 A v₀ hA c τ R P set N ext out i J _ e t θ marks Z ε hε pieces mem
  change 0 < d at hd
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sm := small v₀ (wv A v₀ hA)
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have s1 := sm.trans (min_le_left _ _)
  have s2 := sm.trans (min_le_right _ _)
  have low (j : J) : 1 / 2 ≤ annulusRadius c (t j) := by
    have h : Real.artanh c ≤ t j := by rw [marks.height j]; exact (seamPole A (e j)).1.2
    have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hcc.1.le
    have b := annulusRadius_boundary hcc.1 hcc.2
    refine (c2.trans_eq b.symm).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans h)]; exact h)) (neckScale_pos hcc.1 hcc.2).le
  have pos (j : J) : 0 < annulusRadius c (t j) := by linarith [low j]
  obtain ⟨ret, far⟩ := away A v₀ hA P set N ext i e t θ marks
  have gap := seam A v₀ hA
  exact glued_edgeChart c2 hcc.2 hε (by positivity) (doublingOuter_periodic A i) (fun j => by linarith [low j]) (marks.apart gap low (by positivity) (by linarith)) out far
    (fun j => (pieces j).1) (fun j => (pieces j).2) (mem ret pos (marks.apart gap low (by positivity) (by linarith)))


end Steklov.Realization.Nonlinear
