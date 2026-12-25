module

public import SteklovLean.Realization.Finite.InitialStackOuter
public import SteklovLean.Realization.Finite.StackFreeBoundary
public import SteklovLean.Realization.Finite.StackGapNeumann

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The constructed stackings have free boundary

`stacking_data_free` derives the orthogonality at the unit sphere from the data of the construction. In
`stacking_surface_free` one family of surfaces has the topology of the pregluing, the free boundary and the bound of the
initial error.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- **The free boundary from the data of the construction**, for all sufficiently small `τ`. -/
theorem stacking_data_free (n : ℕ → ℕ) (m : ℕ) {q C d A r₀ δ₀ β A₁ : ℝ} {W : Plane → Plane} {χ : ℝ → ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (y : StackingNormalizedHeightInput n m),
      ‖y.2.2‖ < C → stackingPhaseMetricSeparated n m v y.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| y →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
        (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ),
        let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
          (stackGap W (m+2) a s α i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ ∧
          (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ (D i j).hasNormal ρ) →
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
          (stackMiddleGraph W (m+2) r₀ a s α (o i j) (p i j) i j (E i j) ∧
            halfInnerData A r₀ τ (s i j) (stackGapSlope (m+2) a s α i j) β (E i j)
              (stackGap W (m+2) a s α i j) ∧
            InitialError.halfOuterData A₁ τ β (E i j) (stackGap W (m+2) a s α i j) (O i j)) ∧
          ∃ g₁ g₂ : Plane → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (m+2) ρ i) g₁ (O i j (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (m+2) ρ (i+1)) g₂ (O i j 1)) →
        freeBoundary (stackSurface a o p (m+2) ρ u D) := by
  obtain ⟨S,ε,C₂,hS,⟨hε,hε1⟩,hC₂,bridges⟩ := stacking_bridges hc he hs hn hm (A := A) hr₀ hβ hβ1
  obtain ⟨r₁,hr₁,gap⟩ := stack_gap_neumann hW hd
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [bridges,self_mem_nhdsWithin,
    stacking_free_boundary n m (α := β) (S := S) (ε := ε) hq hq1 hC hd hA hS.le hε hε1,
    hrt.eventually_lt_const (show 0 < r₀/4 by positivity),hrt.eventually_lt_const (show 0 < r₁/4 by positivity)]
    with τ bridges ht free hρ₀ hρ₁ v y hY sep data α a s u o p ρ E O D V T
  change 0 < τ at ht
  change ρ < _ at hρ₀ hρ₁
  refine free v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1)
    (fun i hi j => (T i hi j).2) (C₂*(τ^2*|Real.log τ|^2)) (fun i hi j => ?_) (fun i hi j t ht' => ?_) (fun i hi j t t0 ht' => ?_)
  · have in₁ := (T i hi j).1.2.1
    refine ⟨?_,in₁.2.2.2.1,bridges _ _ _ _ in₁ (O i j)⟩
    obtain ⟨⟨k,t,mg⟩,_⟩ := in₁
    exact heightsRegular_of (Real.sqrt_pos.mpr ht) (by linarith) (mg β hβ hβ1) (V i hi j).2.2
  · obtain ⟨⟨_,_,_,_,_,_,neu⟩,⟨⟨k,t',mg⟩,_⟩,_⟩ := (T i hi j).1
    have m₀ : ((0,t) : Plane) ∈ ball (0:Plane) r₀ := by
      rw [mem_ball_zero_iff]; simpa [Prod.norm_def] using ht'.trans (by linarith)
    exact ⟨((mg β hβ hβ1).smooth.contDiffAt (isOpen_ball.mem_nhds m₀)).of_le (by simp),neu t (ht'.trans (by linarith))⟩
  · exact gap n m v y s α sep i (Finset.mem_Ioo.mp hi) j t t0 (ht'.trans (by linarith))


end SteklovLean.Realization.Finite.StackOuter
