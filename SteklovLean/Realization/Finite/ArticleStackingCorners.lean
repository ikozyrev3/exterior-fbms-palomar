module

public import SteklovLean.Realization.Finite.ArticleStackingCollarGraph
public import SteklovLean.Realization.Finite.ArticleStackingRectangles

@[expose] public section

/-! With the actual sheet graphs as outer data, the corners of the half-bridge
rectangles lie on the retained rims of the two adjacent sheets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

theorem edge_radius_mem {ρ : ℝ} (hρ : 0 < ρ) (side : Bool) :
    ((0,sideSign side * (4*ρ)) : ℝ × ℝ) ∈ halfAnnulus ρ := by
  have hr : ray (sideAngle side) (4*ρ) = (0,sideSign side * (4*ρ)) := by
    cases side <;> simp [ray,sideAngle,edgeAngle,neg_div,sideSign]
  have h := collarRay_mem hρ (sideAngle side)
  change ray (sideAngle side) (4*ρ) ∈ _ at h
  rwa [hr] at h

theorem stackSheetGraph.corner_mem {ell k : ℕ} {n : ℕ → ℕ}
    {a : (i : ℕ) → Fin (n i) → Real.Angle} {o s : (i : ℕ) → Fin (n i) → ℝ} {ρ : ℝ}
    {f : stackCylinder → ℝ} (J : stackMarks ell n k)
    {g : ℝ × ℝ → stackCylinder} {h : ℝ × ℝ → ℝ} (hρ : 0 < ρ)
    (G : stackSheetGraph (a J.1.val.val J.2) (o J.1.val.val J.2) (s J.1.val.val J.2) ρ f
      (stackBase a ell ρ k) g h)
    (sep : ∀ l, l ≠ J → 31*ρ ≤ centreDistance (stackCentre a l) (stackCentre a J))
    (D : StackHalfBridge) (sign : ℝ) (hD : D.outer sign = h) (side : Bool) :
    D.corner ρ (a J.1.val.val J.2) (o J.1.val.val J.2) (s J.1.val.val J.2) side sign ∈
      stackBoundaryCurve f '' retainedAngles (stackCut a o s ell ρ k f) := by
  let y : ℝ × ℝ := (0,sideSign side * (4*ρ))
  have hy : y ∈ halfAnnulus ρ := edge_radius_mem hρ side
  have hs : (sideSign side)^2 = 1 := by cases side <;> norm_num [sideSign]
  have hm := G.cut_mem hρ sep hy (by
    change (4*ρ)^2 ≤ (0:ℝ)^2 + (sideSign side * (4*ρ))^2
    rw [mul_pow (sideSign side),hs]
    linarith)
  have e := G.rim y hy rfl
  refine ⟨(g y).2,?_,?_⟩
  · change boundaryCylinderPoint (4/5) (g y).2 ∈ stackCut a o s ell ρ k f
    rwa [← e]
  change outerSheet (4/5) f (boundaryCylinderPoint (4/5) (g y).2) = _
  rw [← e,← G.graph y hy]
  unfold StackHalfBridge.corner
  rw [hD]

/-- The actual sheet graphs at each half centre, usable as outer data: ordered,
continuous, of height at most `ρ`, and with corners on the retained rims. -/
theorem stack_adjacent_corners (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N M), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < M+2 → ∀ j, ∃ outer : ℝ → ℝ × ℝ → ℝ,
        (∀ sign, ContinuousOn (outer sign) (halfAnnulus ρ) ∧
          ∀ y ∈ halfAnnulus ρ, |outer sign y| ≤ ρ) ∧
        (∀ y ∈ halfAnnulus ρ, outer (-1) y < outer 1 y) ∧
        (∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            (outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            (outer 1)) ∧
        ∀ D : StackHalfBridge, D.outer = outer → ∀ side,
          D.corner ρ (a i j) (o i j) (p i j) side (-1) ∈
            stackBoundaryCurve (u i) '' retainedAngles (stackCut a o p (M+2) ρ i (u i)) ∧
          D.corner ρ (a i j) (o i j) (p i j) side 1 ∈
            stackBoundaryCurve (u (i+1)) ''
              retainedAngles (stackCut a o p (M+2) ρ (i+1) (u (i+1))) := by
  obtain ⟨κ,hκ,graphs⟩ := stack_adjacent_graphs (C := C) N M hq hq1 hd
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [graphs,stackFactor_small N M hκ,stack_middle_slope N M hd hκ,
    self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (Real.exp_pos (-C)),h.eventually_lt_const (by positivity : 0 < d/3),
    hr.eventually_lt_const (by positivity : 0 < d/200)]
    with τ G small slope ht ht1 hC hτd hρd
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ i hi j
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < d/200 at hρd
  have hs : C < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hC,neg_le_abs (Real.log τ)]
  have hb : |o i j| ≤ κ*ρ :=
    (stack_middle_bound hq hq1 ht ht1 (hz.trans hs) sep (by linarith : 3*τ ≤ d) data i hi j).1.trans
      small
  have hp : |p i j| ≤ κ*ρ := (slope w q z hq hq1 (hz.trans hs) sep data i hi j).2
  obtain ⟨g₁,g₂,h₁,h₂,G₁,G₂,ord⟩ := G w z hz sep data i hi j (o i j) (p i j) hb hp
  have n1 : ((-1:ℝ) < 0) := by norm_num
  have n2 : ¬ ((1:ℝ) < 0) := by norm_num
  let outer : ℝ → ℝ × ℝ → ℝ := fun t => if t < 0 then h₁ else h₂
  have e₁ : outer (-1) = h₁ := ite_eq_left n1
  have e₂ : outer 1 = h₂ := ite_eq_right n2
  refine ⟨outer,?_,by rw [e₁,e₂]; exact ord,⟨g₁,g₂,by rw [e₁]; exact G₁,by rw [e₂]; exact G₂⟩,?_⟩
  · intro t
    by_cases ht : t < 0
    · rw [show outer t = h₁ from ite_eq_left ht]
      exact ⟨G₁.continuous_height,G₁.height_le⟩
    · rw [show outer t = h₂ from ite_eq_right ht]
      exact ⟨G₂.continuous_height,G₂.height_le⟩
  intro D hD side
  let J₁ : stackMarks (M+2) (stackingHeightSourceCount N) i := ⟨⟨⟨i,hi.2⟩,hi.1,Or.inr rfl⟩,j⟩
  let J₂ : stackMarks (M+2) (stackingHeightSourceCount N) (i+1) := ⟨⟨⟨i,hi.2⟩,hi.1,Or.inl rfl⟩,j⟩
  have S {k : ℕ} (J l : stackMarks (M+2) (stackingHeightSourceCount N) k) (hl : l ≠ J) :
      31*ρ ≤ centreDistance (stackCentre a l) (stackCentre a J) := by
    have := stack_marks_separated sep l J hl
    change 4/15*d ≤ centreDistance (stackCentre a l) (stackCentre a J) at this
    linarith
  exact ⟨stackSheetGraph.corner_mem (o := o) (s := p) J₁ pos G₁ (S J₁) D (-1) (by rw [hD,e₁]) side,
    stackSheetGraph.corner_mem (o := o) (s := p) J₂ pos G₂ (S J₂) D 1 (by rw [hD,e₂]) side⟩

end SteklovLean.Realization.Finite.BridgeScale
