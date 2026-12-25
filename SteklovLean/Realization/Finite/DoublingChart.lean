module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.DoublingEnds
public import SteklovLean.Realization.Finite.DoublingSeamMap
public import SteklovLean.Realization.Finite.DoublingSheetCases
public import SteklovLean.Realization.Finite.StackCurvatureExists

@[expose] public section

/-!
# Charts of a doubling

At a seam the bridge and the sheet are restrictions of one `C²` map, which is then a chart of the surface
(`seamChart.surface`). Every point of a sheet has a chart if the sheets are regular and the seams have charts
(`doubling_sheet_chart`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]
variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- A chart of a subset which is a neighbourhood in the larger set is a chart of the larger set. -/
theorem chart_enlarge {M N : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) (sub : M ⊆ N) (nb : M ∈ 𝓝[N] (Φ y)) : surfaceChart N Φ D y :=
  ⟨h.smooth,h.inj,h.convex,h.fat,h.mem,
    h.nhds.trans (le_antisymm (nhdsWithin_mono _ sub) (nhdsWithin_le_iff.mpr nb))⟩

/-- **The chart at a seam.** The map `Ψ` extends the bridge inside the radius `4ρ` and the sheet outside. -/
theorem seamChart.surface {e : U ⊕ V} {i : Fin 2} {dom : Set Plane} {κ : ExteriorAmbient → Plane}
    {g : Plane → HalfCylinder (Real.artanh c)} {F : Plane → ExteriorAmbient} (T : seamChart A τ d P e i dom κ g F)
    (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < Real.sqrt τ) (cv : Convex ℝ dom)
    (ft : (interior dom).Nonempty) {y₀ : Plane} (hy : y₀ ∈ dom) (h₀ : flatRadius y₀ = 4*Real.sqrt τ)
    {Ψ : Plane → ExteriorAmbient} (s : ContDiffAt ℝ 2 Ψ y₀) (inj : Injective (fderiv ℝ Ψ y₀))
    (inner : ∀ᶠ y in 𝓝[dom] y₀, flatRadius y ≤ 4*Real.sqrt τ → F y = Ψ y)
    (outer : ∀ᶠ y in 𝓝[dom] y₀, 4*Real.sqrt τ ≤ flatRadius y → flatRadius y ≤ 9/2*Real.sqrt τ →
      outerSheet c (doublingSheets τ d A i) (g y) = Ψ y) :
    surfaceChart (doublingSurface A τ d P) Ψ dom y₀ ∧ Ψ y₀ = F y₀ ∧
      ∀ᶠ y in 𝓝[dom] y₀, flatRadius y ≤ 4*Real.sqrt τ → F y = Ψ y := by
  have near : ∀ᶠ y in 𝓝[dom] y₀, y ∈ domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ) := by
    filter_upwards [self_mem_nhdsWithin,(flatRadius_continuous.continuousAt.eventually_const_lt
      (show 3*Real.sqrt τ < flatRadius y₀ by linarith)).filter_mono nhdsWithin_le_nhds,
      (flatRadius_continuous.continuousAt.eventually_lt_const
      (show flatRadius y₀ < 9/2*Real.sqrt τ by linarith)).filter_mono nhdsWithin_le_nhds] with y h₁ h₂ h₃
    exact ⟨h₁,h₂.le,h₃.le⟩
  have ev : seamGlue A τ d i g F =ᶠ[𝓝[dom] y₀] Ψ := by
    filter_upwards [near,inner,outer] with y hn h₁ h₂
    rcases le_total (flatRadius y) (4*Real.sqrt τ) with h | h
    · rw [seamGlue_inner h]; exact h₁ h
    · rw [T.sheet ⟨hn.1,h,hn.2.2⟩]; exact h₂ h hn.2.2
  have e₀ : seamGlue A τ d i g F y₀ = Ψ y₀ := ev.self_of_nhdsWithin hy
  refine ⟨⟨s,inj,cv,ft,hy,?_⟩,e₀.symm.trans (seamGlue_inner h₀.le),inner⟩
  rw [← Filter.map_congr ev,← e₀]
  refine le_antisymm ?_ (T.nhds H hc hc1 ⟨hy,by linarith,by linarith⟩ (by linarith))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,near.mono fun y hn => (T.inverse hn).2⟩
  exact (s.continuousAt.continuousWithinAt.congr_of_eventuallyEq ev e₀).tendsto

/-- An extension of the sheet over the rim is a chart of the surface. -/
theorem doublingSetting.sheet_chart (H : doublingSetting A τ d P) {i : Fin 2} {q : HalfCylinder (Real.artanh c)}
    {Φ : Plane → ExteriorAmbient} (hΦ : sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ)
    (inj : Injective (fderiv ℝ Φ (cylinderLift q q)))
    (n : verticalSheets A τ d i ∈ 𝓝 q ∧ outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i ∈
      𝓝[doublingSurface A τ d P] (outerSheet c (doublingSheets τ d A i) q)) :
    surfaceChart (doublingSurface A τ d P) Φ (upperHalf (Real.artanh c)) (cylinderLift q q) ∧
      Φ (cylinderLift q q) = outerSheet c (doublingSheets τ d A i) q := by
  have hy : cylinderLift q q ∈ upperHalf (Real.artanh c) := q.1.2
  have e₀ : cylinderPoint (Real.artanh c) (cylinderLift q q) = q := by
    rw [cylinderPoint_eq hy]; exact cylinderLift_coe q q
  have ev : ∀ᶠ z in 𝓝[upperHalf (Real.artanh c)] (cylinderLift q q),
      Φ z = outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) z) := by
    filter_upwards [hΦ.extends_.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
    rw [cylinderPoint_eq hz']
    exact (hz hz').symm
  refine ⟨⟨hΦ.smooth.of_le (by norm_num),inj,upperHalf_convex _,upperHalf_fat _,hy,?_⟩,?_⟩
  · exact sheet_nhds (sheet_closedEmbedding H.family i).isEmbedding hy (by rw [e₀]; exact n.1)
      (fun Y hY => .inl (mem_iUnion.mpr ⟨i,hY⟩)) (by rw [e₀]; exact n.2) ev
  · rw [ev.self_of_nhdsWithin hy,e₀]

/-- The seams at the centre `e` have charts. -/
def seamCharted (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient) (e : U ⊕ V) : Prop :=
  ∀ i : Fin 2, ∃ dom κ g F, seamChart A τ d P e i dom κ g F ∧ ∀ y ∈ dom, flatRadius y = 4*Real.sqrt τ →
    ∃ Ψ, surfaceChart (doublingSurface A τ d P) Ψ dom y ∧ Ψ y = F y

/-- The seams at the centre `e` have charts which extend the given maps `F i` of the bridge. -/
def seamChartedBy (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient) (e : U ⊕ V)
    (dom : Set Plane) (F : Fin 2 → Plane → ExteriorAmbient) : Prop :=
  ∀ i : Fin 2, ∃ κ g, seamChart A τ d P e i dom κ g (F i) ∧ ∀ y ∈ dom, flatRadius y = 4*Real.sqrt τ →
    ∃ Ψ, surfaceChart (doublingSurface A τ d P) Ψ dom y ∧ Ψ y = F i y ∧
      ∀ᶠ z in 𝓝[dom] y, flatRadius z ≤ 4*Real.sqrt τ → F i z = Ψ z

theorem seamChartedBy.charted {e : U ⊕ V} {dom : Set Plane} {F : Fin 2 → Plane → ExteriorAmbient}
    (h : seamChartedBy A τ d P e dom F) : seamCharted A τ d P e := fun i => by
  obtain ⟨κ,g,T,ch⟩ := h i
  exact ⟨dom,κ,g,F i,T,fun y hy r => (ch y hy r).imp fun _ k => ⟨k.1,k.2.1⟩⟩

/-- **Every point of a sheet has a chart.** -/
theorem doubling_sheet_chart {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    {P : U ⊕ V → Set ExteriorAmbient} (H : doublingSetting A τ d P) (N : nearCentres A τ d)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hn : 1/4 ≤ neckScale (realizationCriticalParameter d)) (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/10000000)
    (reg : sheetsRegular A τ d) (seam : ∀ e, seamCharted A τ d P e) {i : Fin 2}
    {q : HalfCylinder (Real.artanh (realizationCriticalParameter d))} (hq : q ∈ verticalSheets A τ d i) :
    ∃ Φ S y, surfaceChart (doublingSurface A τ d P) Φ S y ∧
      Φ y = outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q := by
  obtain ⟨Φ,hΦ,inj⟩ := reg i q hq
  rcases le_or_gt (realizationCriticalHeight d+2) (q.1 : ℝ) with top | top
  · exact ⟨Φ,_,_,H.sheet_chart hΦ inj (H.end_nhds N hc hc1 hn (by linarith) i top)⟩
  let X := outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i) q
  have low : (q.1 : ℝ) ≤ realizationCriticalHeight d+3 := by linarith
  by_cases far : ∀ e, centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ → 4*Real.sqrt τ < centreRadius A e X
  · refine ⟨Φ,_,_,H.sheet_chart hΦ inj (H.nhds_of_gt hc hc1 hρ (by linarith) (fun e => ⟨?_,far e⟩) (by linarith))⟩
    by_contra! h
    have h₁ := far e (by linarith)
    have h₂ := (abs_le.mp (H.distance i hq.1 low e)).2
    change ‖X-centrePoint A e‖-_ ≤ _ at h₂
    have h₃ := centreRadius_upper hc hc1 A e (X := X) (by linarith)
    linarith
  · push Not at far
    obtain ⟨e,h₁,h₂⟩ := far
    have h₃ : centreDistance (seamPole A e) q < 16*Real.sqrt τ := by
      by_contra! h
      have : 5*Real.sqrt τ ≤ centreRadius A e X := H.radius_lower hc hc1 hn hρ hρ1 i hq.1 low e h h₁
      linarith
    obtain ⟨dom,κ,g,F,T,ch⟩ := seam e i
    obtain ⟨m,eq⟩ := T.unique q hq h₃ (by rw [T.radius]; change centreRadius A e X ≤ _; linarith)
    have r : flatRadius (κ X) = 4*Real.sqrt τ := le_antisymm (by rw [T.radius]; exact h₂) m.2.1
    obtain ⟨Ψ,cΨ,eΨ⟩ := ch _ m.1 r
    refine ⟨Ψ,dom,_,cΨ,eΨ.trans ((T.rim _ m.1 r).trans ?_)⟩
    exact congrArg (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i)) eq.symm

/-- **The mean curvature of a doubling exists**, if the sheets are regular and the bridges have charts. -/
theorem doubling_curvature_exists {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    {P : U ⊕ V → Set ExteriorAmbient} (H : doublingSetting A τ d P) (N : nearCentres A τ d)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hn : 1/4 ≤ neckScale (realizationCriticalParameter d)) (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/10000000)
    (reg : sheetsRegular A τ d) (seam : ∀ e, seamCharted A τ d P e)
    (patch : ∀ e, ∀ X ∈ P e, ∃ Φ S y, surfaceChart (doublingSurface A τ d P) Φ S y ∧ Φ y = X)
    (ν : ExteriorAmbient → ExteriorAmbient) :
    ∃ h : ExteriorAmbient → ℝ, ∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (h X) := by
  refine curvature_exists (fun X hX => ?_) ν
  rcases hX with hX | hX
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
    exact doubling_sheet_chart H N hc hc1 hn hρ hρ1 reg seam hq
  · obtain ⟨e,he⟩ := mem_iUnion.mp hX
    exact patch e X he

end SteklovLean.Realization.Finite.StackOuter
