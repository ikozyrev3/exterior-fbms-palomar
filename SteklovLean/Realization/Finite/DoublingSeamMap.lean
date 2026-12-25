module

public import SteklovLean.Realization.Finite.DoublingBridgeCore
public import SteklovLean.Realization.Finite.StackSeamMap

@[expose] public section

/-!
# The seams of a doubling

Near the seam at the horizontal radius `4ρ`, `ρ = √τ`, the surface of a doubling is parametrized by the horizontal
coordinate of the bridge: by the bridge inside the radius `4ρ` and by a sheet outside. The statements hold for every
centre `e`. The coordinate `κ` has values in the half plane at a boundary centre and in the plane at a full centre;
this set is `dom`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]
variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}
  {e : U ⊕ V} {i : Fin 2} {dom : Set Plane} {κ : ExteriorAmbient → Plane}
  {g : Plane → HalfCylinder (Real.artanh c)} {F : Plane → ExteriorAmbient}

/-- The ring `r₁ ≤ |y| ≤ r₂` in the domain. -/
def domRing (dom : Set Plane) (r₁ r₂ : ℝ) : Set Plane := {y | y ∈ dom ∧ r₁ ≤ flatRadius y ∧ flatRadius y ≤ r₂}

/-- The data at the seam of the sheet `i` with the bridge at the centre `e`: `g` is the section of the sheet over
the ring outside the radius `4ρ`, and `F` is the bridge inside it. -/
structure seamChart (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient) (e : U ⊕ V)
    (i : Fin 2) (dom : Set Plane) (κ : ExteriorAmbient → Plane) (g : Plane → HalfCylinder (Real.artanh c))
    (F : Plane → ExteriorAmbient) : Prop where
  closed : IsClosed dom
  radius : ∀ X, flatRadius (κ X) = centreRadius A e X
  mem : ∀ y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ), g y ∈ verticalSheets A τ d i
  close : ∀ y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ),
    centreDistance (seamPole A e) (g y) < 16*Real.sqrt τ
  coord : ∀ y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ),
    κ (outerSheet c (doublingSheets τ d A i) (g y)) = y
  unique : ∀ q ∈ verticalSheets A τ d i, centreDistance (seamPole A e) q < 16*Real.sqrt τ →
    let y := κ (outerSheet c (doublingSheets τ d A i) q)
    flatRadius y ≤ 9/2*Real.sqrt τ → y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ) ∧ q = g y
  cont : ContinuousOn g (domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ))
  chart : ∀ y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ),
    ContinuousAt κ (outerSheet c (doublingSheets τ d A i) (g y))
  apart : ∀ f, f ≠ e → ∀ y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ),
    16*Real.sqrt τ < ‖outerSheet c (doublingSheets τ d A i) (g y)-centrePoint A f‖
  inner_mem : ∀ y ∈ domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ), F y ∈ P e
  inner_coord : ∀ y ∈ domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ), κ (F y) = y
  inner_cont : ContinuousOn F (domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ))
  inner_nhds : ∀ y ∈ domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ),
    𝓝[P e] (F y) ≤ map F (𝓝[{z | z ∈ dom ∧ flatRadius z ≤ 4*Real.sqrt τ}] y)
  rim : ∀ y ∈ dom, flatRadius y = 4*Real.sqrt τ → F y = outerSheet c (doublingSheets τ d A i) (g y)

/-- The bridge inside the radius `4ρ`, the sheet outside. -/
def seamGlue (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) (g : Plane → HalfCylinder (Real.artanh c))
    (F : Plane → ExteriorAmbient) (y : Plane) : ExteriorAmbient :=
  open Classical in if flatRadius y ≤ 4*Real.sqrt τ then F y else outerSheet c (doublingSheets τ d A i) (g y)

theorem seamGlue_inner {y : Plane} (h : flatRadius y ≤ 4*Real.sqrt τ) : seamGlue A τ d i g F y = F y := ite_eq_left h

namespace seamChart
variable (T : seamChart A τ d P e i dom κ g F)
include T

theorem sheet {y : Plane} (hy : y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
    seamGlue A τ d i g F y = outerSheet c (doublingSheets τ d A i) (g y) := by
  rcases hy.2.1.eq_or_lt with h | h
  · rw [seamGlue_inner h.ge]
    exact T.rim y hy.1 h.symm
  · exact ite_eq_right (not_le.mpr h)

/-- The coordinate inverts the map, and the values are on the surface. -/
theorem inverse {y : Plane} (hy : y ∈ domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ)) :
    κ (seamGlue A τ d i g F y) = y ∧ seamGlue A τ d i g F y ∈ doublingSurface A τ d P := by
  rcases le_total (flatRadius y) (4*Real.sqrt τ) with h | h
  · have hy' : y ∈ domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ) := ⟨hy.1,hy.2.1,h⟩
    rw [seamGlue_inner h]
    exact ⟨T.inner_coord y hy',.inr (mem_iUnion.mpr ⟨e,T.inner_mem y hy'⟩)⟩
  · have hs : y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨hy.1,h,hy.2.2⟩
    rw [T.sheet hs]
    exact ⟨T.coord y hs,.inl (mem_iUnion.mpr ⟨i,mem_image_of_mem _ (T.mem y hs)⟩)⟩

/-- The map covers the sheet near its points. -/
theorem sheet_nhds (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) {y : Plane}
    (hy : y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ)) (h : flatRadius y < 9/2*Real.sqrt τ) :
    𝓝[outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i]
        (outerSheet c (doublingSheets τ d A i) (g y)) ≤ map (seamGlue A τ d i g F) (𝓝[dom] y) := by
  let E := outerSheet c (doublingSheets τ d A i)
  let f := (verticalSheets A τ d i).domRestrict E
  have ei : IsClosedEmbedding f := sheet_closedEmbedding H.family i
  let p : verticalSheets A τ d i := ⟨g y,T.mem y hy⟩
  have e₁ : 𝓝[E '' verticalSheets A τ d i] (E (g y)) = map f (𝓝 p) := by
    rw [← range_domRestrict]
    exact (ei.isEmbedding.map_nhds_eq p).symm
  change 𝓝[E '' verticalSheets A τ d i] (E (g y)) ≤ _
  rw [e₁]
  have ck : ContinuousAt (fun q => κ (f q)) p :=
    ContinuousAt.comp (g := κ) (f := f) (T.chart y hy) ei.continuous.continuousAt
  have ek : κ (f p) = y := T.coord y hy
  have tk : Tendsto (fun q => κ (f q)) (𝓝 p) (𝓝 y) := by
    have := ck.tendsto
    rwa [ek] at this
  have near : ∀ᶠ q in 𝓝 p, centreDistance (seamPole A e) q.val < 16*Real.sqrt τ :=
    ((centreDistance_continuous hc hc1 (seamPole A e)).comp continuous_subtype_val).continuousAt.eventually_lt_const
      (T.close y hy)
  have rad : ∀ᶠ z in 𝓝 y, flatRadius z < 9/2*Real.sqrt τ := flatRadius_continuous.continuousAt.eventually_lt_const h
  intro s hs
  have hs' : ∀ᶠ z in 𝓝 y, z ∈ dom → seamGlue A τ d i g F z ∈ s := eventually_nhdsWithin_iff.mp hs
  change ∀ᶠ q in 𝓝 p, f q ∈ s
  filter_upwards [near,tk.eventually rad,tk.eventually hs'] with q h₁ h₂ h₃
  obtain ⟨m,eq⟩ := T.unique q.val q.property h₁ h₂.le
  have h₄ := h₃ m.1
  change seamGlue A τ d i g F (κ (E q.val)) ∈ s at h₄
  rw [T.sheet m,← eq] at h₄
  exact h₄

/-- The map covers the surface near its points. -/
theorem nhds (H : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) {y : Plane}
    (hy : y ∈ domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ)) (h₂ : flatRadius y < 9/2*Real.sqrt τ) :
    𝓝[doublingSurface A τ d P] (seamGlue A τ d i g F y) ≤ map (seamGlue A τ d i g F) (𝓝[dom] y) := by
  have patch (h : flatRadius y ≤ 4*Real.sqrt τ) : 𝓝[P e] (seamGlue A τ d i g F y) ≤
      map (seamGlue A τ d i g F) (𝓝[dom] y) := by
    rw [seamGlue_inner h]
    refine (T.inner_nhds y ⟨hy.1,hy.2.1,h⟩).trans ?_
    rw [Filter.map_congr (f := 𝓝[{z | z ∈ dom ∧ flatRadius z ≤ 4*Real.sqrt τ}] y) (m₁ := F)
      (m₂ := seamGlue A τ d i g F) (by
        filter_upwards [self_mem_nhdsWithin] with z hz using (seamGlue_inner hz.2).symm)]
    exact map_mono (nhdsWithin_mono _ fun z hz => hz.1)
  rcases lt_trichotomy (flatRadius y) (4*Real.sqrt τ) with h | h | h
  · have hy' : y ∈ domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ) := ⟨hy.1,hy.2.1,h.le⟩
    have nb := H.patch_nhds (e := e) (T.inner_mem y hy') (by
      rw [← T.radius,T.inner_coord y hy']; exact h.ne)
    refine le_trans ?_ (patch h.le)
    rw [seamGlue_inner h.le]
    exact nhdsWithin_le_iff.mpr nb
  · have hs : y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨hy.1,h.ge,h₂.le⟩
    have inS : seamGlue A τ d i g F y ∈ outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i := by
      rw [T.sheet hs]; exact mem_image_of_mem _ (T.mem y hs)
    have inP : seamGlue A τ d i g F y ∈ P e := by
      rw [seamGlue_inner h.le]; exact T.inner_mem y ⟨hy.1,hy.2.1,h.le⟩
    let B : Fin 2 ⊕ (U ⊕ V) → Set ExteriorAmbient :=
      Sum.elim (fun k => outerSheet c (doublingSheets τ d A k) '' verticalSheets A τ d k) P
    have nb : B (.inl i) ∪ B (.inr e) ∈ 𝓝[doublingSurface A τ d P] (seamGlue A τ d i g F y) := by
      refine two_piece_nhds (A := B) ?_ ?_ ?_
      · rintro (k | f)
        · have h := (sheet_closedEmbedding H.family k).isClosed_range
          rwa [range_domRestrict] at h
        · exact H.patch_closed f
      · rintro X (hX | hX)
        · obtain ⟨k,hk⟩ := mem_iUnion.mp hX
          exact mem_iUnion.mpr ⟨.inl k,hk⟩
        · obtain ⟨f,hf⟩ := mem_iUnion.mp hX
          exact mem_iUnion.mpr ⟨.inr f,hf⟩
      · rintro (k | f) n₁ n₂ hX
        · obtain ⟨p,hp,ep⟩ := hX
          obtain ⟨q,hq,eq⟩ := inS
          have h := H.family.injective (show verticalFamily A τ d ⟨k,⟨p,hp⟩⟩ =
            verticalFamily A τ d ⟨i,⟨q,hq⟩⟩ from ep.trans eq.symm)
          exact n₁ (congrArg Sum.inl (congrArg Sigma.fst h))
        · exact disjoint_left.mp (H.patch_disjoint fun h => n₂ (congrArg Sum.inr h)) hX inP
    refine (nhdsWithin_le_iff.mpr nb).trans ?_
    rw [nhdsWithin_union]
    refine sup_le ?_ (patch h.le)
    have := T.sheet_nhds H hc hc1 hs h₂
    rwa [← T.sheet hs] at this
  · have hs : y ∈ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨hy.1,h.le,h₂.le⟩
    have nb := H.surface_nhds (T.mem y hs) fun f => by
      by_cases hf : f = e
      · subst hf
        exact .inr (by rw [← T.radius,T.coord y hs]; exact h)
      · exact .inl (T.apart f hf y hs)
    have := T.sheet_nhds H hc hc1 hs h₂
    rw [T.sheet hs]
    exact (nhdsWithin_le_iff.mpr nb).trans this

theorem continuousOn (H : doublingSetting A τ d P) :
    ContinuousOn (seamGlue A τ d i g F) (domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ)) := by
  have cl (r₁ r₂ : ℝ) : IsClosed (domRing dom r₁ r₂) := T.closed.inter
    ((isClosed_le continuous_const flatRadius_continuous).inter (isClosed_le flatRadius_continuous continuous_const))
  have sub : domRing dom (3*Real.sqrt τ) (9/2*Real.sqrt τ) ⊆
      domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ) ∪ domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ) := by
    rintro y ⟨h₀,h₁,h₂⟩
    rcases le_total (flatRadius y) (4*Real.sqrt τ) with h | h
    · exact .inl ⟨h₀,h₁,h⟩
    · exact .inr ⟨h₀,h,h₂⟩
  have c₁ : ContinuousOn (seamGlue A τ d i g F) (domRing dom (3*Real.sqrt τ) (4*Real.sqrt τ)) :=
    T.inner_cont.congr fun y hy => seamGlue_inner hy.2.2
  have c₂ : ContinuousOn (seamGlue A τ d i g F) (domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :=
    ((H.cont i).comp T.cont fun y hy => (T.mem y hy).1).congr fun y hy => T.sheet hy
  exact (c₁.union_of_isClosed c₂ (cl _ _) (cl _ _)).mono sub

end seamChart
end SteklovLean.Realization.Finite.StackOuter
