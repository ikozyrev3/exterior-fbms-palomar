module

public import SteklovLean.Realization.Finite.ArticleForcedFullCollar
public import SteklovLean.Realization.Finite.ArticleFullPlacement

@[expose] public section

/-! The exact intersection with the outside of the full cut cylinder. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

variable {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (p : HalfCylinder (Real.artanh u))
    {ρ : ℝ}

theorem fullPlace_projection_sq (X : ExteriorAmbient) :
    fullHorizontalRadius p (fullPlace hu hu1 p X) ^ 2 =
      articlePregluingRadiusSq (articlePregluingVerticalGraphProjection X) :=
  fullPlace_radius_sq hu hu1 p X

def fullRim (ρ : ℝ) (f : ℝ × ℝ → ℝ) :=
  range (fun φ => articlePregluingVerticalGraphPoint f (fullRay (4*ρ) φ))

theorem fullRim_radius (f : ℝ × ℝ → ℝ) (hp : 0 < ρ) {X : ExteriorAmbient}
    (hx : X ∈ fullRim ρ f) :
    fullHorizontalRadius p (fullPlace hu hu1 p X) = 4*ρ := by
  obtain ⟨φ,rfl⟩ := hx
  rw [fullPlace_graph_radius]
  apply (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (by positivity)).mp
  rw [physicalRadiusFlatDisplacement_sq]
  exact fullRay_square _ _

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ) (hd : |d| = 1)
    (B : ℝ → ℝ → ℝ) (hB : Continuous (Function.uncurry B))
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)

theorem fullCollar_radius (χ : ℝ → ℝ) (a k b c d : ℝ) (hp : 0 < ρ)
    {X : ExteriorAmbient} (hx : X ∈ articlePregluingVerticalGraphPoint
      (fullInterpolant χ a k b c ρ B gap outer d) '' fullAnnulus ρ) :
    fullHorizontalRadius p (fullPlace hu hu1 p X) ≤ 4*ρ ∧
    (4*ρ ≤ fullHorizontalRadius p (fullPlace hu hu1 p X) → X ∈ fullRim ρ (outer d)) := by
  obtain ⟨x,hx,rfl⟩ := hx
  rw [fullPlace_graph_radius]
  have hs : physicalRadiusFlatDisplacement x ^ 2 = articlePregluingRadiusSq x :=
    physicalRadiusFlatDisplacement_sq x
  have hle : physicalRadiusFlatDisplacement x ≤ 4*ρ := by nlinarith [hx.2]
  refine ⟨hle,fun h => ⟨fullAngle x,?_⟩⟩
  have e : articlePregluingRadiusSq x = (4*ρ)^2 := by rw [← hs,hle.antisymm h]
  have ray := fullRay_angle x
  rw [e,Real.sqrt_sq (by positivity)] at ray
  dsimp only
  rw [ray]
  unfold articlePregluingVerticalGraphPoint fullInterpolant
  rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ (by rw [e]; nlinarith),
    articlePregluingOuterInterpolation_eq_outer hp _ _ _ e.ge]

include hc he hs hn hm ha hk hb hr in
theorem fullCore_radius_lt {X : ExteriorAmbient} (hx : X ∈ range (fullCoreMap χ a k b c ρ B)) :
    fullHorizontalRadius p (fullPlace hu hu1 p X) < 4*ρ := by
  obtain ⟨q,rfl⟩ := hx
  have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  have hpos := (full_domain_bounds hc he hs hn hm ha hk hb hsize (R := 5/2*ρ) rfl q.property).1
  have hle : fullRadius χ a k b c q.val ≤ ρ := q.property
  have e := fullPlace_projection_sq hu hu1 p (fullCoreMap χ a k b c ρ B q)
  rw [fullCoreMap,full_projection,fullRay_square] at e
  unfold fullCoreMap
  nlinarith

include hc he hs hn hm ha hk hb hr in
theorem fullPatch_radius {X : ExteriorAmbient}
    (hx : X ∈ fullExtendedPatch χ a k b c ρ B gap outer) :
    fullHorizontalRadius p (fullPlace hu hu1 p X) ≤ 4*ρ ∧
    (4*ρ ≤ fullHorizontalRadius p (fullPlace hu hu1 p X) ↔
      X ∈ fullRim ρ (outer (-1)) ∪ fullRim ρ (outer 1)) := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have back : X ∈ fullRim ρ (outer (-1)) ∪ fullRim ρ (outer 1) →
      4*ρ ≤ fullHorizontalRadius p (fullPlace hu hu1 p X) := by
    rintro (h|h) <;> exact (fullRim_radius hu hu1 p _ hp h).ge
  rcases hx with (h|h)|h
  · have hlt := fullCore_radius_lt hu hu1 p hc he hs hn hm ha hk hb hr B h
    exact ⟨hlt.le,fun hh => (hlt.not_ge hh).elim,back⟩
  · obtain ⟨hl,heq⟩ := fullCollar_radius hu hu1 p B gap outer χ a k b c 1 hp h
    exact ⟨hl,fun hh => Or.inr (heq hh),back⟩
  · obtain ⟨hl,heq⟩ := fullCollar_radius hu hu1 p B gap outer χ a k b c (-1) hp h
    exact ⟨hl,fun hh => Or.inl (heq hh),back⟩

include hc he hs hn hm ha hk hb hr in
theorem fullCylinder_cut_iff
    (hinj : Function.Injective (fullExtendedMap χ a k b c ρ B gap outer))
    (heq : range (fullExtendedMap χ a k b c ρ B gap outer) =
      fullExtendedPatch χ a k b c ρ B gap outer) (q : fullCylinder) :
    4*ρ ≤ fullHorizontalRadius p
      (fullPlace hu hu1 p (fullExtendedMap χ a k b c ρ B gap outer q)) ↔
    q.1.val = 0 ∨ q.1.val = 1 := by
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  let F := fullExtendedMap χ a k b c ρ B gap outer
  have hq : F q ∈ fullExtendedPatch χ a k b c ρ B gap outer := heq ▸ mem_range_self q
  rw [(fullPatch_radius hu hu1 p hc he hs hn hm ha hk hb hr B gap outer hq).2]
  obtain ⟨hl,hr'⟩ := fullExtended_ends B gap outer χ a k b c hp
  unfold fullRim
  rw [← hl,← hr']
  constructor
  · rintro (⟨φ,h⟩|⟨φ,h⟩)
    · left
      rw [← hinj h]
    · right
      rw [← hinj h]
  · rintro (h|h)
    · exact Or.inl ⟨q.2,congrArg F (Prod.ext (Subtype.ext h.symm) rfl)⟩
    · exact Or.inr ⟨q.2,congrArg F (Prod.ext (Subtype.ext h.symm) rfl)⟩


end SteklovLean.Realization.Finite.BridgeScale
