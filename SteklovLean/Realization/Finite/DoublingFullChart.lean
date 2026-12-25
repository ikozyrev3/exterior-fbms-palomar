module

public import SteklovLean.Realization.Finite.DoublingChart
public import SteklovLean.Realization.Finite.DoublingFullPoints

@[expose] public section

/-!
# Charts on the full bridges of a doubling

The two graphs of a full bridge are regular up to the radius `4ρ`, `ρ = √τ` (`full_height_extension`). With the
parametrization of the core this gives charts at all points of the bridge inside the seams. At the seams the sheet
is the graph of a function which is regular on both sides of the circle `4ρ` (`full_seam_charted`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "proj" => articlePregluingVerticalGraphProjection
variable {U V : Type} [Fintype U] [Fintype V]

/-- A rigid motion moves charts to charts. -/
theorem chart_move {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) (p : ExteriorAmbient) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) :
    surfaceChart ((fun X => p+L X) '' M) (fun x => p+L (Φ x)) D y := by
  let Q : ExteriorAmbient ≃ₜ ExteriorAmbient := L.toHomeomorph.trans (Homeomorph.addLeft p)
  refine ⟨contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y h.smooth),?_,h.convex,h.fat,
    h.mem,?_⟩
  · have e : fderiv ℝ (fun x => p+L (Φ x)) y = (L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp
        (fderiv ℝ Φ y) := by
      rw [fderiv_const_add]
      exact L.toContinuousLinearEquiv.comp_fderiv
    intro v w k
    rw [e] at k
    exact h.inj (L.injective k)
  · change map (Q ∘ Φ) (𝓝[D] y) = 𝓝[Q '' M] (Q (Φ y))
    rw [← map_map,h.nhds]
    exact Q.isEmbedding.map_nhdsWithin_eq _ _

theorem radiusSq_le {ρ : ℝ} {y : Plane} (h : flatRadius y ≤ ρ) : articlePregluingRadiusSq y ≤ ρ^2 := by
  rw [← flatRadius_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

theorem le_radiusSq {ρ : ℝ} {y : Plane} (hρ : 0 ≤ ρ) (h : ρ ≤ flatRadius y) : ρ^2 ≤ articlePregluingRadiusSq y := by
  rw [← flatRadius_sq]; exact pow_le_pow_left₀ hρ h 2

variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- **The graphs of a full bridge are regular** up to the radius `4ρ`. -/
theorem full_height_extension {h : fullGraphs A τ d} {hc : 0 < c} {hc1 : c < 1} {k : U} {B gap : ℝ × ℝ → ℝ}
    {χ : ℝ → ℝ} {α s : ℝ} (hv : (fullModel h hc hc1 k B gap χ).valid (Real.sqrt τ)) (hs : |s| = 1)
    (hB : MemScaledHolder (ball (0 : Plane) (5/2*Real.sqrt τ)) 6 α (5/2*Real.sqrt τ) B)
    (pl : annularRegular (Real.sqrt τ) (articlePregluingPlateauGraph s B gap))
    (ou : annularRegular (Real.sqrt τ) (h.outer hc hc1 k s)) {y : Plane}
    (h₁ : (fullModel h hc hc1 k B gap χ).a*(Real.cosh 1+1) < flatRadius y) (h₂ : flatRadius y ≤ 4*Real.sqrt τ) :
    ∃ G : Plane → ℝ, ContDiffAt ℝ 6 G y ∧
      ∀ᶠ z in 𝓝 y, flatRadius z ≤ 4*Real.sqrt τ → (fullModel h hc hc1 k B gap χ).f s z = G z := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := hv
  set T := fullModel h hc hc1 k B gap χ
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  let tl := fullTailHeight T.χ T.a T.k T.b T.c s T.B
  have fr : Continuous flatRadius := flatRadius_continuous
  have low : ∀ᶠ z in 𝓝 y, T.a*(Real.cosh 1+1) < flatRadius z := fr.continuousAt.eventually_const_lt h₁
  have eq (z : Plane) : T.f s z = articlePregluingThreeStageInterpolation ρ tl
    (articlePregluingPlateauGraph s B gap) (h.outer hc hc1 k s) z := rfl
  have tail (le : flatRadius y ≤ ρ) : ∃ G : Plane → ℝ, ContDiffAt ℝ 6 G y ∧ tl =ᶠ[𝓝 y] G := by
    let ρ' := max (T.a*(Real.cosh 1+1)) (flatRadius y/2)
    have a0 : 0 < T.a*(Real.cosh 1+1) := by positivity
    have p₁ : ρ' < flatRadius y := max_lt h₁ (by linarith)
    have p₂ : flatRadius y ≤ 2*ρ' := by linarith [le_max_right (T.a*(Real.cosh 1+1)) (flatRadius y/2)]
    have p₀ : 0 < ρ' := a0.trans_le (le_max_left _ _)
    have nb : fullAnnulus ρ' ∈ 𝓝 y := by
      filter_upwards [fr.continuousAt.eventually_const_lt p₁,
        fr.continuousAt.eventually_lt_const (show flatRadius y < 4*ρ' by linarith)] with z z₁ z₂
      exact (mem_fullAnnulus p₀).mpr ⟨z₁.le,z₂.le⟩
    have hB' : MemScaledHolder (ball (0 : Plane) (5/2*ρ')) 6 α (5/2*ρ') (uncurry T.B) :=
      (hB.restrict_open isOpen_ball isOpen_ball (ball_subset_ball (by linarith))).change_radius (by positivity)
    obtain ⟨G,hG,e,_⟩ := fullTail_extension c1 c2 c3 c4 c5 d1 d2 d3 T.B hB' rfl (le_max_left _ _) hs
      (mem_of_mem_nhds nb) (radiusSq_le p₂)
    rw [nhdsWithin_eq_nhds.mpr nb] at e
    exact ⟨G,hG,e⟩
  rcases lt_trichotomy (flatRadius y) ρ with lt | e | gt
  · obtain ⟨G,hG,e⟩ := tail lt.le
    refine ⟨G,hG,?_⟩
    filter_upwards [e,fr.continuousAt.eventually_lt_const lt] with z z₁ z₂ _
    rw [eq,articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ (radiusSq_le (by linarith)),
      articlePregluingInnerInterpolation_eq_tail hρ _ _ _ (radiusSq_le z₂.le)]
    exact z₁
  · obtain ⟨G,hG,eG⟩ := tail e.le
    obtain ⟨H,hH,eH⟩ := pl y ((mem_fullAnnulus hρ).mpr ⟨e.ge,h₂⟩)
    have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight ρ (2*ρ)) y :=
      articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
    refine ⟨articlePregluingInnerInterpolation ρ G H,(hw.mul hG).add ((contDiffAt_const.sub hw).mul hH),?_⟩
    filter_upwards [eG,eventually_nhdsWithin_iff.mp eH,
      fr.continuousAt.eventually_lt_const (show flatRadius y < 2*ρ by linarith)] with z z₁ z₂ z₃ _
    rw [eq]
    rcases le_total (flatRadius z) ρ with l | l
    · rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ (radiusSq_le z₃.le),
        articlePregluingInnerInterpolation_eq_tail hρ _ _ _ (radiusSq_le l),
        articlePregluingInnerInterpolation_eq_tail hρ _ _ _ (radiusSq_le l)]
      exact z₁
    · have := z₂ ((mem_fullAnnulus hρ).mpr ⟨l,by linarith⟩)
      rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ (radiusSq_le z₃.le)]
      simp only [articlePregluingInnerInterpolation,articlePregluingGraphBlend,this,z₁]
  · obtain ⟨G,hG,e⟩ := fullCollar_regular (R := 5/2*ρ) c1 c2 c3 c4 c5 d1 d2 d3 T.B hB rfl d4 hs pl ou y
      ((mem_fullAnnulus hρ).mpr ⟨gt.le,h₂⟩)
    refine ⟨G,hG,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp e,fr.continuousAt.eventually_const_lt gt] with z z₁ z₂ z₃
    exact z₁ ((mem_fullAnnulus hρ).mpr ⟨z₂.le,z₃⟩)

/-- The regularity data of a full bridge: the middle graph, the plateau and the outer sheets. -/
def fullHeights (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1) (k : U) (B gap : ℝ × ℝ → ℝ) (α : ℝ) : Prop :=
  MemScaledHolder (ball (0 : Plane) (5/2*Real.sqrt τ)) 6 α (5/2*Real.sqrt τ) B ∧
  ∀ i : Fin 2, annularRegular (Real.sqrt τ) (articlePregluingPlateauGraph (sheetSign i) B gap) ∧
    annularRegular (Real.sqrt τ) (h.graph hc hc1 i k)

theorem full_outer_sign (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1) (k : U) (i : Fin 2) :
    h.outer hc hc1 k (sheetSign i) = h.graph hc hc1 i k := by
  fin_cases i <;> norm_num [fullGraphs.outer,sheetSign]

/-- **The points of a full bridge inside the seams have charts.** -/
theorem full_inner_chart (set : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < Real.sqrt τ)
    {α α' S ε E : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/16) (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ)
    (eP : P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ))
    (rings : fullRings (fullModel h hc hc1 k B gap χ) τ α S ε E) (reg : fullHeights h hc hc1 k B gap α')
    {X : ExteriorAmbient} (hX : X ∈ P (.inl k)) (hr : centreRadius A (.inl k) X ≠ 4*Real.sqrt τ) :
    ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = X := by
  obtain ⟨hv,small,lo₂,lo₁,err,_⟩ := rings
  set T := fullModel h hc hc1 k B gap χ
  let ρ := Real.sqrt τ
  let p := centrePoint A (.inl k)
  let L := fullAxesAt A hc hc1 k
  have nb := set.patch_nhds hX hr
  have sub : P (.inl k) ⊆ doublingSurface A τ d P := fun Y hY => .inr (mem_iUnion.mpr ⟨_,hY⟩)
  have fin {Φ : Plane → ExteriorAmbient} {y : Plane} (ch : surfaceChart (T.patch ρ) Φ univ y) (e : p+L (Φ y) = X) :
      ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = X := by
    refine ⟨fun x => p+L (Φ x),univ,y,chart_enlarge (M := P (.inl k)) ?_ sub (by rw [e]; exact nb),e⟩
    rw [eP]
    exact chart_move ch p L
  have hX' := hX
  rw [eP] at hX'
  obtain ⟨Y,hY,eY⟩ := hX'
  have tl := full_model_tailed h hc hc1 k B gap χ hv
  have fat : (interior (univ : Set Plane)).Nonempty := by rw [interior_univ]; exact univ_nonempty
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have lo0 : 0 < T.a/ε := div_pos d1 hε
  rcases full_patch_cases hv tl hρ hε hε1 err hY with ⟨x,hxS,hx2,rfl⟩ | ⟨e,he,y,y₁,y₂,rfl⟩
  · obtain ⟨cat,e₁,_⟩ := err.1 x hxS hx2
    rw [← T.core_eq] at cat e₁
    have s : ContDiffAt ℝ 2 T.core x := (cat x (mem_ball_self one_pos)).1
    refine fin (y := x) ⟨s,injective_of_detJet s (e₁ x (mem_ball_self one_pos)).1,convex_univ,fat,mem_univ _,?_⟩ eY
    rw [nhdsWithin_univ]
    refine T.core_nhds hv ?_
    have h₁ := (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 x.1 (x.2 : Real.Angle)).2.1
    have h₂ : T.a*Real.cosh x.1 ≤ T.a*Real.cosh (S+1) := by
      refine mul_le_mul_of_nonneg_left ?_ d1.le
      rw [Real.cosh_le_cosh]
      exact (by linarith : |x.1| ≤ S+1).trans (le_abs_self _)
    have h₃ : 0 < T.a*Real.cosh x.1 := mul_pos d1 (Real.cosh_pos _)
    linarith
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    have hs := sheetSign_abs i
    have y₃ : T.a*(Real.cosh 1+1) < flatRadius y := by rcases y₁ with h | h <;> linarith
    have ne : flatRadius y ≠ 4*ρ := by
      have e₁ := full_centreRadius A hc hc1 k (T.f (sheetSign i)) y
      have e₂ := congrArg (centreRadius A (.inl k)) eY
      rw [← e₁]
      exact fun e₃ => hr (e₂.symm.trans e₃)
    have y₄ : flatRadius y < 4*ρ := lt_of_le_of_ne y₂ ne
    obtain ⟨G,hG,e⟩ := full_height_extension hv hs reg.1 (reg.2 i).1
      (by rw [full_outer_sign]; exact (reg.2 i).2) y₃ y₂
    have ev : flatGraph (T.f (sheetSign i)) =ᶠ[𝓝 y] flatGraph G := by
      filter_upwards [e,flatRadius_continuous.continuousAt.eventually_lt_const y₄] with z z₁ z₂
      unfold flatGraph articlePregluingVerticalGraphPoint
      rw [z₁ z₂.le]
    obtain ⟨s,inj⟩ := flatGraph_regular hG
    refine fin (y := y) ⟨s.of_le (by norm_num),inj,convex_univ,fat,mem_univ _,?_⟩ (by rw [← ev.self_of_nhds]; exact eY)
    rw [nhdsWithin_univ,← ev.self_of_nhds,← Filter.map_congr ev]
    exact (full_collar_graph hv tl hs).2.2.1 y y₃ y₄

/-- **The seams of a full bridge have charts.** -/
theorem full_seam_charted : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {c τ d : ℝ} {A : FiniteDoublingData c U V}
    {P : U ⊕ V → Set ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1), 1/4 ≤ neckScale c →
    Real.artanh c ≤ realizationCriticalHeight d → 0 < τ → Real.sqrt τ ≤ ε₀ → doublingSetting A τ d P →
    separateShells A τ → sheetsRegular A τ d →
    ∀ (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (α : ℝ),
    (∀ i, fullSheetBounds (A.fullPole k).val (Real.sqrt τ) (doublingSheets τ d A i)) →
    P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ) →
    (fullModel h hc hc1 k B gap χ).valid (Real.sqrt τ) → fullHeights h hc hc1 k B gap α →
    (∀ f, f ≠ .inl k → 40*Real.sqrt τ ≤ ‖centrePoint A (.inl k)-centrePoint A f‖) →
    seamChartedBy A τ d P (.inl k) univ fun i y => centrePoint A (.inl k)+fullAxesAt A hc hc1 k
      (flatGraph ((fullModel h hc hc1 k B gap χ).f (sheetSign i)) y) := by
  obtain ⟨ε₁,hε₁,seam⟩ := full_seam (U := U) (V := V)
  obtain ⟨ε₂,hε₂,ori⟩ := sheetProjection_orientation
  refine ⟨min ε₁ ε₂,by positivity,?_⟩
  intro c τ d A P hc hc1 hn hT ht hs set hsep sr h k B gap χ α bd eP hv reg far i
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp hs
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let ρ := Real.sqrt τ
  let p := (A.fullPole k).val
  let Q := fullPlace hc hc1 p
  let E := outerSheet c (doublingSheets τ d A i)
  let T := fullModel h hc hc1 k B gap χ
  obtain ⟨g,W,_⟩ := seam hc hc1 hn hT ht s₁ set hsep h i k B gap χ (bd i) eP hv far
  refine ⟨_,g,W,?_⟩
  intro y₀ _ h₀
  have m₀ : y₀ ∈ domRing univ (4*ρ) (9/2*ρ) := ⟨mem_univ _,h₀.ge,by linarith⟩
  have an : y₀ ∈ fullAnnulus ρ := (mem_fullAnnulus hρ).mpr ⟨by linarith,h₀.le⟩
  obtain ⟨g₁,G,maps⟩ := h.sheetGraph hc hc1 i k
  have eo : T.f (sheetSign i) y₀ = h.graph hc hc1 i k y₀ := by
    change articlePregluingThreeStageInterpolation ρ _ _ (h.outer hc hc1 k (sheetSign i)) y₀ = _
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (le_radiusSq (by positivity) (by linarith)),
      articlePregluingOuterInterpolation_eq_outer hρ _ _ _ (le_radiusSq (by positivity) h₀.ge),full_outer_sign]
  have same : g₁ y₀ = g y₀ := by
    have e₁ : E (g₁ y₀) = E (g y₀) := by
      rw [show E (g₁ y₀) = Q (flatGraph (h.graph hc hc1 i k) y₀) from (G.graph y₀ an).symm,
        show E (g y₀) = Q (flatGraph (T.f (sheetSign i)) y₀) from (W.rim y₀ (mem_univ _) h₀).symm]
      unfold flatGraph articlePregluingVerticalGraphPoint
      rw [eo]
    exact congrArg Subtype.val ((sheet_closedEmbedding set.family i).injective
      (a₁ := ⟨g₁ y₀,maps h₀⟩) (a₂ := ⟨g y₀,W.mem y₀ m₀⟩) e₁)
  obtain ⟨Φ,hΦ,_⟩ := sr i _ (W.mem y₀ m₀)
  rw [← same] at hΦ
  obtain ⟨hP,det⟩ := ori hc hc1 hn hρ s₂ p _ (bd i) (g₁ y₀) (G.maps an) (by rw [G.plane an]; exact an) Φ hΦ
  obtain ⟨O,I,hO,hI,eO,I0,eI,_⟩ := G.regular an hΦ hP det
  obtain ⟨J,_,_,left,_⟩ := planeDet_inverse hP det.ne'
  -- outside the circle the sheet is the graph of `O`
  have out : ∀ᶠ y in 𝓝 y₀, 4*ρ ≤ flatRadius y → flatRadius y ≤ 9/2*ρ → E (g y) = Q (flatGraph O y) := by
    have lim : Tendsto (fun y => cylinderLift (g₁ y₀) (g y)) (𝓝[domRing univ (4*ρ) (9/2*ρ)] y₀)
        (𝓝 (cylinderLift (g₁ y₀) (g₁ y₀))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [cylinderLift_dist]
      rw [same]
      exact tendsto_iff_dist_tendsto_zero.mp (W.cont y₀ m₀)
    have limI : Tendsto I (𝓝 y₀) (𝓝 (cylinderLift (g₁ y₀) (g₁ y₀))) := by
      have := hI.continuousAt.tendsto
      rwa [I0] at this
    have a₁ := eventually_nhdsWithin_iff.mp (lim.eventually (hΦ.extends_.and left))
    filter_upwards [a₁,limI.eventually left,eI] with y y₁ y₂ y₃ r₁ r₂
    have m : y ∈ domRing univ (4*ρ) (9/2*ρ) := ⟨mem_univ _,r₁,r₂⟩
    obtain ⟨z₁,z₂⟩ := y₁ m
    have z₃ : E (g y) = Φ (cylinderLift (g₁ y₀) (g y)) := by
      have := z₁ (g y).1.property
      rwa [show ((⟨(cylinderLift (g₁ y₀) (g y)).1,(g y).1.property⟩,
        ((cylinderLift (g₁ y₀) (g y)).2 : AddCircle (2*Real.pi))) : HalfCylinder (Real.artanh c)) = g y
        from cylinderLift_coe _ _] at this
    have z₄ : sheetProjection hc hc1 p Φ (cylinderLift (g₁ y₀) (g y)) = y := by
      change proj (Q.symm (Φ _)) = y
      rw [← z₃]
      exact W.coord y m
    have z₅ : sheetProjection hc hc1 p Φ (I y) = y := by
      change proj (Q.symm (Φ (I y))) = y
      rw [← y₃]
      change proj (Q.symm (Q _)) = y
      rw [Q.symm_apply_apply]
      exact proj_graph _ _
    rw [z₄] at z₂
    rw [z₅] at y₂
    rw [z₃,← z₂,y₂]
    exact y₃.symm
  obtain ⟨H,hH,eH⟩ := (reg.2 i).1 y₀ an
  let K := articlePregluingOuterInterpolation ρ H O
  have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight (3*ρ) (4*ρ)) y₀ :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  have hK : ContDiffAt ℝ 6 K y₀ := (hw.mul hH).add ((contDiffAt_const.sub hw).mul hO)
  have cg {f f' : Plane → ℝ} {y : Plane} (e : f y = f' y) : flatGraph f y = flatGraph f' y := by
    unfold flatGraph articlePregluingVerticalGraphPoint; rw [e]
  obtain ⟨s,inj⟩ := flatGraph_regular hK
  let L := fullAxesAt A hc hc1 k
  have s' : ContDiffAt ℝ 2 (fun y => centrePoint A (.inl k)+L (flatGraph K y)) y₀ :=
    contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num)))
  have inj' : Injective (fderiv ℝ (fun y => centrePoint A (.inl k)+L (flatGraph K y)) y₀) := by
    have e : fderiv ℝ (fun y => centrePoint A (.inl k)+L (flatGraph K y)) y₀ =
        (L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp (fderiv ℝ (flatGraph K) y₀) := by
      rw [fderiv_const_add]
      exact L.toContinuousLinearEquiv.comp_fderiv
    intro v w q
    rw [e] at q
    exact inj (L.injective q)
  refine ⟨_,W.surface set hc hc1 hρ convex_univ (by rw [interior_univ]; exact univ_nonempty) (mem_univ _) h₀ s' inj'
    ?_ ?_⟩
  · rw [nhdsWithin_univ]
    filter_upwards [eventually_nhdsWithin_iff.mp eO,eventually_nhdsWithin_iff.mp eH,
      flatRadius_continuous.continuousAt.eventually_const_lt (show 3*ρ < flatRadius y₀ by linarith)]
      with y y₁ y₂ y₃ y₄
    have m : y ∈ fullAnnulus ρ := (mem_fullAnnulus hρ).mpr ⟨by linarith,y₄⟩
    refine congrArg (fun X => centrePoint A (.inl k)+L X) (cg ?_)
    change articlePregluingThreeStageInterpolation ρ _ (articlePregluingPlateauGraph (sheetSign i) B gap)
      (h.outer hc hc1 k (sheetSign i)) y = _
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (le_radiusSq (by positivity) (by linarith)),
      full_outer_sign]
    simp only [K,articlePregluingOuterInterpolation,articlePregluingGraphBlend,y₁ m,y₂ m]
    rfl
  · rw [nhdsWithin_univ]
    filter_upwards [out] with y y₁ y₂ y₃
    refine (y₁ y₂ y₃).trans (congrArg (fun X => centrePoint A (.inl k)+L X) (cg ?_))
    exact (articlePregluingOuterInterpolation_eq_outer hρ _ _ _ (le_radiusSq (by positivity) y₂)).symm

end SteklovLean.Realization.Finite.StackOuter
