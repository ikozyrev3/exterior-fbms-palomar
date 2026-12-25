module

public import SteklovLean.Realization.Finite.DoublingFullCollar
public import SteklovLean.Realization.Finite.DoublingSeamMap
public import SteklovLean.Realization.Finite.FullSheetSection

@[expose] public section

/-!
# The seams of the full bridges of a doubling

The section of a sheet over the outer ring is `full_section`, the inner part is the matching annulus of the bridge.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "proj" => articlePregluingVerticalGraphProjection
variable {U V : Type} [Fintype U] [Fintype V]
variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- The horizontal coordinate in the frame of the full centre `k`. -/
def fullCoord (A : FiniteDoublingData c U V) (hc : 0 < c) (hc1 : c < 1) (k : U) (X : ExteriorAmbient) : Plane :=
  proj ((fullPlace hc hc1 (A.fullPole k).val).symm X)

omit [Fintype U] [Fintype V] in
theorem fullCoord_radius (hc : 0 < c) (hc1 : c < 1) (k : U) (X : ExteriorAmbient) :
    flatRadius (fullCoord A hc hc1 k X) = centreRadius A (.inl k) X := by
  let p := (A.fullPole k).val
  obtain ⟨Y,rfl⟩ := (fullPlace hc hc1 p).surjective X
  have e := fullPlace_radius_sq hc hc1 p Y
  change flatRadius (proj ((fullPlace hc hc1 p).symm (fullPlace hc hc1 p Y))) = fullHorizontalRadius p _
  rw [Homeomorph.symm_apply_apply]
  change _ = articlePregluingRadiusSq (proj Y) at e
  unfold flatRadius
  rw [← e]
  exact Real.sqrt_sq (show 0 ≤ fullHorizontalRadius p _ from norm_nonneg _)

omit [Fintype U] [Fintype V] in
/-- The horizontal coordinate does not increase distances. -/
theorem fullCoord_lipschitz (hc : 0 < c) (hc1 : c < 1) (k : U) (X Y : ExteriorAmbient) :
    dist (fullCoord A hc hc1 k X) (fullCoord A hc hc1 k Y) ≤ ‖X-Y‖ := by
  let p := (A.fullPole k).val
  obtain ⟨X,rfl⟩ := (fullPlace hc hc1 p).surjective X
  obtain ⟨Y,rfl⟩ := (fullPlace hc hc1 p).surjective Y
  have e : ‖fullPlace hc hc1 p X-fullPlace hc hc1 p Y‖ = ‖X-Y‖ := by
    change ‖(_+fullFrame hc hc1 _ _ X)-(_+fullFrame hc hc1 _ _ Y)‖ = _
    rw [add_sub_add_left_eq_sub,← map_sub,LinearIsometryEquiv.norm_map]
  unfold fullCoord
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,e]
  have co (i : Fin 3) := PiLp.norm_apply_le (X-Y) i
  exact max_le (co 0) (co 1)

omit [Fintype U] [Fintype V] in
theorem fullCoord_continuous (hc : 0 < c) (hc1 : c < 1) (k : U) : Continuous (fullCoord A hc hc1 k) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun X Y => by
    rw [NNReal.coe_one,one_mul,dist_eq_norm X Y]; exact fullCoord_lipschitz hc hc1 k X Y).continuous

/-- **The seam data of a full bridge**, with the properties of the section used for the lift to the plane. -/
theorem full_seam : ∃ ε : ℝ, 0 < ε ∧ ∀ {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}
    (hc : 0 < c) (hc1 : c < 1), 1/4 ≤ neckScale c → Real.artanh c ≤ realizationCriticalHeight d →
    0 < τ → Real.sqrt τ ≤ ε → doublingSetting A τ d P → separateShells A τ →
    ∀ (h : fullGraphs A τ d) (i : Fin 2) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
    fullSheetBounds (A.fullPole k).val (Real.sqrt τ) (doublingSheets τ d A i) →
    let T := fullModel h hc hc1 k B gap χ
    P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) '' T.patch (Real.sqrt τ) →
    T.valid (Real.sqrt τ) →
    (∀ f, f ≠ .inl k → 40*Real.sqrt τ ≤ ‖centrePoint A (.inl k)-centrePoint A f‖) →
    ∃ g : Plane → HalfCylinder (Real.artanh c),
      seamChart A τ d P (.inl k) i univ (fullCoord A hc hc1 k) g
        (fun y => centrePoint A (.inl k)+fullAxesAt A hc hc1 k (flatGraph (T.f (sheetSign i)) y)) ∧
      ∀ y ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ),
        ‖cylinderPoleCoordinates (A.fullPole k).val (g y)‖ ≤ 400*Real.sqrt τ ∧
        ∀ z ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ), annulusRadius c (A.fullPole k).val.1*
          ‖cylinderPoleCoordinates (A.fullPole k).val (g y)-cylinderPoleCoordinates (A.fullPole k).val (g z)‖ ≤
            4*dist y z := by
  obtain ⟨ε,hε,sec⟩ := full_section
  refine ⟨min ε (1/1000000),by positivity,?_⟩
  intro c τ d A P hc hc1 hn hT ht hρε H hsep h i k B gap χ bd T eP hv far
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hρ1 : Real.sqrt τ ≤ 1/1000000 := hρε.trans (min_le_right _ _)
  let p := (A.fullPole k).val
  let E := outerSheet c (doublingSheets τ d A i)
  let F : Plane → ExteriorAmbient := fun y =>
    centrePoint A (.inl k)+fullAxesAt A hc hc1 k (flatGraph (T.f (sheetSign i)) y)
  obtain ⟨g,sp,gl,un⟩ := sec hc hc1 hn hρ (hρε.trans (min_le_left _ _)) p _ bd
  have ring {y : Plane} (hy : y ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ)) : y ∈ fullSeamRing (Real.sqrt τ) :=
    ⟨hy.2.1,hy.2.2⟩
  have pos := annulusRadius_pos hc hc1 p.1
  let Q : ExteriorAmbient ≃ₜ ExteriorAmbient :=
    (fullAxesAt A hc hc1 k).toHomeomorph.trans (Homeomorph.addLeft (centrePoint A (.inl k)))
  have eQ (Y) : Q Y = fullPlace hc hc1 p Y := rfl
  have eP' : P (.inl k) = Q '' T.patch (Real.sqrt τ) := eP
  have hs := sheetSign_abs i
  obtain ⟨cont,mem,_,nh⟩ := full_collar_graph hv (full_model_tailed h hc hc1 k B gap χ hv) hs
  have a4 : T.a*(Real.cosh 1+1) ≤ Real.sqrt τ := hv.2.1.2.2.2
  have tail {y : Plane} (hy : y ∈ domRing univ (3*Real.sqrt τ) (4*Real.sqrt τ)) :
      y ∈ tailAnnulus T.a (Real.sqrt τ) := ⟨by linarith [hy.2.1],hy.2.2⟩
  have f₁ (X) : flatRadius (fullCoord A hc hc1 k X) = centreRadius A (.inl k) X := fullCoord_radius hc hc1 k X
  have f₃ (y : Plane) (hy : y ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      centreDistance p (g y) < 16*Real.sqrt τ := by linarith [(sp y (ring hy)).2.1]
  have f₄ (y : Plane) (hy : y ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      fullCoord A hc hc1 k (E (g y)) = y := (sp y (ring hy)).2.2.1
  have others {q : HalfCylinder (Real.artanh c)} (hq : centreDistance p q < 16*Real.sqrt τ) {e : U ⊕ V}
      (he : e ≠ .inl k) : 16*Real.sqrt τ < centreDistance (seamPole A e) q :=
    lt_of_not_ge fun h' => disjoint_left.mp (hsep (Ne.symm he))
      (show centreDistance (seamPole A (.inl k)) q ≤ 16*Real.sqrt τ from hq.le) h'
  have f₂ (y : Plane) (hy : y ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      g y ∈ verticalSheets A τ d i := by
    refine ⟨fun e => ?_,mem_iInter.mpr fun e => ?_⟩
    · by_cases he : e = .inl k
      · subst he
        change _ ≤ centreDistance p (g y)
        linarith [(sp y (ring hy)).1]
      · linarith [others (f₃ y hy) he]
    · by_cases he : e = .inl k
      · subst he
        right
        change 4*Real.sqrt τ ≤ centreRadius A (.inl k) (E (g y))
        rw [← f₁,f₄ y hy]
        exact hy.2.1
      · exact .inl (others (f₃ y hy) he).le
  have low {q : HalfCylinder (Real.artanh c)} (hq : centreDistance p q < 16*Real.sqrt τ) :
      (q.1 : ℝ) ≤ realizationCriticalHeight d+3 := by
    have h₂ := ambient_chord_lower hn p q
    have h₃ : |(q.1 : ℝ)-p.1| ≤ cylinderPoleChordSeparation p q := le_add_of_nonneg_right (norm_nonneg _)
    have h₄ := (le_abs_self _).trans (h₃.trans h₂)
    change _ ≤ 8*centreDistance p q at h₄
    have h₅ : (p.1 : ℝ) ≤ _ := H.top (.inl k)
    linarith
  have near {q : HalfCylinder (Real.artanh c)} (hb : q ∈ baseAway A (Real.sqrt τ))
      (hq : centreDistance p q < 16*Real.sqrt τ) :
      ‖E q-centrePoint A (.inl k)‖ ≤ centreDistance p q+Real.sqrt τ/4 := by
    have := (abs_le.mp (H.distance i hb (low hq) (.inl k))).2
    change ‖E q-_‖-centreDistance p q ≤ _ at this
    linarith
  have f₅ : ContinuousOn g (domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ)) := by
    refine LipschitzOnWith.continuousOn (K := ⟨4/annulusRadius c p.1,by positivity⟩)
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    refine (fullSource_dist p (g x) (g y)).trans ?_
    change _ ≤ 4/annulusRadius c p.1*dist x y
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm]
    exact gl x (ring hx) y (ring hy)
  have f₇ : ContinuousOn F (domRing univ (3*Real.sqrt τ) (4*Real.sqrt τ)) :=
    Q.continuous.comp_continuousOn (cont.mono fun y hy => tail hy)
  have uniq (q) (hs : q ∈ fullShell p (Real.sqrt τ)) (hy : fullCoord A hc hc1 k (E q) ∈
      domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ)) : q = g (fullCoord A hc hc1 k (E q)) := un q hs (ring hy)
  refine ⟨g,
    { closed := isClosed_univ
      radius := f₁
      mem := f₂
      close := f₃
      coord := f₄
      unique := ?_
      cont := f₅
      chart := fun y hy => (fullCoord_continuous hc hc1 k).continuousAt
      apart := ?_
      inner_mem := fun y hy => ?_
      inner_coord := fun y hy => ?_
      inner_cont := f₇
      inner_nhds := fun y hy => ?_
      rim := ?_ },fun y hy => ⟨(sp y (ring hy)).2.2.2,fun z hz => gl y (ring hy) z (ring hz)⟩⟩
  · intro q hq hd y hy
    change centreDistance p q < _ at hd
    have test := (mem_iInter.mp hq.2 (.inl k)).resolve_left (not_le.mpr hd)
    have h₃ : 4*Real.sqrt τ ≤ centreRadius A (.inl k) (E q) := test
    have m : y ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨mem_univ _,by rw [f₁]; exact h₃,hy⟩
    have sh := H.shift i q hq.1 (low hd)
    have l₁ := fullHorizontalRadius_lipschitz p (annulusCylinderPosition c q) (E q)
    have l₂ := short_chord_radius hc hc1 hn p q (by linarith)
    have hy' : centreRadius A (.inl k) (E q) ≤ 9/2*Real.sqrt τ := by rw [← f₁]; exact hy
    change fullHorizontalRadius p (E q) ≤ _ at hy'
    have l₃ : ‖annulusCylinderPosition c q-E q‖ ≤ Real.sqrt τ/4 := by rw [norm_sub_rev]; exact sh
    have l₀ : Real.sqrt τ ≤ centreDistance p q := hq.1 (.inl k)
    exact ⟨m,uniq q ⟨by linarith,by linarith⟩ m⟩
  · intro f hf y hy
    have h₁ := near (f₂ y hy).1 (f₃ y hy)
    have h₂ := f₃ y hy
    have h₃ := far f hf
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (centrePoint A (.inl k)) (E (g y)) (centrePoint A f)
    rw [norm_sub_rev (centrePoint A (.inl k)) (E _)] at h₄
    change _ < ‖E (g y)-centrePoint A f‖
    linarith
  · rw [eP']
    exact mem_image_of_mem Q (mem y (tail hy))
  · change proj ((fullPlace hc hc1 p).symm (fullPlace hc hc1 p _)) = y
    rw [Homeomorph.symm_apply_apply,proj_graph]
  · rw [eP']
    have e₁ : 𝓝[Q '' T.patch (Real.sqrt τ)] (F y) = map F (𝓝[tailAnnulus T.a (Real.sqrt τ)] y) := by
      rw [show F = Q ∘ flatGraph (T.f (sheetSign i)) from rfl,← map_map,nh y (tail hy) (by linarith [hy.2.1])]
      exact (Q.isEmbedding.map_nhdsWithin_eq _ _).symm
    exact e₁.le.trans (map_mono (nhdsWithin_mono _ fun z hz => ⟨mem_univ _,hz.2⟩))
  · intro y _ hr
    have ha : y ∈ fullAnnulus (Real.sqrt τ) := (mem_fullAnnulus hρ).mpr ⟨by linarith,hr.le⟩
    have es : flatRadius y^2 = articlePregluingRadiusSq y := Real.sq_sqrt (by
      unfold articlePregluingRadiusSq; positivity)
    have side : (if sheetSign i < 0 then (0 : Fin 2) else 1) = i := by
      fin_cases i <;> simp [sheetSign]
    have ec : T.f (sheetSign i) y = h.graph hc hc1 i k y := by
      change articlePregluingThreeStageInterpolation (Real.sqrt τ) _ _ (h.graph hc hc1 (if sheetSign i < 0 then 0 else 1) k) y = _
      rw [side,articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ y (by
        rw [← es,hr]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)]
      exact articlePregluingGraphBlend_eq_outer (by positivity) (by linarith) _ _ y (by rw [← es,hr])
    obtain ⟨g',G,_⟩ := h.sheetGraph hc hc1 i k
    have eg : F y = E (g' y) := by
      refine Eq.trans ?_ (G.graph y ha)
      change fullPlace hc hc1 p _ = fullPlace hc hc1 p _
      refine congrArg _ ?_
      unfold flatGraph articlePregluingVerticalGraphPoint
      rw [ec]
    have ey : fullCoord A hc hc1 k (E (g' y)) = y := G.plane ha
    have m : y ∈ domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨mem_univ _,hr.ge,by linarith⟩
    have u := uniq (g' y) (G.maps ha) (by rw [ey]; exact m)
    rw [ey] at u
    rw [← u]
    exact eg

end SteklovLean.Realization.Finite.StackOuter
