module

public import SteklovLean.Realization.Finite.DoublingHalfChart

@[expose] public section

/-!
# The mean curvature of the constructed doublings exists

Every point of the constructed doublings has a `C²` chart, so for every choice of the normal there is a function `H`
which is the mean curvature at every point. The estimates of the initial error are therefore not vacuous.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord ForceBallField StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The points of a seam are points of the sheets. -/
theorem seamChart.rim_sheet {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient} {e : U ⊕ V}
    {i : Fin 2} {dom : Set Plane} {κ : ExteriorAmbient → Plane} {g : Plane → HalfCylinder (Real.artanh c)}
    {F : Plane → ExteriorAmbient} (T : seamChart A τ d P e i dom κ g F) (hρ : 0 < Real.sqrt τ) {y : Plane}
    (hy : y ∈ dom) (h : flatRadius y = 4*Real.sqrt τ) : F y ∈ retainedSheets A τ d := by
  rw [T.rim y hy h]
  exact mem_iUnion.mpr ⟨i,g y,T.mem y ⟨hy,h.ge,by linarith⟩,rfl⟩

/-- The points of a full bridge at the radius `4ρ` lie on its two graphs. -/
theorem full_rim_point {c τ d α S ε E : ℝ} {A : FiniteDoublingData c U V} (hc : 0 < c) (hc1 : c < 1)
    (hρ : 0 < Real.sqrt τ) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ)
    (χ : ℝ → ℝ) (rings : fullRings (fullModel h hc hc1 k B gap χ) τ α S ε E) {X : ExteriorAmbient}
    (hX : X ∈ (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ))
    (hr : centreRadius A (.inl k) X = 4*Real.sqrt τ) :
    ∃ i y, flatRadius y = 4*Real.sqrt τ ∧ X = centrePoint A (.inl k)+fullAxesAt A hc hc1 k
      (flatGraph ((fullModel h hc hc1 k B gap χ).f (sheetSign i)) y) := by
  obtain ⟨hv,small,_,_,err,_⟩ := rings
  set T := fullModel h hc hc1 k B gap χ
  obtain ⟨Y,hY,rfl⟩ := hX
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  rcases full_patch_cases hv (full_model_tailed h hc hc1 k B gap χ hv) hρ hε hε1 err hY with
    ⟨x,hxS,_,rfl⟩ | ⟨e,he,y,_,_,rfl⟩
  · exfalso
    obtain ⟨h₀,h₁,_⟩ := cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 x.1 (x.2 : Real.Angle)
    have h₂ : T.a*Real.cosh x.1 ≤ T.a*Real.cosh (S+1) := by
      refine mul_le_mul_of_nonneg_left ?_ d1.le
      rw [Real.cosh_le_cosh]
      exact (by linarith : |x.1| ≤ S+1).trans (le_abs_self _)
    have h₃ : 0 < T.a*Real.cosh x.1 := mul_pos d1 (Real.cosh_pos _)
    have e₁ : fullCoord A hc hc1 k (centrePoint A (.inl k)+fullAxesAt A hc hc1 k (T.core x)) =
        fullRay (fullRadius T.χ T.a T.k T.b T.c (x.1,(x.2 : Real.Angle))) x.2 := by
      change articlePregluingVerticalGraphProjection ((fullPlace hc hc1 (A.fullPole k).val).symm
        (fullPlace hc hc1 (A.fullPole k).val (T.core x))) = _
      rw [Homeomorph.symm_apply_apply]
      exact full_projection T.χ T.a T.k T.b T.c T.B (x.1,(x.2 : Real.Angle))
    have e₂ := fullCoord_radius (A := A) hc hc1 k (centrePoint A (.inl k)+fullAxesAt A hc hc1 k (T.core x))
    rw [e₁,flatRadius_fullRay h₀.le] at e₂
    have e₃ := e₂.trans hr
    linarith
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    exact ⟨i,y,(full_centreRadius A hc hc1 k _ y).symm.trans hr,rfl⟩

/-- The points of a half bridge at the radius `4ρ` lie on its two graphs. -/
theorem half_rim_point {c τ d r α S ε E : ℝ} {A : FiniteDoublingData c U V} (hρ : 0 < Real.sqrt τ)
    (hρ1 : 4*Real.sqrt τ < 1) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (a : collarAtlas A τ d r) (D : HalfInputs V)
    (j : V) (rings : halfRings (D.chartBridge a j) τ α S ε E) {X : ExteriorAmbient} (hX : X ∈ range (D.patch a j))
    (hr : centreRadius A (.inr j) X = 4*Real.sqrt τ) :
    ∃ i, ∃ y ∈ halfPlane, flatRadius y = 4*Real.sqrt τ ∧ X = halfFrame c (A.boundaryAngle j)
      (collarGraph (D.chartBridge a j) (Real.sqrt τ) (sheetSign i) y) := by
  obtain ⟨hv,small,_,_,err,_⟩ := rings
  set B := D.chartBridge a j
  let L := halfFrame c (A.boundaryAngle j)
  have rad (Y : ExteriorAmbient) : centreRadius A (.inr j) (L Y) = flatRadius (chartPlane Y) := by
    change flatRadius (chartPlane (L.symm (L _))) = _
    rw [L.symm_apply_apply]
  rw [D.patch_range] at hX
  obtain ⟨Y,hY,rfl⟩ := hX
  have hr' := (rad Y).symm.trans hr
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  rcases patch_cases hv hρ hε hε1 hS err hY with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,_,y₂,rfl⟩
  · exfalso
    have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (show |x.2| ≤ Real.pi/2 from hx))
    have ch : B.a*Real.cosh x.1 ≤ B.a*Real.cosh (S+1) :=
      mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; linarith) d1.le
    have ch1 : B.a*1 ≤ B.a*Real.cosh x.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
    rw [core_radius hx (by linarith [dev.1]) (by linarith [dev.2])] at hr'
    linarith [dev.2]
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    rw [(plane_collar hρ1 y₂).1] at hr'
    exact ⟨i,y,hy,hr',rfl⟩

/-- The curvature exists if the bridges have charts inside the seams and their points on the seams are points of the
sheets. -/
theorem doubling_curvature_rim {τ d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    {P : U ⊕ V → Set ExteriorAmbient} (H : doublingSetting A τ d P) (N : nearCentres A τ d)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1)
    (hn : 1/4 ≤ neckScale (realizationCriticalParameter d)) (hρ : 0 < Real.sqrt τ) (hρ1 : Real.sqrt τ ≤ 1/10000000)
    (reg : sheetsRegular A τ d) (seam : ∀ e, seamCharted A τ d P e)
    (rim : ∀ e, ∀ X ∈ P e, centreRadius A e X = 4*Real.sqrt τ → X ∈ retainedSheets A τ d)
    (inner : ∀ e, ∀ X ∈ P e, centreRadius A e X ≠ 4*Real.sqrt τ →
      ∃ Φ S y, surfaceChart (doublingSurface A τ d P) Φ S y ∧ Φ y = X) (ν : ExteriorAmbient → ExteriorAmbient) :
    ∃ h : ExteriorAmbient → ℝ, ∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (h X) := by
  refine doubling_curvature_exists H N hc hc1 hn hρ hρ1 reg seam (fun e X hX => ?_) ν
  by_cases hR : centreRadius A e X = 4*Real.sqrt τ
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp (rim e X hX hR)
    exact doubling_sheet_chart H N hc hc1 hn hρ hρ1 reg seam hq
  · exact inner e X hX hR

/-- The points of a full bridge on the seams are points of the sheets. -/
theorem full_rim_sheet : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {c τ d α S ε E : ℝ} {A : FiniteDoublingData c U V}
    {P : U ⊕ V → Set ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1), 1/4 ≤ neckScale c →
    Real.artanh c ≤ realizationCriticalHeight d → 0 < τ → Real.sqrt τ ≤ ε₀ → doublingSetting A τ d P →
    separateShells A τ → 0 < ε → ε ≤ 1/16 → ∀ (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
    (∀ i, fullSheetBounds (A.fullPole k).val (Real.sqrt τ) (doublingSheets τ d A i)) →
    P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ) →
    fullRings (fullModel h hc hc1 k B gap χ) τ α S ε E →
    (∀ f, f ≠ .inl k → 40*Real.sqrt τ ≤ ‖centrePoint A (.inl k)-centrePoint A f‖) →
    ∀ X ∈ P (.inl k), centreRadius A (.inl k) X = 4*Real.sqrt τ → X ∈ retainedSheets A τ d := by
  obtain ⟨ε₀,hε₀,seam⟩ := full_seam (U := U) (V := V)
  refine ⟨ε₀,hε₀,?_⟩
  intro c τ d α S ε E A P hc hc1 hn hT ht hs set hsep hε hε1 h k B gap χ bd eP rings far X hX hR
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  rw [eP] at hX
  obtain ⟨i,y,hy,rfl⟩ := full_rim_point hc hc1 hρ hε hε1 h k B gap χ rings hX hR
  obtain ⟨g,W,_⟩ := seam hc hc1 hn hT ht hs set hsep h i k B gap χ (bd i) eP rings.1 far
  exact W.rim_sheet hρ (mem_univ y) hy

/-- The regularity of the bridges of a doubling: their heights are regular and their graphs extend over the seams to charts
of the doubling. -/
structure bridgesCharted {c τ d r : ℝ} (A : FiniteDoublingData c U V) (P : U ⊕ V → Set ExteriorAmbient)
    (a : collarAtlas A τ d r) (D : HalfInputs V) (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d)
    (B gap : U → ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (α' : ℝ) : Prop where
  small : Real.sqrt τ ≤ 1/10000000
  full_heights : ∀ k, fullHeights h hc hc1 k (B k) (gap k) α'
  half_heights : ∀ j, heightsRegular (D.chartBridge a j) (Real.sqrt τ)
  full_seam : ∀ k, seamChartedBy A τ d P (.inl k) univ fun i y => centrePoint A (.inl k)+fullAxesAt A hc hc1 k
    (flatGraph ((fullModel h hc hc1 k (B k) (gap k) χ).f (sheetSign i)) y)
  half_seam : ∀ j, seamChartedBy A τ d P (.inr j) halfPlane fun i y => halfFrame c (A.boundaryAngle j)
    (collarGraph (D.chartBridge a j) (Real.sqrt τ) (sheetSign i) y)

/-- **The mean curvature of a doubling exists**, from the data of its bridges. -/
theorem window_curvature {G K L δ S ε S' ε' : ℝ} (hg : 0 < G) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (hε' : 0 < ε') (hε1' : ε' ≤ 1/16) :
    ∃ ε₀ κ : ℝ, 0 < ε₀ ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      Real.sqrt τ ≤ ε₀ → smallWindow d τ κ A → smallWindow d τ 1 A → properCutPair τ d A →
      collarBound A τ d (1/2) → separateShells A τ → ∀ {ε₁ : ℝ}, seamGap A ε₁ →
      fullShellControl A τ d 1 → fullShellDifference A τ d →
      ∀ {P : U ⊕ V → Set ExteriorAmbient}, doublingSetting A τ d P → nearCentres A τ d → centresApart A δ →
      ∀ {r α E : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs V), D.valid a K →
      (∀ j, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j)) →
      (∀ j, P (.inr j) = range (D.patch a j) ∧ halfRings (D.chartBridge a j) τ α S ε E) →
      ∀ (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d)
        (B gap : U → ℝ × ℝ → ℝ) (χ : ℝ → ℝ) {α' K' E' : ℝ},
      (∀ k, fullMatchedData A τ d α' K' k (B k) (gap k) ∧
        P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
          (fullModel h hc hc1 k (B k) (gap k) χ).patch (Real.sqrt τ) ∧
        fullRings (fullModel h hc hc1 k (B k) (gap k) χ) τ α' S' ε' E') →
      bridgesCharted A P a D hc hc1 h B gap χ α' ∧ ∀ ν : ExteriorAmbient → ExteriorAmbient, ∃ H : ExteriorAmbient → ℝ,
        ∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X) := by
  obtain ⟨ε₂,κ,hε₂,hκ,graphs⟩ := window_collarGraphs (U := U) (V := V) (η := 1) hg one_pos
  obtain ⟨r',_,local_⟩ := window_half_local (U := U) (V := V) hg
  obtain ⟨ε₃,hε₃,plat⟩ := full_plateau_regular (U := U) (V := V)
  obtain ⟨ε₄,hε₄,out⟩ := full_outer_regular (U := U) (V := V)
  obtain ⟨ε₅,hε₅,seam⟩ := full_seam_charted (U := U) (V := V)
  obtain ⟨ε₆,hε₆,rim⟩ := full_rim_sheet (U := U) (V := V)
  refine ⟨min (min ε₂ ε₃) (min (min ε₄ ε₅) (min (min (1/10000000) ε₆) (δ/10))),κ,by positivity,hκ,?_⟩
  filter_upwards [graphs,local_,window_half_heights (U := U) (V := V) hg hK,
    doubling_sheets_immersed (U := U) (V := V) hg hL,baseAway_separated (U := U) (V := V) hg,
    fullShell_separated (U := U) (V := V) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d gr lo heights imm away shell hd hd1 u hu τ A hbg hbw hfw hp hh hs hw hw1 hprop hb hsep ε₁ gap₁ ctrl diff
      P set N apart r α E a D hD hgap hV hc hc1 h B gap χ α' K' E' hU
  change 0 < d at hd
  obtain ⟨t₁,t₂⟩ := le_min_iff.mp hs
  obtain ⟨s₂,s₃⟩ := le_min_iff.mp t₁
  obtain ⟨t₂,t₃⟩ := le_min_iff.mp t₂
  obtain ⟨s₄,s₅⟩ := le_min_iff.mp t₂
  obtain ⟨t₄,s₇⟩ := le_min_iff.mp t₃
  obtain ⟨s₆,s₈⟩ := le_min_iff.mp t₄
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hn : 1/4 ≤ neckScale (realizationCriticalParameter d) := critical_neck_lower hd hd1
  have hT : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d := by
    rw [realizationCriticalHeight]
    linarith [Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  have small₁ : Real.sqrt τ ≤ 1/400 := s₆.trans (by norm_num)
  have small₄ : 4*Real.sqrt τ < 1 := by linarith
  have im := imm u hu A hbg hbw hfw hp
  have sr : sheetsRegular A τ d := fun i q hq => im q (away u hu A hh q hq.1) i
  have shr : shellsRegular A τ d := fun i j q hq =>
    (im q (shell u hu A ε₁ gap₁ hsep j q hq).1 i).imp fun _ h => h.1
  obtain ⟨w,loc⟩ := lo u hu A hh hw1 hb hsep
  obtain ⟨_,W⟩ := gr u hu A hh s₂ hw hprop r a
  have hr (j : V) := heights u hu A hh hp hw1 hb hsep im w a D hD j (hgap j)
    (fun i => ⟨(W i j).2.1,fun y hy => by simpa only [one_mul] using ((W i j).2.2 y hy).1⟩)
  have fr (k : U) : fullHeights h hc hc1 k (B k) (gap k) α' := by
    obtain ⟨m,_,_⟩ := hU k
    refine ⟨?_,fun i => ⟨plat d hd hd1 τ ht s₃ A hp hsep α' K' k (B k) (gap k) m _,
      out hc hc1 hn ht s₄ ctrl diff shr h i k⟩⟩
    obtain ⟨_,_,_,_,_,_,hB,_⟩ := m
    exact hB
  have far (e f : U ⊕ V) (hf : f ≠ e) : 40*Real.sqrt τ ≤ ‖centrePoint A e-centrePoint A f‖ := by
    linarith [apart e f hf.symm]
  have seam₁ (k : U) := seam hc hc1 hn hT ht s₅ set hsep sr h k (B k) (gap k) χ α' (fun i => fullSheetBounds_of ctrl diff i k)
        (hU k).2.1 (hU k).2.2.1 (fr k) (far _)
  have seam₂ (j : V) := half_seam_charted hc hc1 hT ht small₁ set sr w a D j (hV j).1 (hV j).2.1 (hr j) hsep
        (fun i => loc i j) (far _)
  have seams : ∀ e, seamCharted A τ d P e := by
    rintro (k | j)
    · exact (seam₁ k).charted
    · exact (seam₂ j).charted
  have rims : ∀ e, ∀ X ∈ P e, centreRadius A e X = 4*Real.sqrt τ → X ∈ retainedSheets A τ d := by
    rintro (k | j)
    · exact rim hc hc1 hn hT ht s₈ set hsep hε' hε1' h k (B k) (gap k) χ
        (fun i => fullSheetBounds_of ctrl diff i k) (hU k).2.1 (hU k).2.2 (far _)
    · intro X hX hR
      rw [(hV j).1] at hX
      obtain ⟨i,y,hy,hy',rfl⟩ := half_rim_point hρ small₄ hS hε hε1 a D j (hV j).2 hX hR
      exact (half_seam hc hc1 hT ht small₁ set w a D i j (hV j).1 (hV j).2.1 hsep (loc i j) (far _)).rim_sheet hρ hy hy'
  have inner : ∀ e, ∀ X ∈ P e, centreRadius A e X ≠ 4*Real.sqrt τ →
      ∃ Φ S y, surfaceChart (doublingSurface A τ d P) Φ S y ∧ Φ y = X := by
    rintro (k | j)
    · exact fun X => full_inner_chart set hc hc1 hρ hε' hε1' h k (B k) (gap k) χ (hU k).2.1 (hU k).2.2 (fr k)
    · exact fun X => half_inner_chart set hρ small₄ hS hε hε1 a D j (hV j).1 (hV j).2 (hr j)
  exact ⟨⟨s₆,fr,hr,seam₁,seam₂⟩,doubling_curvature_rim set N hc hc1 hn hρ s₆ sr seams rims inner⟩

end SteklovLean.Realization.Finite.StackOuter
