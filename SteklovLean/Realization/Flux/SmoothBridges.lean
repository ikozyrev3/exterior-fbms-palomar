module

public import SteklovLean.Realization.Finite.DoublingSheetExists
public import SteklovLean.Realization.Flux.CapCharts
public import SteklovLean.Realization.Flux.SmoothSeams

@[expose] public section

/-!
# Charts of class `C³` on the bridges

`half_patch_smooth`, `full_inner_smooth`: every point of a half bridge, and every point of a full bridge inside the seams, has a
chart of class `C³` of the surface (`smoothAt`). `matched_smooth`, `genusZero_smooth`: the seams of the constructed doublings have
such charts, uniformly in the forces.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
  SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.FreeBoundary
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- The surface `M` has a chart of class `C³` at `X`. -/
def smoothAt (M : Set E3) (X : E3) : Prop := ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X ∧ ContDiffAt ℝ 3 Φ y

/-- **The points of a half bridge.** -/
theorem half_patch_smooth {B : StackHalfBridge} {τ α S ε E : ℝ} (rings : halfRings B τ α S ε E) (hρ : 0 < Real.sqrt τ)
    (hρ1 : 4*Real.sqrt τ < 1) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (reg : heightsRegular B (Real.sqrt τ)) {M : Set E3}
    {L : E3 ≃ₗᵢ[ℝ] E3} (pl : halfPlaced B (Real.sqrt τ) L M)
    (c₃ : ∀ x : Plane, |x.1| ≤ S → |x.2| ≤ 4 → ContDiffAt ℝ 3 (coreChart B) x)
    (seam : ∀ i : Fin 2, ∀ y ∈ halfPlane, flatRadius y = 4*Real.sqrt τ → ∃ Ψ, ContDiffAt ℝ 3 Ψ y ∧ surfaceChart M Ψ halfPlane y ∧
      Ψ y = L (collarGraph B (Real.sqrt τ) (sheetSign i) y))
    {Y : E3} (hY : Y ∈ range (B.rectangle (Real.sqrt τ))) : smoothAt M (L Y) := by
  obtain ⟨hv,small,lo₂,lo₁,err,_⟩ := rings
  let ρ := Real.sqrt τ
  have fin {Φ : Plane → E3} {T : Set Plane} {y : Plane} (ch : surfaceChart (range (B.rectangle ρ)) Φ T y) (e : Φ y = Y)
      (s : ContDiffAt ℝ 3 Φ y) (hr : flatRadius (chartPlane Y) ≠ 4*ρ) : smoothAt M (L Y) := by
    have mv := chart_move ch 0 L
    simp only [zero_add] at mv
    exact ⟨fun x => L (Φ x),T,y,chart_enlarge mv pl.1 (by rw [e]; exact pl.2 Y hY hr),congrArg L e,
      L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y s⟩
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have lo0 : 0 < B.a/ε := div_pos d1 hε
  rcases patch_cases hv hρ hε hε1 hS err hY with ⟨x,hx,hxS,e⟩ | ⟨e,he,y,hy,y₁,y₂,eY⟩
  · have pi4 : |x.2| ≤ 4 := (show |x.2| ≤ Real.pi/2 from hx).trans (by linarith [Real.pi_le_four])
    obtain ⟨cat,e₁,_⟩ := err.1 x hxS pi4
    have s := c₃ x hxS pi4
    have s₂ : ContDiffAt ℝ 2 (coreChart B) x := s.of_le (by norm_num)
    have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (show |x.2| ≤ Real.pi/2 from hx))
    have ch : B.a*Real.cosh x.1 ≤ B.a*Real.cosh (S+1) :=
      mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; linarith) d1.le
    have ch1 : B.a*1 ≤ B.a*Real.cosh x.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
    have lt : forcedFactor B.χ B.a B.k B.c x.1 x.2 < ρ := by linarith [dev.2]
    refine fin ⟨s₂,injective_of_detJet s₂ (e₁ x (mem_ball_self one_pos)).1,halfStrip_convex,halfStrip_fat,hx,
      core_nhds hv hx lt s.continuousAt⟩ e.symm s ?_
    rw [e,core_radius hx (by linarith [dev.1]) (by linarith)]
    exact (show _ < 4*ρ by linarith).ne
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    have y₃ : B.a*(Real.cosh 1+1) < flatRadius y := by rcases y₁ with h | h <;> linarith
    rcases y₂.eq_or_lt with h | h
    · obtain ⟨Ψ,s,ch,e₀⟩ := seam i y hy h
      exact ⟨Ψ,_,y,ch,e₀.trans (congrArg L eY.symm),s⟩
    · obtain ⟨G,hG,e⟩ := collar_extension hv (sheetSign_abs i) reg hy y₃ h
      have x1 : y.1 < 1 := by
        have : y.1 ≤ flatRadius y := (le_abs_self _).trans (Real.abs_le_sqrt (by
          unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
        linarith
      obtain ⟨s,inj⟩ := graph_chart_regular hG x1
      have ev : collarGraph B ρ (sheetSign i) =ᶠ[𝓝[halfPlane] y] chartGraph G := chartGraph_congr e
      have e₀ : collarGraph B ρ (sheetSign i) y = chartGraph G y := ev.self_of_nhdsWithin hy
      refine fin ⟨s.of_le (by norm_num),inj,halfPlane_convex,halfPlane_fat,hy,?_⟩ (e₀.symm.trans eY.symm) (s.of_le (by norm_num)) ?_
      · change map (chartGraph G) _ = 𝓝[_] (chartGraph G y)
        rw [← e₀,← (collar_graph hv hρ1 (sheetSign_abs i)).2.2.1 y hy y₃ h]
        exact Filter.map_congr ev.symm
      · rw [eY,(plane_collar hρ1 y₂).1]
        exact h.ne

section doubling
variable {U V : Type} [Fintype U] [Fintype V]

section
variable {c τ d r r' : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- **The points of a full bridge inside the seams.** -/
theorem full_inner_smooth (set : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < Real.sqrt τ)
    {α α' S ε E : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/16) (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ)
    (eP : P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ))
    (rings : fullRings (fullModel h hc hc1 k B gap χ) τ α S ε E) (reg : fullHeights h hc hc1 k B gap α')
    (c₃ : ∀ x : Plane, |x.1| ≤ S → |x.2| ≤ 4 → ContDiffAt ℝ 3 (fullModel h hc hc1 k B gap χ).core x)
    {X : ExteriorAmbient} (hX : X ∈ P (.inl k)) (hr : centreRadius A (.inl k) X ≠ 4*Real.sqrt τ) :
    smoothAt (doublingSurface A τ d P) X := by
  obtain ⟨hv,small,lo₂,lo₁,err,_⟩ := rings
  set T := fullModel h hc hc1 k B gap χ
  let ρ := Real.sqrt τ
  let p := centrePoint A (.inl k)
  let L := fullAxesAt A hc hc1 k
  have nb := set.patch_nhds hX hr
  have sub : P (.inl k) ⊆ doublingSurface A τ d P := fun Y hY => .inr (mem_iUnion.mpr ⟨_,hY⟩)
  have fin {Φ : Plane → ExteriorAmbient} {y : Plane} (ch : surfaceChart (T.patch ρ) Φ univ y) (e : p+L (Φ y) = X)
      (s : ContDiffAt ℝ 3 Φ y) : smoothAt (doublingSurface A τ d P) X := by
    refine ⟨fun x => p+L (Φ x),univ,y,chart_enlarge (M := P (.inl k)) ?_ sub (by rw [e]; exact nb),e,
      contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y s)⟩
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
    refine fin (y := x) ⟨s,injective_of_detJet s (e₁ x (mem_ball_self one_pos)).1,convex_univ,fat,mem_univ _,?_⟩ eY (c₃ x hxS hx2)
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
    refine fin (y := y) ⟨s.of_le (by norm_num),inj,convex_univ,fat,mem_univ _,?_⟩ (by rw [← ev.self_of_nhds]; exact eY) (s.of_le (by norm_num))
    rw [nhdsWithin_univ,← ev.self_of_nhds,← Filter.map_congr ev]
    exact (full_collar_graph hv tl hs).2.2.1 y y₃ y₄

end

/-- The seams of the bridges have charts of class `C³`. -/
def bridgesSmooth {c τ d r : ℝ} (A : FiniteDoublingData c U V) (P : U ⊕ V → Set ExteriorAmbient)
    (a : collarAtlas A τ d r) (D : HalfInputs V) (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d)
    (B gap : U → ℝ × ℝ → ℝ) (χ : ℝ → ℝ) : Prop :=
  (∀ k, seamSmoothBy A τ d P (.inl k) univ fun i y => centrePoint A (.inl k)+fullAxesAt A hc hc1 k
    (flatGraph ((fullModel h hc hc1 k (B k) (gap k) χ).f (sheetSign i)) y)) ∧
  ∀ j, seamSmoothBy A τ d P (.inr j) halfPlane fun i y => halfFrame c (A.boundaryAngle j)
    (collarGraph (D.chartBridge a j) (Real.sqrt τ) (sheetSign i) y)

/-- **The seams of a doubling**, from the data of its bridges. -/
theorem window_smooth {G K L δ S ε S' ε' : ℝ} (hg : 0 < G) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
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
      sheetsRegular A τ d ∧ bridgesSmooth A P a D hc hc1 h B gap χ := by
  obtain ⟨ε₂,κ,hε₂,hκ,graphs⟩ := window_collarGraphs (U := U) (V := V) (η := 1) hg one_pos
  obtain ⟨r',_,local_⟩ := window_half_local (U := U) (V := V) hg
  obtain ⟨ε₃,hε₃,plat⟩ := full_plateau_regular (U := U) (V := V)
  obtain ⟨ε₄,hε₄,out⟩ := full_outer_regular (U := U) (V := V)
  obtain ⟨ε₅,hε₅,seam⟩ := full_seam_smooth (U := U) (V := V)
  refine ⟨min (min ε₂ ε₃) (min (min ε₄ ε₅) (min (1/10000000) (δ/10))),κ,by positivity,hκ,?_⟩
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
  obtain ⟨s₆,s₇⟩ := le_min_iff.mp t₃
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
  have seam₂ (j : V) := half_seam_smooth hc hc1 hT ht small₁ set sr w a D j (hV j).1 (hV j).2.1 (hr j) hsep
        (fun i => loc i j) (far _)
  exact ⟨sr,seam₁,seam₂⟩

/-- **The seams of the doublings with `γ ≥ 1`.** -/
theorem matched_smooth (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered → (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) →
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            let Q := fun e => range (mixedBridge G (D.patch a) e)
            D.valid a L → (∀ i, h.attached hu hu1 i (G i)) →
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) →
            mixedAttachment A τ d G (D.patch a) → centresApart A δ →
            sheetsRegular A τ d ∧ bridgesSmooth A Q a D hu hu1 h B gap χ := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨M,hM,bound⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_,_,set⟩ := matched_sheet_setting γ b
  obtain ⟨ε₁,_,_,seam⟩ := matched_seam_gap γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨S',ε',C₂,_,⟨hε',hε1'⟩,_,full⟩ := matched_full_rings γ b hc he hs hn hm hK ha ha1
  obtain ⟨ε₀,κ,hε₀,hκ,cur⟩ := window_smooth (U := ZMod γ) (V := ZMod b) (S' := S') gp hL hM hδ hS.le hε hε1 hε' hε1'
  obtain ⟨_,_,win⟩ := matched_normal_window γ b hε₀ hκ
  filter_upwards [bound,set,seam,half,full,cur,win] with d bound set seam half full cur win F hF z hz A τ h a B gap
    P v ho hB hP hu hu1 G D Q hD hg hq hatt apart
  obtain ⟨_,hbg,hbw,hfw,_⟩ := bound F hF z hz
  obtain ⟨hv,_,_,_,hp,hh,hsq,sm,sm',cut,cb,hsep,ctrl,diff⟩ := win F hF z hz
  obtain ⟨_,_,N,set⟩ := set F hF z hz
  have fl (i : ZMod γ) := full F hF z hz hu hu1 h ho i (B i) (gap i) (hB i)
  exact cur _ hv A hbg hbw hfw hp hh hsq sm sm' cut cb hsep (seam F hF z hz).1 ctrl diff
    (P := Q) (set h a hu hu1 hg hq hatt) N apart (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a D hD (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.2)
    (fun j => ⟨rfl,half F hF z hz a P v hP hD j⟩) hu hu1 h B gap χ
    (α' := α) (E' := C₂*(τ^2*|Real.log τ|^2)) (fun i => ⟨hB i,(fl i).2,(fl i).1⟩)

/-- **The seams of the doublings of genus zero.** -/
theorem genusZero_smooth (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
        polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
        let F := D.patch a
        let Q : Fin 0 ⊕ ZMod b → Set ExteriorAmbient := Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)
        D.valid a K → IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) → centresApart A δ →
        ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d),
          sheetsRegular A τ d ∧ bridgesSmooth A Q a D hu hu1 h (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) χ := by
  have gp := genusZeroGamma_pos b
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  obtain ⟨_,_,set⟩ := genusZero_sheet_setting b
  obtain ⟨ε₁,_,_,seam⟩ := genusZero_seam_gap b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨ε₀,κ,hε₀,hκ,cur⟩ := window_smooth (U := Fin 0) (V := ZMod b) (S' := 1) gp hK hl hδ hS.le hε hε1 hε hε1
  filter_upwards [set,seam,half,cur,hlim,genusZero_window_height b hε₀ hκ,genusZero_window_height b one_pos one_pos,
    genusZero_proper_cuts b,genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set seam half cur hbg w w1 p cb rim hd hd1 A τ a B v hf hk D F Q hD emb hq hatt apart
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨_,N,set⟩ := set
  have res (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
      (h : fullGraphs A τ d) := cur _ le_rfl A hbg.le
    (by
      simp [A,genusZeroNativeData,ZMod.card]
      unfold L
      linarith [abs_nonneg (-genusZeroGamma b)])
    (by simpa [A,genusZeroNativeData] using hl.le) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    w.1 w.2.2 w1.2.2 p.2 cb rim.1 seam.1 (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)
    (P := Q) (set a emb hq hatt) N apart (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a D hD (fun j => hf.2 j) (fun j => ⟨rfl,half a B v hf hk hD j⟩)
    hu hu1 h (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) χ (α' := α) (K' := K) (E' := 0)
    (fun k => Fin.elim0 k)
  exact res

end doubling

end SteklovLean.Realization.Flux
