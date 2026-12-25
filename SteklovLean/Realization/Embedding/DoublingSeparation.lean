module

public import SteklovLean.Realization.Embedding.BridgeBands
public import SteklovLean.Realization.Embedding.Ordering
public import SteklovLean.Realization.Finite.DoublingHalfData

@[expose] public section

/-! Separation of the pieces of the doubling. There are two sheets, and every bridge joins
both of them, so the pieces not joined by a bridge are the pairs of different bridges. They
stay at a distance bounded below independently of `d`. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.ForceBallField


/-- A half bridge of the doubling lies in the ball of radius `15√τ` about its centre. -/
theorem half_bridge_near {U V : Type} [Fintype U] [Fintype V] {G K : ℝ} (hg : 0 < G) (hK : 0 < K) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d+2) →
      Real.sqrt τ ≤ ε → smallWindow d τ κ A → properCutPair τ d A →
      ∀ {r : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs V), D.valid a K → ∀ j,
        ∀ X ∈ range (D.patch a j), dist X (centrePoint A (.inr j)) ≤ 15*Real.sqrt τ := by
  obtain ⟨ε,κ,hε,hκ,graphs⟩ := window_collarGraphs (U := U) (V := V) (η := 1) hg one_pos
  refine ⟨ε,κ,hε,hκ,?_⟩
  filter_upwards [graphs,window_chartBridge_valid (U := U) (V := V) hg hK,
    waist_eventually_small hg (show (0:ℝ) < 1/64 by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d graphs val small hd hd1 u hu τ A hh hsq sm cut r a D hD j X hX
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (finiteDoublingWaistScale_pos _ _)
  have hs : Real.sqrt τ ≤ 1/64 := small u hu
  obtain ⟨_,H⟩ := graphs _ hu A hh hsq sm cut r a
  have V : (D.chartBridge a j).valid (Real.sqrt τ) := val _ hu A a D hD j fun i =>
    ⟨(H i j).2.1,fun y hy => ((H i j).2.2 y hy).1.trans_eq (one_mul _)⟩
  rw [D.patch_range a j] at hX
  obtain ⟨Y,hY,rfl⟩ := hX
  have hY' : Y ∈ range ((halfBridgeOf D.χ (D.a j) (D.b j) (D.B j) (D.v j)
      (a.outerData j)).rectangle (Real.sqrt τ)) := hY
  rw [valid_range V] at hY'
  obtain ⟨⟨h1,h2,h3,h4,h5⟩,⟨h6,h7,h8,_⟩,h9,_⟩ := V
  have near := half_patch_local h1 h2 h3 h4 h5 h6 h7 h8 hρ (by linarith) h9 hY'
  have e := (halfFrame_height hc.1 hc.2 (A.boundaryAngle j) (halfFrame (realizationCriticalParameter d) (A.boundaryAngle j) Y)).2
  rw [LinearIsometryEquiv.symm_apply_apply] at e
  rw [dist_eq_norm]
  exact e.symm.trans_le near

/-- Pieces within `15√τ` of separated centres are at distance at least `ε/2`. -/
theorem bridges_apart {U V : Type} {d ε τ : ℝ} (hd : 0 < d) (hd1 : d < 1/2) (hε : 0 < ε)
    {A : FiniteDoublingData (realizationCriticalParameter d) U V} (hg : seamGap A ε)
    (hs : Real.sqrt τ ≤ ε/256) {P : U ⊕ V → Set ExteriorAmbient}
    (hP : ∀ e, ∀ X ∈ P e, dist X (centrePoint A e) ≤ 15*Real.sqrt τ) :
    ∀ e f, e ≠ f → ∀ X ∈ P e, ∀ Y ∈ P f, ε/2 ≤ dist X Y := by
  intro e f hef X hX Y hY
  have h1 : 6*ε ≤ 8*dist (centrePoint A e) (centrePoint A f) := (hg.2 e f hef).trans
    (ambient_chord_lower (critical_neck_lower hd hd1) (seamPole A e) (seamPole A f))
  have h2 := dist_triangle4 (centrePoint A e) X Y (centrePoint A f)
  rw [dist_comm (centrePoint A e) X] at h2
  linarith [hP e X hX,hP f Y hY]

/-- The two sheets of an embedded family are disjoint. -/
theorem sheets_disjoint {U V : Type} [Fintype U] [Fintype V] {c τ d : ℝ} {A : FiniteDoublingData c U V}
    (h : IsClosedEmbedding (verticalFamily A τ d)) :
    Disjoint (outerSheet c (doublingSheets τ d A 0) '' verticalSheets A τ d 0)
      (outerSheet c (doublingSheets τ d A 1) '' verticalSheets A τ d 1) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
  have h1 := h.injective (show verticalFamily A τ d ⟨1,q,hq⟩ = verticalFamily A τ d ⟨0,p,hp⟩ from e)
  exact (show (1 : Fin 2) ≠ 0 by decide) (congrArg Sigma.fst h1)

/-- **Separation, doubling with full bridges**, uniformly in the force ball. Different bridges
are at distance at least `δ`, which does not depend on `d`. The two sheets are disjoint, and
separated in auxiliary height by `τ|log τ|/150` over every common base point. -/
theorem matched_separation (γ b : ℕ) [NeZero γ] [NeZero b] {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = ForceBallField.input γ b (ForceBallField.branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        let c := realizationCriticalParameter d
        let u := doublingSheets τ d A
        (∀ q ∈ baseAway A (Real.sqrt τ),
          1/150 * (τ*|Real.log τ|) ≤ baseOmega c q * u 1 q - baseOmega c q * u 0 q) ∧
        Disjoint (outerSheet c (u 0) '' verticalSheets A τ d 0)
          (outerSheet c (u 1) '' verticalSheets A τ d 1) ∧
        ∀ {r α : ℝ} (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ),
          h.ordered → (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
          ∀ (hu : 0 < c) (hu1 : c < 1) (D : HalfInputs (ZMod b)), D.valid a L →
          let G := fun i => h.cylinder hu hu1 i (B i) (gap i) D.χ
          ∀ e f, e ≠ f → ∀ X ∈ range (mixedBridge G (D.patch a) e),
            ∀ Y ∈ range (mixedBridge G (D.patch a) f), δ ≤ dist X Y := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨ε,hε,_,seam⟩ := matched_seam_gap γ b
  obtain ⟨ε₁,κ,hε₁,hκ,near⟩ := half_bridge_near (U := ZMod γ) (V := ZMod b) gp hL
  obtain ⟨_,_,win⟩ := matched_normal_window γ b hε₁ hκ
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [near,win,seam,matched_ordering γ b,matched_vertical_embedding (γ := γ) (b := b),
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),
    waist_eventually gp (fullGraphs.cylinder_bound (U := ZMod γ) (V := ZMod b) K hK),
    waist_eventually_small gp (show 0 < ε/256 by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d near win seam ord emb ctl full small hd hd1 F hF z hz A τ c u
  change 0 < d at hd
  obtain ⟨hv,_,_,_,_,hh,hsq,sm,_,cut,_⟩ := win F hF z hz
  obtain ⟨z₁,h₁,_,o,_⟩ := ord F hF
  obtain ⟨z₂,h₂,_,e₂,_⟩ := emb F hF
  obtain ⟨z₃,h₃,_,c₃⟩ := ctl F hF
  obtain rfl : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  obtain rfl : z₂ = z₁ := Subtype.ext (h₂.trans hz.symm)
  obtain rfl : z₃ = z₂ := Subtype.ext (h₃.trans hz.symm)
  refine ⟨o,sheets_disjoint e₂,?_⟩
  intro r α h a B gap ho hdata hu hu1 D hD G
  refine bridges_apart hd hd1 hε (seam F hF _ hz).1 (small _ hv) ?_
  rintro (i|j) X hX
  · obtain ⟨q,rfl⟩ := hX
    obtain ⟨hc,he,hs,hn,hm,_⟩ := hD
    exact full _ hv (critical_neck_lower hd hd1) c₃ hu hu1 h ho i α (B i) (gap i) (hdata i) D.χ
      hc he hs hn hm q
  · exact near _ hv A hh hsq sm cut a D hD j X hX

/-- **Separation, doubling with half bridges only.** -/
theorem genusZero_separation (b : ℕ) [NeZero b] {K : ℝ} (hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let c := realizationCriticalParameter d
      let u := doublingSheets τ d A
      (∀ q ∈ baseAway A (Real.sqrt τ),
        1/6 * (τ*|Real.log τ|) ≤ baseOmega c q * u 1 q - baseOmega c q * u 0 q) ∧
      Disjoint (outerSheet c (u 0) '' verticalSheets A τ d 0)
        (outerSheet c (u 1) '' verticalSheets A τ d 1) ∧
      ∀ {r : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs (ZMod b)), D.valid a K →
        ∀ i j, i ≠ j → ∀ X ∈ range (D.patch a i), ∀ Y ∈ range (D.patch a j), δ ≤ dist X Y := by
  have gp := genusZeroGamma_pos b
  obtain ⟨ε,hε,_,seam⟩ := genusZero_seam_gap b
  obtain ⟨ε₁,κ,hε₁,hκ,near⟩ := half_bridge_near (U := Fin 0) (V := ZMod b) gp hK
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [near,genusZero_window_height b hε₁ hκ,seam,genusZero_ordering b,
    genusZero_vertical_embedding b,genusZero_proper_cuts b,
    waist_eventually_small gp (show 0 < ε/256 by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d near win seam ord emb cut small hd hd1 A τ c u
  change 0 < d at hd
  refine ⟨ord.1,sheets_disjoint emb,?_⟩
  intro r a D hD i j hij
  exact bridges_apart hd hd1 hε seam.1 (small _ le_rfl)
    (P := Sum.elim (fun k => Fin.elim0 k) fun j => range (D.patch a j)) (by
      rintro (k|j) X hX
      · exact Fin.elim0 k
      · exact near _ le_rfl A (fun k => Fin.elim0 k) win.1 win.2.2 cut.2 a D hD j X hX)
    (.inr i) (.inr j) (fun e => hij (Sum.inr_injective e))

end SteklovLean.Realization.Embedding
