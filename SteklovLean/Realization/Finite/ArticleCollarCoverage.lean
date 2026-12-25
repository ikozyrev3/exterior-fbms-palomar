module

public import SteklovLean.Realization.Finite.ArticleCollarPreimage

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Covering the entire interpolation half-annulus by the signed outer sheets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c : ℝ} {U V : Type} [Fintype U] [Fintype V]

theorem collarChart_zero (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    (collarChart (edgeMark c θ,0)).1 = 0 := by
  have h := (collarChart_base hc hc1 θ).eq_of_nhds
  simp only [add_zero,articleHorizontalProjection,articleAnnulusVerticalParam,
    articleActualAnnulusChart_center hc hc1] at h
  exact h

def halfAnnulus (ρ : ℝ) : Set Plane :=
  {y | 0 ≤ y.1 ∧ 3*ρ ≤ physicalRadiusFlatDisplacement y ∧ physicalRadiusFlatDisplacement y ≤ 4*ρ}

theorem halfAnnulus_norm {ρ : ℝ} {y : Plane} (hy : y ∈ halfAnnulus ρ) :
    2*ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 4*ρ := by
  refine ⟨?_,(physicalRadiusFlatDisplacement_norm_bounds y).1.trans hy.2.2⟩
  by_contra! h
  have hx := (norm_fst_le y).trans_lt h
  have hz := (norm_snd_le y).trans_lt h
  rw [Real.norm_eq_abs,abs_lt] at hx hz
  have hs := physicalRadiusFlatDisplacement_sq y
  nlinarith [hy.2.1,norm_nonneg y,mul_pos (sub_pos.mpr hx.2) (show 0 < 2*ρ+y.1 by linarith),
    mul_pos (sub_pos.mpr hz.2) (show 0 < 2*ρ+y.2 by linarith)]

def wideHalfAnnulus (ρ : ℝ) : Set Plane :=
  {y | 0 ≤ y.1 ∧ 2*ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 9*ρ/2}

theorem halfAnnulus_subset_wide {ρ : ℝ} (hρ : 0 ≤ ρ) :
    halfAnnulus ρ ⊆ wideHalfAnnulus ρ := by
  intro y hy
  obtain ⟨hl,hu⟩ := halfAnnulus_norm hy
  exact ⟨hy.1,hl,by linarith⟩

def wideCollarCovers (A : FiniteDoublingData c U V) (τ d r : ℝ) :=
  ∀ (i : Fin 2) (j : V) (y : Plane), y ∈ wideHalfAnnulus (Real.sqrt τ) →
    let θ := A.boundaryAngle j
    ∃ q ∈ collarPatch A τ r θ,
      ‖collarLift θ q‖ ≤ 10*Real.sqrt τ ∧
      centreDistance (boundaryCylinderPoint c θ) q ≤ 15*Real.sqrt τ ∧
      collarCoord c θ (outerSheet c (doublingSheets τ d A i) q) = y

theorem wideCollarCovers_of_small {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d ≤ 1/2 → 0 < τ → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, separateShells A τ →
      collarBound A τ d (1/2) →
      (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      wideCollarCovers A τ d r := by
  obtain ⟨δ,hδ,B⟩ := wideHalfBox_mem_collar (U := U) (V := V)
  obtain ⟨ε,hε,H⟩ := uniform_collarChart_error (m := 1/10) (by norm_num) (by norm_num)
  obtain ⟨a,ha,E⟩ := outerSheet_sphere
  obtain ⟨b,hb',D⟩ := collarSource_bounds
  refine ⟨min (min δ b) (min (ε/20) (min (r/20) (min (a/2) (1/20)))),by positivity,?_⟩
  intro d τ hd hd1 ht hs A hsep hb hf i j y hy θ
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hc0 : 0 < c := hc.1
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hs
  simp only [le_min_iff] at hs
  obtain ⟨⟨hs₁,hsb⟩,hs₂,hs₃,hs₄,hs₅⟩ := hs
  let S := halfBox y (ρ/2)
  let q := collarSource c θ
  let f := doublingSheets τ d A i
  let w := fun x => (collarLift θ (q x),f (q x))
  let P := fun x => collarCoord c θ (outerSheet c f (q x))
  obtain ⟨hl,hu⟩ := hy.2
  have hq (x) (hx : x ∈ S) : q x ∈ collarSet A ρ ∧ ‖collarLift θ (q x)‖ ≤ 10*ρ ∧
      collarLift θ (q x) = c⁻¹ • x := B hc2 hc.2 ht hs₁ A hsep j y hl hu x hx
  have hw (x) (hx : x ∈ S) : ‖w x‖ ≤ 10*ρ := by
    rw [Prod.norm_def]
    exact max_le (hq x hx).2.1 (by
      change ‖f (q x)‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (hf i _ (hq x hx).1).trans (by change ρ ≤ _; linarith))
  have he (x) (hx : x ∈ S) : ‖w x‖ < ε := (hw x hx).trans_lt (by linarith)
  have heq (x) : (collarChart (edgeMark c (Real.Angle.toReal θ),w x)).1 = P x := collarChart_graph θ (q x) f
  have hbase (x) (hx : x ∈ S) : c • (w x).1 = x := by
    change c • collarLift θ (q x) = x
    rw [(hq x hx).2.2,smul_inv_smul₀ hc0.ne']
  have hdisp (x) (hx : x ∈ S) : ‖P x-x‖ ≤ ρ/2 := by
    have h := H hd hd1 θ 0 (w x) (by simpa using hε) (he x hx)
    change ‖(collarChart (edgeMark c (Real.Angle.toReal θ),w x)).1 - (collarChart (edgeMark c (Real.Angle.toReal θ),0)).1 -
      c • ((w x).1-0)‖ ≤ 1/10/2 * ‖w x-0‖ at h
    rw [heq,collarChart_zero hc.1 hc.2,sub_zero,sub_zero,sub_zero,hbase x hx] at h
    linarith [hw x hx]
  have hlip (x) (hx : x ∈ S) (z) (hz : z ∈ S) :
      ‖P z-P x-(z-x)‖ ≤ 1/2*‖z-x‖ := by
    have h := H hd hd1 θ (w x) (w z) (he x hx) (he z hz)
    change ‖(collarChart (edgeMark c (Real.Angle.toReal θ),w z)).1 - (collarChart (edgeMark c (Real.Angle.toReal θ),w x)).1 -
      c • ((w z).1-(w x).1)‖ ≤ 1/10/2 * ‖w z-w x‖ at h
    rw [heq,heq,smul_sub,hbase z hz,hbase x hx] at h
    have hm := collarLift_difference θ (q x) (q z)
      ((hq x hx).2.1.trans_lt (by linarith)) ((hq z hz).2.1.trans_lt (by linarith))
    have hheight : |(w z).2-(w x).2| ≤ ‖(w z).1-(w x).1‖ :=
      (hb i _ (hq x hx).1 _ (hq z hz).1).trans (by
        change _ ≤ ‖collarLift θ (q z)-collarLift θ (q x)‖
        linarith)
    have hn : c*‖w z-w x‖ = ‖z-x‖ := by
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_eq_left hheight,
        ← abs_of_pos hc0,← Real.norm_eq_abs,← norm_smul,smul_sub,hbase z hz,hbase x hx]
    linarith only [h,hn,mul_le_mul_of_nonneg_right hc2 (norm_nonneg (w z-w x)),norm_nonneg (w z-w x)]
  have hedge (x) (hx : x ∈ S) (h0 : x.1 = 0) : (P x).1 = 0 := by
    have eq : q x = boundaryCylinderPoint c (q x).2 := by
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      simp [q,collarSource,h0,boundaryCylinderPoint]
    have hh : |f (q x)| < a := (hf i _ (hq x hx).1).trans_lt (by change ρ < a; linarith)
    have hu' : ‖outerSheet c f (q x)‖ = 1 := by
      rw [eq] at hh ⊢
      exact E hc.1 hc.2 _ _ hh
    change (sphereChartInverse (rimFrame c θ (outerSheet c f (q x)))).ofLp 0 = 0
    rw [sphereChartInverse_axis_coord,rimFrame_norm,hu']
    ring
  obtain ⟨x,hx,hpx⟩ := halfBox_preimage P hy.1 (half_pos hρ).le hdisp hlip hedge
  have h₁ := norm_sub_norm_le y x
  rw [norm_sub_rev] at h₁
  have hlo : 3*ρ/2 ≤ ‖x‖ := by change 2*ρ ≤ _ at hl; linarith only [hl,h₁,hx.2]
  have hhi : ‖x‖ ≤ 5*ρ := by
    change _ ≤ 9*ρ/2 at hu
    linarith only [hu,norm_sub_norm_le x y,hx.2,hρ]
  exact ⟨q x,⟨(hq x hx).1,(hq x hx).2.1.trans_lt (by linarith)⟩,
    (hq x hx).2.1,(D hc2 hc.2 hρ hsb θ x hx.1 hlo hhi).2.2.2,hpx⟩

def collarCovers (A : FiniteDoublingData c U V) (τ d r : ℝ) :=
  ∀ (i : Fin 2) (j : V) (y : Plane), y ∈ halfAnnulus (Real.sqrt τ) →
    let θ := A.boundaryAngle j
    ∃ q ∈ collarPatch A τ r θ,
      centreDistance (boundaryCylinderPoint c θ) q ≤ 15*Real.sqrt τ ∧
      collarCoord c θ (outerSheet c (doublingSheets τ d A i) q) = y

theorem collarCovers_of_small {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d ≤ 1/2 → 0 < τ → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, separateShells A τ →
      collarBound A τ d (1/2) →
      (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      collarCovers A τ d r := by
  obtain ⟨δ,hδ,H⟩ := wideCollarCovers_of_small (U := U) (V := V) hr
  refine ⟨δ,hδ,?_⟩
  intro d τ hd hd1 ht hs A hsep hb hf i j y hy
  obtain ⟨q,hq,_,hq',he⟩ := H hd hd1 ht hs A hsep hb hf i j y
    (halfAnnulus_subset_wide (Real.sqrt_nonneg _) hy)
  exact ⟨q,hq,hq',he⟩

def collarAtlas (A : FiniteDoublingData c U V) (τ d r : ℝ) :=
  collarLower A τ d r ∧ collarCovers A τ d r

theorem collarAtlas.unique {A : FiniteDoublingData c U V} {τ d r : ℝ}
    (h : collarAtlas A τ d r) (i : Fin 2) (j : V) {y : Plane} (hy : y ∈ halfAnnulus (Real.sqrt τ)) :
    let θ := A.boundaryAngle j
    ∃! q, q ∈ collarPatch A τ r θ ∧ collarCoord c θ (outerSheet c (doublingSheets τ d A i) q) = y := by
  intro θ
  obtain ⟨q,hq,_,e⟩ := h.2 i j y hy
  exact ⟨q,⟨hq,e⟩,fun p hp => h.1.injOn i θ hp.1 hq (hp.2.trans e.symm)⟩

theorem window_collarAtlas {G : ℝ} (hg : 0 < G) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ → collarAtlas A τ d r := by
  obtain ⟨r,hr,L⟩ := window_collarLower (U := U) (V := V) hg
  obtain ⟨δ,hδ,H⟩ := collarCovers_of_small (U := U) (V := V) hr
  refine ⟨r,hr,?_⟩
  filter_upwards [L,baseAway_separated (U := U) (V := V) hg,waist_eventually_small hg hδ,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d l b hs hd hd1 u hu τ A ha hw hb hsep
  change 0 < d at hd
  refine ⟨l u hu A ha hw hb,H hd hd1.le (finiteDoublingWaistScale_pos u d)
    (hs u hu) A hsep hb ?_⟩
  intro i q hq
  have ht : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    rw [realizationCriticalHeight]
    linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  have h := hw q ht (b u hu A ha q hq.1)
  unfold doublingSheets
  split <;> simpa only [abs_neg,one_mul] using h

theorem matched_collarAtlas (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        collarAtlas A τ d r := by
  obtain ⟨r,hr,H⟩ := window_collarAtlas (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b))
  obtain ⟨_,rfl,_,W⟩ := matched_window_height γ b
  refine ⟨r,hr,?_⟩
  filter_upwards [H,W 1 1 one_pos one_pos,matched_collarBound γ b (half_pos one_pos),matched_rimIncidence γ b]
    with d h w e m F hF
  obtain ⟨z,hz,heq,_,_,hw,hv,ha⟩ := w F hF
  obtain ⟨u,hu,_,hb⟩ := e F hF
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  subst u
  obtain ⟨v,hv',_,hi⟩ := m F hF
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  subst v
  exact ⟨z,hz,heq,h _ hv _ ha hw hb hi.1⟩

theorem genusZero_collarAtlas (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r := by
  obtain ⟨r,hr,H⟩ := window_collarAtlas (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b)
  refine ⟨r,hr,?_⟩
  filter_upwards [H,genusZero_window_height b one_pos one_pos,
    genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b] with d h w e m
  exact h _ le_rfl _ (fun k => Fin.elim0 k) w.2.2 e m.1

end SteklovLean.Realization.Finite.BridgeScale
