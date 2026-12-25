module

public import SteklovLean.Realization.Finite.ArticleMixedExterior
public import SteklovLean.Realization.Finite.CollarSlope
public import SteklovLean.Realization.Finite.SheetSlope
public import SteklovLean.Realization.Finite.UniformAuxiliaryExterior

@[expose] public section

/-!
# The normal part of the position vector on a doubling

`window_slope`: at every point `X` of a doubling the normals satisfy `|⟨X,N⟩| ≤ (C/τ)(|X|-1)`, with a constant chosen before
`d`. Hence the auxiliary normal graphs of height at most `cτ` stay in the closed exterior of the ball and touch the sphere only
over the points of the sphere (`slope_exterior`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder StackHalfBridge FreeBoundary FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- **All points of a half bridge** in its chart. -/
theorem half_bridge_slope : ∃ C : ℝ, 0 < C ∧ ∀ {D : StackHalfBridge} {τ α S ε E : ℝ}, halfRings D τ α S ε E →
    0 < Real.sqrt τ → Real.sqrt τ ≤ 1/100 → 0 ≤ S → 0 < ε → ε ≤ 1/16 → heightsRegular D (Real.sqrt τ) →
    (∀ y, |y| < 4*Real.sqrt τ → DifferentiableAt ℝ (uncurry D.B) (0,y) ∧ fderiv ℝ (uncurry D.B) (0,y) (1,0) = 0) →
    (∀ i y, D.a*(Real.cosh 1+1) < |y| → |y| < 4*Real.sqrt τ → edgeNeumann (D.collar (Real.sqrt τ) (sheetSign i)) y) →
    ∀ {X : ExteriorAmbient}, X ∈ range (D.rectangle (Real.sqrt τ)) → 1 ≤ ‖X‖ →
      slopeAt (range (D.rectangle (Real.sqrt τ))) X (C/D.a) := by
  obtain ⟨C,hC,collar⟩ := collar_slope
  refine ⟨C+1000,by positivity,?_⟩
  intro D τ α S ε E rings hρ hρ1 hS hε hε1 reg nB nC X hX n1
  rcases n1.lt_or_eq with off | rim
  swap
  · intro N hN _
    rw [(half_bridge_position rings.1 rings.2.1 rings.2.2.1 rings.2.2.2.1 rings.2.2.2.2.1 hρ (by linarith) hS hε hε1 reg nB nC hX rim.symm).orthogonal hN,← rim]
    simp
  obtain ⟨hv,small,lo₂,lo₁,err,col⟩ := rings
  have d1 : 0 < D.a := hv.2.1.1
  have lo0 : 0 < D.a/ε := div_pos d1 hε
  have up {K r : ℝ} (hK : 0 ≤ K) (hK' : K ≤ C+1000) (hr : D.a ≤ r) : K/r ≤ (C+1000)/D.a :=
    div_le_div₀ (by positivity) hK' d1 hr
  rcases patch_cases hv hρ hε hε1 hS err hX with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,y₁,y₂,rfl⟩
  · exact (core_slope hv hρ1 small err nB hx hxS off).le n1 (up (by norm_num) (by linarith) le_rfl)
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    have y₃ : D.a*(Real.cosh 1+1) < flatRadius y := by rcases y₁ with h | h <;> linarith
    have low : 2*(D.a/ε) ≤ flatRadius y := y₁.elim id lo₂.trans
    have big : D.a ≤ flatRadius y := by nlinarith [Real.one_le_cosh 1]
    exact (collar (col i) hv (sheetSign_abs i) lo0 hρ1 reg (nC i) hy y₃ low y₂).le n1 (up hC.le (by linarith) big)

/-- **The normal part of the position vector on a doubling**, in the window of the doubling parameters. -/
theorem window_slope {G K L S ε δ : ℝ} (hg : 0 < G) (hK : 0 < K) (hL : 0 < L) (hS : 0 ≤ S) (hε : 0 < ε)
    (hε1 : ε ≤ 1/16) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, mass A ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∀ k, |((A.fullPole k).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ → sheetExterior A τ d →
      (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      ∀ {P : U ⊕ V → Set ExteriorAmbient}, doublingSetting A τ d P → nearCentres A τ d →
      (∀ e, seamCharted A τ d P e) → (∀ k, ∀ X ∈ P (.inl k), 2 ≤ ‖X‖) →
      ∀ {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}, doublingScale A τ d δ P s R →
      ∀ {r α E : ℝ} (a : collarAtlas A τ d r) (_ : exactHalfFrontier A τ d r) (D : HalfInputs V), D.valid a K →
      (∀ j, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j)) →
      (∀ j, markedGraph (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle j)) (Real.sqrt τ)
        (Function.uncurry (D.B j))) →
      (∀ i j, ContinuousOn (a.height i j) (halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      (∀ j, P (.inr j) = range (D.patch a j) ∧ halfRings (D.chartBridge a j) τ α S ε E) → (∀ j, τ/4 ≤ D.a j) →
      (∀ X ∈ doublingSurface A τ d P, 1 ≤ ‖X‖) ∧
        ∀ X ∈ doublingSurface A τ d P, slopeAt (doublingSurface A τ d P) X (C/τ) := by
  obtain ⟨_,_,local_⟩ := window_half_local (U := U) (V := V) hg
  obtain ⟨ε₂,hε₂,middle⟩ := markedGraph_neumann
  obtain ⟨C₁,hC₁,half⟩ := half_bridge_slope
  obtain ⟨C₂,ε₃,hC₂,hε₃,sheet⟩ := doubling_sheet_slope (U := U) (V := V) hδ hδ1 hL.le
  refine ⟨4*C₁+17*C₂+2,by positivity,?_⟩
  filter_upwards [local_,window_half_heights (U := U) (V := V) hg hK,window_half_neumann (U := U) (V := V) hg hK,
    doubling_sheets_immersed (U := U) (V := V) hg hL,baseAway_separated (U := U) (V := V) hg,
    waist_eventually_small hg (show 0 < min (min ε₃ ε₂) (min (1/10000000) δ) by positivity),
    waist_eventually hg (HalfInputs.exterior (U := U) (V := V) hK),
    window_free_boundary (U := U) (V := V) (S := S) hg hK hL hS hε hε1,sheet,
    waist_power hg (show 0 < ε₃/(C₂+1) by positivity) 1 0,doubling_large_slope (U := U) (V := V) hg hL,
    criticalHeight_atTop.eventually (eventually_ge_atTop 24),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d lo heights neu imm away hs hex freeb sheet pw large hhi hd hd1 u hu τ A hm hp hpT hw hb hsep ext size P set N seam
      full s R hR r α E a fro D hD hgap mk hhe hV wa
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨⟨s₁,s₂⟩,s₃,s₄⟩ : (Real.sqrt τ ≤ ε₃ ∧ Real.sqrt τ ≤ ε₂) ∧ Real.sqrt τ ≤ 1/10000000 ∧ Real.sqrt τ ≤ δ := by
    have h := hs u hu
    simpa only [le_min_iff] using h
  have hh (k : U) : ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    linarith [(abs_le.mp (hpT k)).2]
  obtain ⟨hbg,hbw,hfw⟩ : |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L := by
    have m₁ := abs_nonneg A.background
    have m₂ : 0 ≤ ∑ j, |A.boundaryWeight j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have m₃ : 0 ≤ ∑ i, |A.fullWeight i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold mass at hm
    exact ⟨by linarith,by linarith,by linarith⟩
  have im := imm u hu A hbg hbw hfw hp
  obtain ⟨w,_⟩ := lo u hu A hh hw hb hsep
  have free : freeBoundary (doublingSurface A τ d P) := freeb u hu A hbg hbw hfw hp hh hw hb hsep ext size set N seam
    (fun k X hX => by linarith [full k X hX]) a fro D hD hgap mk hhe hV
  have ext' : ∀ X ∈ doublingSurface A τ d P, 1 ≤ ‖X‖ := by
    rintro X (h | h)
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp h
      exact (ext i q hq).1
    · obtain ⟨k | j,h⟩ := mem_iUnion.mp h
      · linarith [full k X h]
      · rw [(hV j).1] at h
        obtain ⟨p,rfl⟩ := h
        exact (hex u hu a D hD j p).1
  have t1 : τ ≤ 1 := by
    have := Real.mul_self_sqrt ht.le
    nlinarith
  have const {k : ℝ} (hk : k ≤ 4*C₁+17*C₂+2) (hk0 : 0 ≤ k) : k ≤ (4*C₁+17*C₂+2)/τ := by
    rw [le_div_iff₀ ht]
    exact (mul_le_of_le_one_right hk0 t1).trans hk
  have onSheet (i) (q) (hq : q ∈ verticalSheets A τ d i) : outerSheet c (doublingSheets τ d A i) q ∈ doublingSurface A τ d P :=
    .inl (mem_iUnion.mpr ⟨i,q,hq,rfl⟩)
  refine ⟨ext',doubling_cases set hc.1 hc.2 hn hρ s₃ seam (fun i q hq top => ?_) (fun i q hq top far => ?_) ?_⟩
  · refine (large u hu A hm _ i q (away u hu A hh q hq.1) ?_).le (ext' _ (onSheet i q hq))
      (const (by linarith) (by norm_num))
    have h₁ := cosh_square_lower (show (0:ℝ) ≤ q.1 by linarith)
    have h₂ : (32:ℝ) ≤ Real.cosh q.1 := by nlinarith
    unfold annulusRadius
    nlinarith
  · rcases le_total 8 (annulusRadius c q.1) with big | l8
    · exact (large u hu A hm _ i q (away u hu A hh q hq.1) big).le (ext' _ (onSheet i q hq))
        (const (by linarith) (by norm_num))
    have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
    have l0 : 0 ≤ |Real.log τ| := abs_nonneg _
    have W : 0 ≤ C₂*(d⁻¹+|Real.log τ|) := by positivity
    refine (sheet A hpT hm (M := C₂*(d⁻¹+|Real.log τ|)+1) ht s₁ (by linarith) (by linarith) ?_ set N hR free i q hq top far
      l8).le (ext' _ (onSheet i q hq)) ?_
    · have h₁ : Real.sqrt τ*(d⁻¹+|Real.log τ|) ≤ ε₃/(C₂+1) := by simpa using pw u hu
      rw [le_div_iff₀ (by positivity)] at h₁
      calc Real.sqrt τ*(C₂*(d⁻¹+|Real.log τ|)+1) ≤ Real.sqrt τ*((C₂+1)*(d⁻¹+|Real.log τ|)) :=
            mul_le_mul_of_nonneg_left (by linarith) hρ.le
        _ = Real.sqrt τ*(d⁻¹+|Real.log τ|)*(C₂+1) := by ring
        _ ≤ ε₃ := h₁
    · have h₁ := (doublingScale_bounds hc.1 hc.2 hc2 hn hδ hδ1 ht s₄ N set.top hR i hq).1
      have h₂ : τ/16 ≤ R (outerSheet c (doublingSheets τ d A i) q) := by
        refine le_trans ?_ h₁
        have := Real.mul_self_sqrt ht.le
        nlinarith
      have h₃ : 1/R (outerSheet c (doublingSheets τ d A i) q) ≤ 16/τ := by
        rw [div_le_div_iff₀ (by linarith) ht]
        linarith
      have h₄ : 1 ≤ 1/τ := (one_le_div₀ ht).mpr t1
      calc C₂*(1+1/R (outerSheet c (doublingSheets τ d A i) q)) ≤ C₂*(1/τ+16/τ) :=
            mul_le_mul_of_nonneg_left (add_le_add h₄ h₃) hC₂.le
        _ = 17*C₂/τ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) ht.le
  · rintro (k | j) X hX
    · exact (slopeAt_two (full k X hX)).le (by linarith [full k X hX]) (const (by linarith) (by norm_num))
    · obtain ⟨eP,rings⟩ := hV j
      have eP' := eP.trans (D.patch_range a j)
      have hXM : X ∈ doublingSurface A τ d P := .inr (mem_iUnion.mpr ⟨_,hX⟩)
      have hX' := hX
      rw [eP'] at hX'
      obtain ⟨Y,hY,rfl⟩ := hX'
      have reg := heights u hu A hh hp hw hb hsep im w a D hD j (hgap j) (fun i => hhe i j)
      have sl := half rings hρ (by linarith) hS hε hε1 reg (fun y hy => by
          obtain ⟨_,_,_,_,h⟩ := mk j (0,y) (by simpa [Prod.norm_def] using hy.le)
          exact ⟨h.differentiableAt (by simp),middle d hd hd1.le (A.boundaryAngle j) hρ s₂ (mk j) y hy⟩)
        (fun i y y₁ y₂ => neu u hu A hh hp hw hb hsep im size w a fro D hD j (hgap j) (mk j) (fun i => hhe i j) rings.1 i y y₁ y₂)
        hY (by
          have := ext' _ hXM
          rwa [(halfFrame c (A.boundaryAngle j)).norm_map Y] at this)
      refine ((sl.image (halfFrame c (A.boundaryAngle j))).enlarge ?_).le (ext' _ hXM) ?_
      · rw [← eP']
        exact fun Z hZ => .inr (mem_iUnion.mpr ⟨.inr j,hZ⟩)
      · change C₁/D.a j ≤ _
        refine (div_le_div_of_nonneg_left hC₁.le (by positivity : 0 < τ/4) (wa j)).trans ?_
        rw [show C₁/(τ/4) = 4*C₁/τ by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) ht.le

/-- **Auxiliary normal graphs of height `cτ` stay outside the ball**: the geodesic from `X` in the direction of a unit normal
stays on the sphere if `X` is on the sphere, and strictly outside if `X` is outside. -/
theorem slope_exterior {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η W β →
    ∀ {M : Set ExteriorAmbient} {τ : ℝ}, 0 < τ → τ ≤ 1 → ∀ {X N : ExteriorAmbient} {t : ℝ}, 1 ≤ ‖X‖ → slopeAt M X (C/τ) →
      normalAt M X N → ‖N‖ = 1 → (X,(Ω X)⁻¹ • N) ∈ W → |t| < η → |t| ≤ c*τ →
      (‖X‖ = 1 → ‖(β ((X,(Ω X)⁻¹ • N),t)).1‖ = 1) ∧ (1 < ‖X‖ → 1 < ‖(β ((X,(Ω X)⁻¹ • N),t)).1‖) := by
  obtain ⟨c,hc,main⟩ := uniform_point_exterior
  refine ⟨min c (1/(2*C)),by positivity,?_⟩
  intro η W β fl M τ ht ht1 X N t hX sl hN n hp hη hle
  have t₁ : |t| ≤ c := hle.trans ((mul_le_of_le_one_right (by positivity) ht1).trans (min_le_left _ _))
  have t₂ : |t| ≤ 1/(2*C)*τ := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
  obtain ⟨h₁,h₂⟩ := main fl X N t hX n hp hη t₁
  have s := sl N hN n.le
  refine ⟨fun e => h₁ e ?_,fun e => h₂ ?_⟩
  · rw [e,sub_self,mul_zero] at s
    exact abs_nonpos_iff.mp s
  · have h₃ := mul_le_mul t₂ s (abs_nonneg _) (by positivity)
    have h₄ : 1/(2*C)*τ*(C/τ*(‖X‖-1)) = (‖X‖-1)/2 := by field_simp
    rw [h₄] at h₃
    linarith

end SteklovLean.Realization.Finite.StackOuter
