module

public import SteklovLean.Realization.Finite.ArticleDoublingOriented
public import SteklovLean.Realization.Finite.ArticleHalfPlacedScale
public import SteklovLean.Realization.Finite.ArticleScaleGlue
public import SteklovLean.Realization.Finite.ArticleSheetNearCentre

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The scale function on the whole pregluing of a doubling. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- A scale function on the bridge `P` at the centre `e`, with its collars: regular,
comparable to the horizontal radius, and equal to it from `2ρ` on. -/
def centreScale {c : ℝ} (A : FiniteDoublingData c U V) (ρ : ℝ) (e : U ⊕ V)
    (P : Set ExteriorAmbient) (s : ExteriorAmbient → ℝ) : Prop :=
  (∀ X ∈ P, surfaceRegularAt ∞ P s X ∧ 0 < centreRadius A e X ∧
    centreRadius A e X/2 ≤ s X ∧ s X ≤ 2*centreRadius A e X) ∧
  ∀ X ∈ P, 2*ρ ≤ centreRadius A e X → s X = centreRadius A e X

/-- The scale of a half bridge of the doubling, exactly `a cosh σ` on the bridge. In the coordinates of the chart
it is the scale of the bridge model, also on the collars. -/
def halfBridgeScale {c τ d r : ℝ} {A : FiniteDoublingData c U V} (D : HalfInputs V)
    (a : collarAtlas A τ d r) (j : V) (s : ExteriorAmbient → ℝ) : Prop :=
  let E := D.chartBridge a j
  centreScale A (Real.sqrt τ) (.inr j) (range (D.patch a j)) s ∧
  (∀ p ∈ coreDomain E.χ E.a E.k E.c (Real.sqrt τ),
    let X := halfFrame c (A.boundaryAngle j) (sphereChart (forcedHalf E.χ E.a E.k E.c E.B p.1 p.2))
    X ∈ range (D.patch a j) ∧ s X = E.a*Real.cosh p.1) ∧
  E.hasScale (Real.sqrt τ) (s ∘ halfFrame c (A.boundaryAngle j))

theorem doubling_half_scale {G K : ℝ} (hg : 0 < G) (hK : 0 < K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ →
      (∀ q, poleSeparated A τ q → ∀ i : Fin 2,
        ∃ Φ, sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ ∧
          Function.Injective (fderiv ℝ Φ (cylinderLift q q))) →
      ∀ {r s : ℝ} (_ : wideAtlas A τ d s) (a : collarAtlas A τ d r) (D : HalfInputs V),
      D.valid a K → ∀ j : V, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j) →
      smoothMiddle τ (D.B j) →
      (∀ i, ContinuousOn (a.height i j) (halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      ∃ s, halfBridgeScale D a j s := by
  obtain ⟨ε,hε,gap⟩ := doubling_gap_regular (U := U) (V := V)
  filter_upwards [window_framed (U := U) (V := V) hg,baseAway_separated (U := U) (V := V) hg,
    waist_eventually hg (eventually_halfBridge_scale hK),
    waist_eventually_small hg (show 0 < min ε (1/8) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d fr away nor hs hd hd1 u hu τ A ha hp hw hb hsep im r s w a D hD j hgap hS hh
  change 0 < d at hd
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  let L := halfFrame c (A.boundaryAngle j)
  let E := D.chartBridge a j
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨s1,s2⟩ := le_min_iff.mp (hs u hu)
  change ρ ≤ _ at s1 s2
  have hsmall : 4*ρ < 1 := by linarith
  have G (i : Fin 2) := fr u hu A ha hw hb w a i j
  have sep (i : Fin 2) {y : Plane} (hy : y ∈ halfAnnulus ρ) : poleSeparated A τ (a.source i j y) :=
    away u hu A ha _ (a.source_spec i j hy).1.1.1
  have reg (i : Fin 2) : edgeRegular ρ (a.height i j) := by
    intro y hy
    obtain ⟨Φ,hΦ,_⟩ := im _ (sep i hy) i
    obtain ⟨H,_,hH,_,e,_⟩ := (G i).regular hρ hsmall hy hΦ.smooth hΦ.extends_
    exact ⟨H,hH,e⟩
  obtain ⟨hχ,he,hsχ,hn,hm,V⟩ := hD
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11⟩ := V j
  have N : ∃ s, E.hasScale ρ s := by
    refine nor u hu D.χ hχ he hsχ hn hm _ _ D.α (D.B j) (D.v j) (a.outerData j) p1 p2 p3 p4 p5 p6
      p7 p11 p9 p8 (fun e => hh _) ?_ (fun x hx => (hgap x hx).1.of_le (by norm_num)) hS
      (gap d hd hd1 τ ht s1 A hp hsep j _ _ hgap) (fun e _ => reg _)
    intro y hy
    have h1 := p10 y hy
    simpa only [collarAtlas.outerData,show (-1:ℝ) < 0 by norm_num,if_true,
      show ¬ (1:ℝ) < 0 by norm_num,if_false] using h1
  obtain ⟨s₀,h1,h2,h3,h4⟩ := N
  have back (X : ExteriorAmbient) : L.symm (L X) = X := L.symm_apply_apply X
  have rad (X : ExteriorAmbient) : centreRadius A (.inr j) (L X) = flatRadius (chartPlane X) :=
    congrArg (fun Y => flatRadius (chartPlane Y)) (back X)
  refine ⟨s₀ ∘ L.symm,⟨?_,?_⟩,?_,?_⟩
  · rw [D.patch_range]
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨k1,k2⟩ := h1 X hX
    refine ⟨k1.isometry L,?_⟩
    change 0 < centreRadius A (.inr j) (L X) ∧ centreRadius A (.inr j) (L X)/2 ≤ s₀ (L.symm (L X)) ∧
      s₀ (L.symm (L X)) ≤ 2*centreRadius A (.inr j) (L X)
    rw [rad,back]
    exact k2
  · rw [D.patch_range]
    rintro _ ⟨X,hX,rfl⟩ h4
    change 2*ρ ≤ centreRadius A (.inr j) (L X) at h4
    change s₀ (L.symm (L X)) = centreRadius A (.inr j) (L X)
    rw [rad] at h4 ⊢
    rw [back]
    exact h2 X hX h4
  · intro p hp'
    obtain ⟨k1,k2⟩ := h3 p hp'
    refine ⟨?_,(congrArg s₀ (back _)).trans k2⟩
    rw [D.patch_range]
    exact mem_image_of_mem _ k1
  · have e : (s₀ ∘ L.symm) ∘ L = s₀ := funext fun X => congrArg s₀ (back X)
    change E.hasScale ρ ((s₀ ∘ L.symm) ∘ L)
    rw [e]
    exact ⟨h1,h2,h3,h4⟩

/-- The scale of the sheets away from the centres: the constant `δ` up to the height `T+5/4`, and `λ(t)` from
`T+2` on. In contrast to `λ(t)` itself it varies slowly near the full centres. -/
def baseScale (c T δ t : ℝ) : ℝ := δ+Real.smoothTransition (4/3*(t-(T+5/4)))*(annulusRadius c t-δ)

/-- The cutoff which is one on the ball of radius `δ` around `p` and zero outside the ball of radius `2δ`. -/
def centreCut (δ : ℝ) (p X : ExteriorAmbient) : ℝ := Real.smoothTransition ((4*δ^2-‖X-p‖^2)/(3*δ^2))

theorem baseScale_smooth (c T δ : ℝ) : ContDiff ℝ ∞ (baseScale c T δ) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ((contDiff_const.mul Real.contDiff_cosh).sub contDiff_const))

theorem baseScale_mem {c T δ t : ℝ} (h : δ ≤ annulusRadius c t) :
    baseScale c T δ t ∈ Icc δ (annulusRadius c t) := by
  have h₁ := Real.smoothTransition.nonneg (4/3*(t-(T+5/4)))
  have h₂ := Real.smoothTransition.le_one (4/3*(t-(T+5/4)))
  have h₃ : 0 ≤ annulusRadius c t-δ := sub_nonneg.mpr h
  have h₄ := mul_nonneg h₁ h₃
  have h₅ := mul_le_mul_of_nonneg_right h₂ h₃
  unfold baseScale
  constructor <;> linarith

theorem baseScale_low {c T δ t : ℝ} (h : t ≤ T+5/4) : baseScale c T δ t = δ := by
  unfold baseScale
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem baseScale_high {c T δ t : ℝ} (h : T+2 ≤ t) : baseScale c T δ t = annulusRadius c t := by
  unfold baseScale
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem centreCut_smooth (δ : ℝ) (p : ExteriorAmbient) : ContDiff ℝ ∞ (centreCut δ p) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

theorem centreCut_mem (δ : ℝ) (p X : ExteriorAmbient) : centreCut δ p X ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem centreCut_one {δ : ℝ} (hδ : 0 < δ) {p X : ExteriorAmbient} (h : ‖X-p‖ ≤ δ) : centreCut δ p X = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

theorem centreCut_zero {δ : ℝ} (hδ : 0 < δ) {p X : ExteriorAmbient} (h : 2*δ ≤ ‖X-p‖) : centreCut δ p X = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  have := pow_le_pow_left₀ (by positivity) h 2
  linarith

theorem centreCut_tsupport {δ : ℝ} (hδ : 0 < δ) (p : ExteriorAmbient) :
    tsupport (centreCut δ p) ⊆ closedBall p (2*δ) := by
  refine closure_minimal (fun X hX => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall,dist_eq_norm,not_le] at h
  exact hX (centreCut_zero hδ h.le)

/-- The scale function of a doubling: regular and positive on the surface, equal to the
given functions on the bridges, to the horizontal radius on the sheets near the centres,
and to `baseScale` on the sheets outside the balls of radius `2δ`. In between it is the interpolation
with the cutoff `centreCut`. -/
def doublingScale {c : ℝ} (A : FiniteDoublingData c U V) (τ d δ : ℝ) (P : U ⊕ V → Set ExteriorAmbient)
    (s : U ⊕ V → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ) : Prop :=
  let M := retainedSheets A τ d ∪ ⋃ e, P e
  (∀ X ∈ M, surfaceRegularAt ∞ M R X ∧ 0 < R X) ∧ (∀ e, ∀ X ∈ P e, R X = s e X) ∧
  ∀ i, ∀ q ∈ verticalSheets A τ d i,
    let X := outerSheet c (doublingSheets τ d A i) q
    (∀ e, ‖X-centrePoint A e‖ ≤ δ → R X = centreRadius A e X ∧
      ‖X-centrePoint A e‖/8 ≤ R X ∧ R X ≤ 2*‖X-centrePoint A e‖) ∧
    ((∀ e, 2*δ ≤ ‖X-centrePoint A e‖) → R X = baseScale c (realizationCriticalHeight d) δ q.1) ∧
    ((∀ e, δ ≤ ‖X-centrePoint A e‖) → δ/8 ≤ R X ∧ R X ≤ annulusRadius c q.1+4*δ) ∧
    ∀ e, ‖X-centrePoint A e‖ ≤ 2*δ →
      R X = baseScale c (realizationCriticalHeight d) δ q.1*(1-centreCut δ (centrePoint A e) X)+
        centreCut δ (centrePoint A e) X*centreRadius A e X

theorem doubling_scale {c τ d δ : ℝ} {A : FiniteDoublingData c U V} (hc : 0 < c) (hc1 : c < 1)
    (hn : 1/4 ≤ neckScale c) (ht : 0 < τ) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (emb : IsClosedEmbedding (verticalFamily A τ d)) (reg : sheetsRegular A τ d)
    (near : nearCentres A τ d)
    (sep : ∀ e f, e ≠ f → 4*δ < ‖centrePoint A e-centrePoint A f‖)
    {P : U ⊕ V → Set ExteriorAmbient} (pc : ∀ e, IsClosed (P e))
    (pd : Pairwise fun e f => Disjoint (P e) (P f)) {s : U ⊕ V → ExteriorAmbient → ℝ}
    (hs : ∀ e, centreScale A (Real.sqrt τ) e (P e) (s e))
    (con : ∀ e, ∀ X ∈ retainedSheets A τ d, X ∈ P e →
      centreRadius A e X = 4*Real.sqrt τ ∧ ‖X-centrePoint A e‖ < δ) :
    ∃ R, doublingScale A τ d δ P s R := by
  let S := fun i => outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i
  have ei := sheet_closedEmbedding emb
  let T := realizationCriticalHeight d
  have low (t : ℝ) : δ ≤ annulusRadius c t :=
    (by linarith : δ ≤ 1/4).trans (hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _)))
  choose l lval lreg using fun i => sheet_function_scale (baseScale_smooth c T δ)
    (fun t _ => hδ.trans_le (baseScale_mem (low t)).1) (ei i).isEmbedding (reg i)
  let b : U ⊕ V → (e : ExteriorAmbient) → ℝ := fun e => centreCut δ (centrePoint A e)
  have b0 (e) (X) (h : 2*δ ≤ ‖X-centrePoint A e‖) : b e X = 0 :=
    centreCut_zero hδ h
  have b1 (e) (X) (h : ‖X-centrePoint A e‖ ≤ δ) : b e X = 1 :=
    centreCut_one hδ h
  have bs (e) (X) (h : X ∈ tsupport (b e)) : ‖X-centrePoint A e‖ ≤ 2*δ := by
    have h1 := centreCut_tsupport hδ (centrePoint A e) h
    rwa [mem_closedBall,dist_eq_norm] at h1
  have bn (e) (X) (h : b e X ≠ 0) : ‖X-centrePoint A e‖ < 2*δ := by
    by_contra! h1
    exact h (b0 e X h1)
  have H : scalePieces S P l s (centreRadius A) (fun _ => b) := by
    refine ⟨?_,pc,?_,pd,lreg,?_,?_,?_,?_,?_,?_⟩
    · intro i
      have h := (ei i).isClosed_range
      rwa [range_domRestrict] at h
    · intro i k hik
      refine disjoint_left.mpr ?_
      rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
      have h := emb.injective (show verticalFamily A τ d ⟨k,⟨q,hq⟩⟩ =
        verticalFamily A τ d ⟨i,⟨p,hp⟩⟩ from e)
      exact hik (congrArg Sigma.fst h).symm
    · intro e X hX
      obtain ⟨h1,h2,h3,_⟩ := (hs e).1 X hX
      exact ⟨h1,lt_of_lt_of_le (half_pos h2) h3⟩
    · intro _ e
      exact centreCut_smooth δ _
    · intro _ e X
      exact centreCut_mem δ _ X
    · intro _ X _ e f he hf
      by_contra hne
      have h1 := sep e f hne
      have h2 := norm_sub_le_norm_sub_add_norm_sub (centrePoint A e) X (centrePoint A f)
      rw [norm_sub_rev _ X] at h2
      linarith [bn e X he,bn f X hf]
    · rintro i e _ ⟨q,hq,rfl⟩ h
      obtain ⟨h1,h2,_,h3⟩ := near.radius hc hc1 hn ht hq e ((bs e _ h).trans hδ1)
      exact ⟨h3,lt_of_lt_of_le (div_pos h1 (by norm_num)) h2⟩
    · rintro i e _ ⟨q,hq,rfl⟩ hP
      obtain ⟨h1,h2⟩ := con e _ (mem_iUnion.mpr ⟨i,q,hq,rfl⟩) hP
      constructor
      · have h3 : ∀ᶠ Y in 𝓝 (outerSheet c (doublingSheets τ d A i) q),
            ‖Y-centrePoint A e‖ < δ :=
          (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const h2
        filter_upwards [h3] with Y hY using b1 e Y hY.le
      · obtain ⟨_,_,_,h3⟩ := near.radius hc hc1 hn ht hq e (by linarith)
        have h4 := h3.continuousAt.eventually_const_lt (show 2*Real.sqrt τ < centreRadius A e _ by
          rw [h1]
          linarith [Real.sqrt_pos.mpr ht])
        filter_upwards [h4.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Y a1 a2
        exact (hs e).2 Y a2 a1.le
  obtain ⟨R,h1,h2,h3⟩ := H.glue
  refine ⟨R,h1,h2,?_⟩
  intro i q hq X
  have hX : X ∈ S i := ⟨q,hq,rfl⟩
  have hR := h3 i X hX
  have hl : l i X = baseScale c T δ q.1 := lval i q hq
  obtain ⟨hl2,hl3⟩ := baseScale_mem (T := T) (low q.1)
  have hl1 : 1/4 ≤ annulusRadius c q.1 :=
    hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _))
  refine ⟨fun e he => ?_,fun he => ?_,fun he => ?_,fun e he => ?_⟩
  · have h4 : R X = centreRadius A e X := by
      rw [hR,H.sheet_eq hX (e := e) (by rw [b1 e X he]; exact one_ne_zero),b1 e X he]
      ring
    obtain ⟨_,a1,a2,_⟩ := near.radius hc hc1 hn ht hq e (by change ‖X-_‖ ≤ _; linarith)
    exact ⟨h4,by rw [h4]; exact a1,by rw [h4]; exact a2⟩
  · rw [hR,scalePieces.sheet_away fun e => b0 e X (he e),hl]
  · rw [hR]
    refine H.sheet_between hX (m := δ/8) ?_ ?_
    · rw [hl]
      constructor <;> linarith
    · intro e hne
      have h4 := bn e X hne
      obtain ⟨_,a1,a2,_⟩ := near.radius hc hc1 hn ht hq e (by change ‖X-_‖ ≤ _; linarith)
      constructor
      · exact le_trans (by linarith [he e]) a1
      · exact a2.trans (by linarith)
  · change R X = baseScale c T δ q.1*(1-b e X)+b e X*centreRadius A e X
    rw [hR,← hl]
    by_cases hz : b e X = 0
    · rw [scalePieces.sheet_away fun f => ?_,hz]
      · ring
      · by_cases hf : f = e
        · rw [hf,hz]
        · refine b0 f X ?_
          have h1 := sep f e hf
          have h2 := norm_sub_le_norm_sub_add_norm_sub (centrePoint A f) X (centrePoint A e)
          rw [norm_sub_rev _ X] at h2
          linarith
    · exact H.sheet_eq hX hz

end SteklovLean.Realization.Finite.BridgeScale
