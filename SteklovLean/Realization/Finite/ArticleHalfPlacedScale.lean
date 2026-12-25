module

public import SteklovLean.Realization.Finite.ArticleHalfBridgeScale
public import SteklovLean.Realization.Finite.ArticleMiddlePhysicalHolder
public import SteklovLean.Realization.Finite.ArticleStackingBridgeNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The scale function on every matched half bridge of the pregluing. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
private abbrev Plane := ℝ × ℝ

/-- Transport of a regular function by a linear isometry. -/
theorem surfaceRegularAt.isometry {n : WithTop ℕ∞} (T : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient)
    {M : Set ExteriorAmbient} {f : ExteriorAmbient → ℝ} {x : ExteriorAmbient}
    (h : surfaceRegularAt n M f x) : surfaceRegularAt n (T '' M) (f ∘ T.symm) (T x) := by
  obtain ⟨G,hG,e⟩ := h
  have hs : ContDiff ℝ n T.symm := T.symm.toContinuousLinearEquiv.contDiff
  have e0 : T.symm (T x) = x := T.symm_apply_apply x
  refine ⟨G ∘ T.symm,ContDiffAt.comp _ (g := G) (by rw [e0]; exact hG) hs.contDiffAt,?_⟩
  have t : Tendsto T.symm (𝓝[T '' M] (T x)) (𝓝[M] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h1 := T.symm.continuous.continuousAt (x := T x)
      rw [ContinuousAt,e0] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Y hY
      obtain ⟨y,hy,rfl⟩ := hY
      rwa [T.symm_apply_apply]
  exact t.eventually e

/-- A scale function on a half bridge with its collars in the sphere chart: regular up to
the edges, exactly `a cosh σ` on the bridge, equal to the horizontal chart radius from `2ρ`
on, comparable to it everywhere, and given by `halfTailScale` on the two collars. -/
def StackHalfBridge.hasScale (D : StackHalfBridge) (ρ : ℝ) (s : ExteriorAmbient → ℝ) : Prop :=
  (∀ X ∈ range (D.rectangle ρ), surfaceRegularAt ∞ (range (D.rectangle ρ)) s X ∧
    0 < flatRadius (chartPlane X) ∧ flatRadius (chartPlane X)/2 ≤ s X ∧
      s X ≤ 2*flatRadius (chartPlane X)) ∧
  (∀ X ∈ range (D.rectangle ρ), 2*ρ ≤ flatRadius (chartPlane X) →
    s X = flatRadius (chartPlane X)) ∧
  (∀ p ∈ coreDomain D.χ D.a D.k D.c ρ,
    sphereChart (forcedHalf D.χ D.a D.k D.c D.B p.1 p.2) ∈ range (D.rectangle ρ) ∧
      s (sphereChart (forcedHalf D.χ D.a D.k D.c D.B p.1 p.2)) = D.a*Real.cosh p.1) ∧
  ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ x ∈ halfCollar ρ,
    s (chartGraph (D.collar ρ e) x) = halfTailScale D.χ D.a D.k D.c ρ e x

theorem eventually_halfBridge_scale {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := Real.sqrt t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a c α : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → Plane → ℝ),
    0 < a → t ≤ K*a → a ≤ K*t → |c| ≤ K*a →
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) →
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 → Continuous (Function.uncurry B) →
    (∀ x ∈ halfCollar ρ, articleInitialErrorMatchingRadius t ≤ physicalRadiusFlatDisplacement x →
      physicalRadiusFlatDisplacement x ≤ 4*ρ → |Function.uncurry B x| ≤ ρ) →
    halfGapEstimate K t a c α v →
    (∀ sign, ContinuousOn (outer sign) (halfAnnulus ρ) ∧ ∀ y ∈ halfAnnulus ρ, |outer sign y| ≤ ρ) →
    (∀ y ∈ halfAnnulus ρ, outer (-1) y < outer 1 y) →
    (∀ x ∈ halfCollar ρ, ContDiffAt ℝ 6 (Function.uncurry B) x) →
    smoothMiddle t B →
    collarRegular ρ (gapPlane v) →
    (∀ d : ℝ, |d| = 1 → edgeRegular ρ (outer d)) →
      ∃ s, (halfBridgeOf χ a c B v outer).hasScale ρ s := by
  have hlim : Tendsto articleInitialErrorMatchingRadius (𝓝[>] 0) (𝓝 0) := by
    unfold articleInitialErrorMatchingRadius articleInitialErrorRho
    simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt
      (s := Ioi 0) |>.tendsto).const_mul (5/2 : ℝ)
  filter_upwards [eventually_halfBridge_valid hK,eventually_core_data K hK,
    eventually_ordered_disjoint K hK,eventually_gap_lower hK,self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (show 0 < 1/64/K by positivity))] with t V H D L ht hsmallR
  change 0 < t at ht
  intro R ρ χ hc he hs hn hm a c α B v outer ha hw haw hca hB hM hz hC hBρ hv ho hlt sB hS sv so
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := mul_pos (by norm_num : (0:ℝ) < 5/2) pos
  obtain ⟨hcore,hk,hb,hr,hsmall⟩ := H χ hc he hs hn hm a c α B ha haw hca hB hM hz
  have hd := D χ hc he hs hn hm a c α B (gapPlane v) outer ha hw haw hca hB hM hz
    (fun x hx => L a c α v ha haw hca hv ⟨x.1,x.2⟩ (halfCollar_complex ht hx))
    (fun x hx hu => hlt x (halfCollar_outer pos hx hu))
  have rng := (V χ hc he hs hn hm a c α B v outer ha hw haw hca hB hM hz hC hBρ hv ho hlt).2
  have hKR : R*K < 1/64 := (lt_div_iff₀ hK).mp hsmallR
  have hM' : scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ R/64 := by
    linarith [mul_lt_mul_of_pos_left hKR hR]
  have pl (d : ℝ) (_ : |d| = 1) :
      collarRegular ρ (articlePregluingPlateauGraph d (Function.uncurry B) (gapPlane v)) := by
    intro x hx
    obtain ⟨G,hG,eG⟩ := sv x hx
    refine ⟨fun y => Function.uncurry B y + d * G y,
      (sB x hx).add (contDiffAt_const.mul hG),?_⟩
    filter_upwards [eG] with y e
    unfold articlePregluingPlateauGraph
    rw [e]
  let k := articleBridgeMiddleGraphTraceFreeCoefficient B
  let f := interpolant χ a k c ρ B (gapPlane v) outer
  have seam (d : ℝ) (hd' : |d| = 1) (φ : coreAngles) : chartGraph (f d) (ray φ ρ) =
      sphereChart (forcedHalf χ a k c B (tailParam χ a k c d ρ φ) φ) := by
    rcases eq_or_eq_neg_of_abs_eq hd' with rfl | rfl
    · refine (rectangle_seam hc he hs hn hm ha hk hb hr B φ ⟨1,by simp⟩ 1 (.inr ⟨rfl,rfl⟩)
        (gapPlane v) outer).2.symm.trans ?_
      simp [rectangleMap,longitudinal,cut]
      rfl
    · refine (rectangle_seam hc he hs hn hm ha hk hb hr B φ ⟨0,by simp⟩ (-1) (.inl ⟨rfl,rfl⟩)
        (gapPlane v) outer).2.symm.trans ?_
      simp [rectangleMap,longitudinal,cut]
      rfl
  have closed (d : ℝ) (hd' : |d| = 1) : IsClosed (chartGraph (f d) '' halfCollar ρ) := by
    have emb : IsClosedEmbedding (collarMap ρ (f d)) := by
      refine collarMap_embedding pos hsmall fun x hx => ?_
      obtain ⟨Pl,hPl,ePl⟩ := pl d hd' x hx
      obtain ⟨O,hO,eO⟩ := (so d hd').interpolation pos (tailHeight χ a k c d B) Pl hx
      obtain ⟨G,hG,eq,_⟩ := collar_chart_extension hc he hs hn hm ha hk hb hr hd' B hB rfl hx
        hPl (fun h => (hO h).1)
      have eq' := ((interpolation_plateau_congr (tailHeight χ a k c d B) (outer d) ePl).trans
        eO).trans eq
      exact hG.continuousAt.continuousWithinAt.congr_of_eventuallyEq eq' (eq'.self_of_nhdsWithin hx)
    have e : range (collarMap ρ (f d)) = chartGraph (f d) '' halfCollar ρ :=
      (image_eq_range (chartGraph (f d)) (halfCollar ρ)).symm
    rw [← e]
    exact emb.isClosed_range
  have order : Disjoint (chartGraph (f 1) '' halfCollar ρ) (chartGraph (f (-1)) '' halfCollar ρ) :=
    hd.symm
  have eP : range ((halfBridgeOf χ a c B v outer).rectangle ρ) = halfModelPatch χ a k c ρ B f := by
    rw [rng]
    unfold halfModelPatch extendedPatch
    rw [coreMap_range]
    rfl
  refine ⟨halfModelScale χ a k c ρ B f,?_⟩
  unfold StackHalfBridge.hasScale
  rw [eP]
  refine ⟨fun X hX => ⟨halfModelScale_regular hc he hs hn hm ha hk hb hr hsmall hcore seam order
    hB hM' hz rfl closed hS hX,halfModelScale_bounds hc he hs hn hm ha hk hb hr hsmall hcore seam order
    hX⟩,?_,?_,fun e he' x hx =>
      halfModelScale_collar hc he hs hn hm ha hk hb hr hsmall hcore seam order he' hx⟩
  · intro X hX h2
    have col (e : ℝ) (he' : e = 1 ∨ e = -1) (x : ℝ × ℝ) (hx : x ∈ halfCollar ρ)
        (h2 : 2*ρ ≤ flatRadius (chartPlane (chartGraph (f e) x))) :
        halfModelScale χ a k c ρ B f (chartGraph (f e) x) =
          flatRadius (chartPlane (chartGraph (f e) x)) := by
      rw [(chartPlane_graph hsmall pos (f e) hx).1] at h2 ⊢
      refine (halfModelScale_collar hc he hs hn hm ha hk hb hr hsmall hcore seam order he' hx).trans
        (halfTailScale_outer pos ?_)
      exact (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hx.2.1)).mp h2
    rcases hX with (⟨q,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
    · exfalso
      have h1 := half_cosh_comparison hc he hs hn hm ha hk hb q.val.1 q.property.1
      have h4 : chartPlane (coreMap χ a k c ρ B q) =
          ray q.val.2 (forcedFactor χ a k c q.val.1 q.val.2) :=
        chartPlane_core hc he hs hn hm ha hk hb hr hsmall q
      unfold flatRadius at h2
      rw [h4,ray_square,Real.sqrt_sq h1.1.le] at h2
      have h3 : forcedFactor χ a k c q.val.1 q.val.2 ≤ ρ := q.property.2
      linarith
    · exact col 1 (.inl rfl) x hx h2
    · exact col (-1) (.inr rfl) x hx h2
  · intro p hp
    exact ⟨.inl (.inl ⟨⟨p,hp⟩,rfl⟩),halfModelScale_core hcore ⟨p,hp⟩⟩

end SteklovLean.Realization.Finite.BridgeScale
