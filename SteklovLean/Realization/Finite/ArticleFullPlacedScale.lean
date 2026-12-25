module

public import SteklovLean.Realization.Finite.ArticleFullBridgeOriented
public import SteklovLean.Realization.Finite.ArticleFullBridgeScale
public import SteklovLean.Realization.Finite.ArticleFullMiddleSmooth

@[expose] public section

/-! The scale function on the placed full bridges of the doubling. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {U V : Type} [Fintype U] [Fintype V]

/-- Transport of a regular function by the placement at a pole. -/
theorem surfaceRegularAt.place {n : WithTop ℕ∞} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : HalfCylinder (Real.artanh c)) {M : Set ExteriorAmbient} {f : ExteriorAmbient → ℝ}
    {x : ExteriorAmbient} (h : surfaceRegularAt n M f x) :
    surfaceRegularAt n (fullPlace hc hc1 p '' M) (f ∘ (fullPlace hc hc1 p).symm)
      (fullPlace hc hc1 p x) := by
  obtain ⟨G,hG,e⟩ := h
  let T := fullPlace hc hc1 p
  have hs : ContDiff ℝ n T.symm := by
    have h1 : ContDiff ℝ n (fun X : ExteriorAmbient =>
        (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm (-annulusCylinderPosition c p + X)) :=
      (fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_const.add contDiff_id)
    exact h1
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

/-- A scale function on a full bridge with its collars: regular, exactly `a cosh σ` on the
bridge, equal to the horizontal radius from `2ρ` on, and comparable to it everywhere. On the two collars it is the
interpolation `tailScale`. -/
def fullBridgeScale {c τ d : ℝ} {A : FiniteDoublingData c U V} (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1) (i : U)
    (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (P : Set ExteriorAmbient) (s : ExteriorAmbient → ℝ) : Prop :=
  let p := (A.fullPole i).val
  let L := annulusRadius c p.1
  let a := τ*A.fullWeight i
  let b := a/L*finiteDoublingFullRadialForce d A i
  let e := a/L*finiteDoublingFullAngularForce d A i
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
  (∀ X ∈ P, surfaceRegularAt ∞ P s X ∧ 0 < fullHorizontalRadius p X ∧
    fullHorizontalRadius p X/2 ≤ s X ∧ s X ≤ 2*fullHorizontalRadius p X) ∧
  (∀ X ∈ P, 2*Real.sqrt τ ≤ fullHorizontalRadius p X → s X = fullHorizontalRadius p X) ∧
  (∀ q ∈ fullDomain χ a k b e (Real.sqrt τ),
    fullPlace hc hc1 p (fullPoint χ a k b e (curry B) q) ∈ P ∧
    s (fullPlace hc hc1 p (fullPoint χ a k b e (curry B) q)) = a*Real.cosh q.1) ∧
  ∀ d' : ℝ, (d' = 1 ∨ d' = -1) → ∀ x ∈ fullAnnulus (Real.sqrt τ),
    s (fullPlace hc hc1 p (flatGraph
      (fullInterpolant χ a k b e (Real.sqrt τ) (curry B) gap (h.outer hc hc1 i) d') x)) =
      tailScale χ a k b e (Real.sqrt τ) d' x

theorem full_bridge_scale {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d < 1/2 →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      separateShells A t → fullShellControl A t d 1 → fullShellDifference A t d →
      shellsRegular A t d →
      ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
        (h : fullGraphs A t d), h.ordered →
      ∀ (i : U) (α : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A t d α K i B gap →
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
      tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
      ∃ s, fullBridgeScale h hu hu1 i B gap χ (range (h.cylinder hu hu1 i B gap χ)) s := by
  obtain ⟨ε₁,h₁,plat⟩ := full_plateau_regular (U := U) (V := V)
  obtain ⟨ε₂,h₂,out⟩ := full_outer_regular (U := U) (V := V)
  obtain ⟨ε₃,h₃,mid⟩ := full_middle_smooth (U := U) (V := V)
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [fullGraphs.extended (U := U) (V := V) K hK,eventually_full_bounds K hK,
    eventually_full_gap_lower hK,hlim.eventually_lt_const h₁,hlim.eventually_lt_const h₂,hlim.eventually_lt_const h₃,
    self_mem_nhdsWithin] with t H E L s₁ s₂ s₃ ht
  intro d hd hd1 A hp hsep ctrl diff reg hu hu1 h ho i α B gap hdata χ hc he hs hn hm
  change 0 < t at ht
  have hneck := critical_neck_lower hd hd1
  have hpl := plat d hd hd1 t ht s₁.le A hp hsep α K i B gap hdata
  have hS := mid d hd hd1 t ht s₃.le A hp hsep α K i B gap hdata
  obtain ⟨ha,haw,hca,hC,_,hz,hB,hM,_,hv,_⟩ := hdata
  let ρ := Real.sqrt t
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  let p := (A.fullPole i).val
  let l := annulusRadius (realizationCriticalParameter d) p.1
  let a := t*A.fullWeight i
  let b := a/l*finiteDoublingFullRadialForce d A i
  let c := a/l*finiteDoublingFullAngularForce d A i
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
  obtain ⟨hk,hb,hr,hM',hka,hβ⟩ := E a b c α (curry B) ha haw hca hB hM
  obtain ⟨_,eq,_⟩ := H hu hu1 h ho i χ hc he hs hn hm a b c α B ha haw hca hB hM hz hC gap hv
  change a*(Real.cosh 1+1) ≤ ρ at hr
  have hsize : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  have core := fullCore_embedding hc he hs hn hm ha hk hb (curry B) hB hM' hz hsize rfl hka hβ
  have order (x) (hx : x ∈ fullAnnulus ρ) := fullInterpolant_order hc he hs hn hm ha hk hb hr
    (curry B) gap (h.outer hu hu1 i) hB hM' hz rfl hka hβ x hx
    (ha.trans_le (L a b c α gap ha haw hca hv x hx)) (fun hx' => by
      simpa [fullGraphs.outer,show ¬(1:ℝ) < 0 by norm_num] using ho hu hu1 i x hx hx')
  let f := fullInterpolant χ a k b c ρ (curry B) gap (h.outer hu hu1 i)
  have closed (e : ℝ) (he' : |e| = 1) : IsClosed (flatGraph (f e) '' fullAnnulus ρ) :=
    (flat_unitNormal hρ (fullCollar_regular hc he hs hn hm ha hk hb (curry B) hB rfl hr he' (hpl e)
      (out hu hu1 hneck ht s₂.le ctrl diff reg h _ i))).1
  have seam (e : ℝ) (he' : |e| = 1) (φ : Real.Angle) : flatGraph (f e) (fullRay ρ φ) =
      fullPoint χ a k b c (curry B) (fullCut χ a k b c e ρ φ,φ) :=
    fullInner_seam hc he hs hn hm ha hk hb hr he' (curry B) gap (h.outer hu hu1 i) φ
  let M := fullModelPatch χ a k b c ρ (curry B) f
  have rg : range (h.cylinder hu hu1 i B gap χ) = fullPlace hu hu1 p '' M := by
    have e := congrArg (fun S => fullPlace hu hu1 p '' S) eq
    refine Eq.trans ?_ e
    exact range_comp (fullPlace hu hu1 p) (fullExtendedMap χ a k b c ρ (curry B) gap (h.outer hu hu1 i))
  let s := fullModelScale χ a k b c ρ (curry B) f
  have rad (X : ExteriorAmbient) : fullHorizontalRadius p (fullPlace hu hu1 p X) =
      flatRadius (articlePregluingVerticalGraphProjection X) := by
    unfold flatRadius
    rw [show articlePregluingRadiusSq (articlePregluingVerticalGraphProjection X) =
        fullHorizontalRadius p (fullPlace hu hu1 p X)^2 from (fullPlace_radius_sq hu hu1 p X).symm,
      Real.sqrt_sq (show 0 ≤ fullHorizontalRadius p (fullPlace hu hu1 p X) from norm_nonneg _)]
  have back (X : ExteriorAmbient) : (s ∘ (fullPlace hu hu1 p).symm) (fullPlace hu hu1 p X) = s X :=
    congrArg s ((fullPlace hu hu1 p).symm_apply_apply X)
  refine ⟨s ∘ (fullPlace hu hu1 p).symm,?_⟩
  rw [rg]
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨X,hX,rfl⟩
    have bd := fullModelScale_bounds hc he hs hn hm ha hk hb hr core seam order hX
    change _ ∧ 0 < fullHorizontalRadius p _ ∧ fullHorizontalRadius p _/2 ≤ _ ∧
      _ ≤ 2*fullHorizontalRadius p _
    rw [rad,back]
    exact ⟨(fullModelScale_regular hc he hs hn hm ha hk hb hr core seam order hB hM' hz rfl closed
      hS hX).place hu hu1 p,bd⟩
  · rintro _ ⟨X,hX,rfl⟩ h2
    change 2*ρ ≤ fullHorizontalRadius p _ at h2
    change _ = fullHorizontalRadius p _
    rw [rad] at h2 ⊢
    rw [back]
    have col (e : ℝ) (he' : e = 1 ∨ e = -1) (x : ℝ × ℝ) (hx : x ∈ fullAnnulus ρ)
        (h2 : 2*ρ ≤ flatRadius (articlePregluingVerticalGraphProjection (flatGraph (f e) x))) :
        s (flatGraph (f e) x) =
          flatRadius (articlePregluingVerticalGraphProjection (flatGraph (f e) x)) := by
      have pr : articlePregluingVerticalGraphProjection (flatGraph (f e) x) = x :=
        articlePregluingVerticalGraphProjection_point _ _
      rw [pr] at h2 ⊢
      refine (fullModelScale_collar hc he hs hn hm ha hk hb hr core seam order he' hx).trans
        (tailScale_outer hρ ?_)
      exact (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hx.1)).mp h2
    rcases hX with (⟨q,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
    · exfalso
      have h1 := cosh_radius_comparison hc he hs hn hm ha hk hb q.val.1 q.val.2
      unfold fullCoreMap flatRadius at h2
      rw [full_projection,fullRay_square,Real.sqrt_sq h1.1.le] at h2
      have h3 : fullRadius χ a k b c q.val ≤ ρ := q.property
      linarith
    · exact col 1 (.inl rfl) x hx h2
    · exact col (-1) (.inr rfl) x hx h2
  · intro q hq
    refine ⟨mem_image_of_mem _ (.inl (.inl ⟨⟨q,hq⟩,rfl⟩)),(back _).trans ?_⟩
    exact fullModelScale_core core ⟨q,hq⟩
  · intro e he' x hx
    exact (back _).trans (fullModelScale_collar hc he hs hn hm ha hk hb hr core seam order he' hx)

end SteklovLean.Realization.Finite.BridgeScale
