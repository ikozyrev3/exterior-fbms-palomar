module

public import SteklovLean.Realization.Finite.ArticleFullPlacedScale
public import SteklovLean.Realization.Finite.DoublingBridgeCore
public import SteklovLean.Realization.Finite.FullBridgeModel

@[expose] public section

/-!
# The cores of the full bridges of a doubling

`fullGraphs.model` is the full bridge at a centre in its model frame. It is valid for small waists (`full_model_valid`),
and the source on its core is bounded by a multiple of the bridge error (`doubling_full_core`).
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph BridgeScale InitialError BridgeCurvature
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- The full bridge at the centre `i` in the model frame. -/
def fullModel {u τ d : ℝ} {A : FiniteDoublingData u U V} (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1) (i : U)
    (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) : FullBridge :=
  let l := annulusRadius u (A.fullPole i).val.1
  let a := τ*A.fullWeight i
  let b := a/l*finiteDoublingFullRadialForce d A i
  let c := a/l*finiteDoublingFullAngularForce d A i
  let k := articleBridgeMiddleGraphTraceFreeCoefficient (Function.curry B)
  ⟨χ,a,k,b,c,Function.curry B,
    fullInterpolant χ a k b c (Real.sqrt τ) (Function.curry B) gap (h.outer hu hu1 i)⟩

/-- The linear part of the frame at a full centre. -/
def fullAxesAt {u : ℝ} (A : FiniteDoublingData u U V) (hu : 0 < u) (hu1 : u < 1) (i : U) :
    ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  fullFrame hu hu1 (A.fullPole i).val.1 (Real.Angle.toReal (A.fullPole i).val.2)

theorem annular_continuousOn {f : ℝ × ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : Continuous (annularMap ρ false f)) :
    ContinuousOn f (fullAnnulus ρ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have c : Continuous (annularPlane ρ false) := by
    have hc := Real.Angle.continuous_cos
    have hs := Real.Angle.continuous_sin
    unfold annularPlane fullRay annularRadius
    simp only [Bool.false_eq_true,ite_false]
    fun_prop
  have e := (c.isClosedEmbedding (annularPlane_injective hρ false)).isEmbedding.isInducing
  rw [← annularPlane_range hρ false,← image_univ,e.continuousOn_image_iff,continuousOn_univ]
  have h2 : Continuous fun p => annularMap ρ false f p 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp h
  refine h2.congr fun p => ?_
  exact articlePregluingVerticalGraphPoint_coord2 _ _

/-- **The full bridges are valid in the model frame** for small waists, and their images are the moved patches. -/
theorem full_model_valid {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {u d : ℝ} {A : FiniteDoublingData u U V} (hu : 0 < u) (hu1 : u < 1) (h : fullGraphs A t d),
      h.ordered → ∀ (i : U) (α : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A t d α K i B gap →
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
      tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
      (fullModel h hu hu1 i B gap χ).valid (Real.sqrt t) ∧
      range (h.cylinder hu hu1 i B gap χ) = (fun X => centrePoint A (.inl i)+fullAxesAt A hu hu1 i X) ''
        (fullModel h hu hu1 i B gap χ).patch (Real.sqrt t) := by
  filter_upwards [fullGraphs.extended (U := U) (V := V) K hK,eventually_full_bounds K hK,
    eventually_full_gap_lower hK,self_mem_nhdsWithin] with t H E L ht
  intro u d A hu hu1 h ho i α B gap hdata χ hc he hs hn hm
  change 0 < t at ht
  obtain ⟨ha,haw,hca,hC,_,hz,hB,hM,_,hv,_⟩ := hdata
  let ρ := Real.sqrt t
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  let T := fullModel h hu hu1 i B gap χ
  obtain ⟨hk,hb,hr,hM',hka,hβ⟩ := E T.a T.b T.c α (Function.curry B) ha haw hca hB hM
  obtain ⟨_,eq,_⟩ := H hu hu1 h ho i χ hc he hs hn hm T.a T.b T.c α B ha haw hca hB hM hz hC gap hv
  change T.a*(Real.cosh 1+1) ≤ ρ at hr
  have hsize : 2*T.a ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) ha.le
    change T.a*1 ≤ T.a*Real.cosh 1 at this
    linarith
  have core := fullCore_embedding hc he hs hn hm ha hk hb (Function.curry B) hB hM' hz hsize rfl hka hβ
  refine ⟨⟨⟨hc,he,hs,hn,hm⟩,⟨ha,hk,hb,hr⟩,hC,core,fun e he' => ?_,fun e he' φ => ?_,fun x hx => ?_⟩,?_⟩
  · refine annular_continuousOn hρ (fullInterpolant_embedding hc he hs hn hm ha hk hb hr he' (Function.curry B) hC gap
      (h.outer hu hu1 i) false (fullGapEstimate_continuous ht ha hv) ?_).continuous
    exact (h hu hu1 (if e < 0 then 0 else 1) i).choose_spec.choose_spec.2.1
  · exact fullInner_seam hc he hs hn hm ha hk hb hr he' (Function.curry B) gap (h.outer hu hu1 i) φ
  · exact fullInterpolant_order hc he hs hn hm ha hk hb hr
      (Function.curry B) gap (h.outer hu hu1 i) hB hM' hz rfl hka hβ x hx
      (ha.trans_le (L T.a T.b T.c α gap ha haw hca hv x hx)) (fun hx' => by
        simpa [fullGraphs.outer,show ¬(1:ℝ) < 0 by norm_num] using ho hu hu1 i x hx hx')
  · have e := congrArg (fun S => fullPlace hu hu1 (A.fullPole i).val '' S) eq
    refine Eq.trans ?_ e
    exact range_comp (fullPlace hu hu1 (A.fullPole i).val)
      (fullExtendedMap χ T.a T.k T.b T.c ρ (Function.curry B) gap (h.outer hu hu1 i))

/-- **The cores of the full bridges of a doubling.** For `|σ| ≤ S` the source is bounded by a multiple of the bound
`E` of the bridge estimate. -/
theorem doubling_full_core {α S : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ {c τ d δ ε E : ℝ} {A : FiniteDoublingData c U V}
      {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      0 < τ → Real.sqrt τ ≤ 1/400 → doublingSetting A τ d P → doublingScale A τ d δ P s R →
      ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (i : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
      let T := fullModel h hc hc1 i B gap χ
      let X := fun x : Plane => centrePoint A (.inl i)+fullAxesAt A hc hc1 i (T.core x)
      P (.inl i) = (fun X => centrePoint A (.inl i)+fullAxesAt A hc hc1 i X) '' T.patch (Real.sqrt τ) →
      fullBridgeScale h hc hc1 i B gap χ (P (.inl i)) (s (.inl i)) → T.valid (Real.sqrt τ) →
      4*(T.a*Real.cosh (S+1)) ≤ Real.sqrt τ → 0 ≤ E →
      bridgeError false T.χ T.a T.k T.b T.c α τ S ε E (Function.uncurry T.B) →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ x : Plane, |x.1| ≤ S → |x.2| ≤ 4 →
        X x ∈ doublingSurface A τ d P ∧ R (X x) = T.a*Real.cosh x.1 ∧
          sourceBoundAt (doublingSurface A τ d P) (R (X x)) α κ (C*E) (fun X => Ω X*R X^2*H X) (X x) := by
  obtain ⟨κ,C,hκ,hC,core⟩ := full_core_source (S := S) ha ha1
  refine ⟨κ,C,hκ,hC,?_⟩
  intro c τ d δ ε E A P s R ht hρ1 set hR hc hc1 h i B gap χ T X eP hs hv small hE err ν H hν hH x hxS hx2
  let ρ := Real.sqrt τ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hρ1
  change 4*(T.a*Real.cosh (S+1)) ≤ ρ at small
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  obtain ⟨_,s₂,s₃,_⟩ := hs
  have pt (y : Plane) (h : |y.1| ≤ S+1) :
      X y ∈ P (.inl i) ∧ s (.inl i) (X y) = T.a*Real.cosh y.1 ∧ T.a*Real.cosh y.1 ≤ ρ/4 := by
    have ch : Real.cosh y.1 ≤ Real.cosh (S+1) := by
      rw [Real.cosh_le_cosh]; exact h.trans (le_abs_self _)
    have h₂ := mul_le_mul_of_nonneg_left ch d1.le
    have h₁ := (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 y.1 (y.2 : Real.Angle)).2.1
    have h₃ := s₃ (y.1,(y.2 : Real.Angle)) (by
      change fullRadius T.χ T.a T.k T.b T.c (y.1,(y.2 : Real.Angle)) ≤ ρ
      linarith)
    exact ⟨h₃.1,h₃.2,by linarith⟩
  have scale (y : Plane) (h : |y.1| ≤ S+1) : R (X y) = T.a*Real.cosh y.1 := by
    obtain ⟨m₁,m₂,_⟩ := pt y h
    rw [hR.2.1 _ _ m₁,m₂]
  have xS : |x.1| ≤ S+1 := by linarith
  refine ⟨.inr (mem_iUnion.mpr ⟨_,(pt x xS).1⟩),scale x xS,?_⟩
  rw [scale x xS]
  refine core hv (by change 4*ρ < 1; linarith) small hE err (fun y hy => ?_) ?_ scale hν hH x hxS hx2
  · obtain ⟨m₁,m₂,m₃⟩ := pt y hy
    rw [← eP]
    refine set.patch_nhds m₁ fun e => ?_
    have h₁ : s (.inl i) (X y) = centreRadius A (.inl i) (X y) :=
      s₂ _ m₁ (by
        change 2*ρ ≤ centreRadius A (.inl i) (X y)
        change centreRadius A (.inl i) (X y) = 4*ρ at e
        rw [e]; linarith)
    change centreRadius A (.inl i) (X y) = 4*ρ at e
    rw [m₂,e] at h₁
    linarith
  · rw [← eP]
    exact fun X hX => .inr (mem_iUnion.mpr ⟨.inl i,hX⟩)

end SteklovLean.Realization.Finite.StackOuter
