module

public import SteklovLean.Realization.Finite.DoublingFullCore
public import SteklovLean.Realization.Finite.FullCollarNhds
public import SteklovLean.Realization.Finite.FullCollarSource

@[expose] public section

/-!
# The collars of the full bridges of a doubling

The estimate `full_collar_source` is applied on the doubling surface. The two graphs of the constructed bridge are the
forced tails up to the radius `√τ` (`full_model_tailed`), and the scale function of the surface is `tailScale` on them
(`fullBridgeScale_collar`).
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
local notation "proj" => articlePregluingVerticalGraphProjection
variable {U V : Type} [Fintype U] [Fintype V]

/-- The graphs of the constructed bridge are the forced tails up to the matching radius. -/
theorem full_model_tailed {u τ d : ℝ} {A : FiniteDoublingData u U V} (h : fullGraphs A τ d) (hu : 0 < u) (hu1 : u < 1)
    (i : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (hv : (fullModel h hu hu1 i B gap χ).valid (Real.sqrt τ)) :
    (fullModel h hu hu1 i B gap χ).tailed (Real.sqrt τ) := by
  intro e he y h₁ h₂
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := hv
  set T := fullModel h hu hu1 i B gap χ
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  obtain ⟨_,s₂,_⟩ := fullCut_spec c1 c2 c3 c4 c5 d1 d2 d3 h₁ he (fullAngle y)
  have r0 : 0 ≤ flatRadius y := Real.sqrt_nonneg _
  have sq : articlePregluingRadiusSq y ≤ ρ^2 := by
    have e : flatRadius y^2 = articlePregluingRadiusSq y := Real.sq_sqrt (by
      unfold articlePregluingRadiusSq; positivity)
    rw [← e]; exact pow_le_pow_left₀ r0 h₂ 2
  have pr := full_projection T.χ T.a T.k T.b T.c T.B
    (fullCut T.χ T.a T.k T.b T.c e (flatRadius y) (fullAngle y),fullAngle y)
  change fullRadius T.χ T.a T.k T.b T.c _ = flatRadius y at s₂
  rw [s₂,show fullRay (flatRadius y) (fullAngle y) = y from fullRay_angle y] at pr
  refine graphPoint_ext (congrArg Prod.fst pr) (congrArg Prod.snd pr) ?_
  change _ = articlePregluingThreeStageInterpolation ρ _ _ _ y
  rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ (sq.trans (by nlinarith))]
  change fullTailHeight T.χ T.a T.k T.b T.c e T.B y = _
  exact (articlePregluingGraphBlend_eq_inner hρ.le (show ρ < 2*ρ by linarith) _ _ _ sq).symm

/-- The horizontal radius of a point of a graph in the frame of a full centre. -/
theorem full_centreRadius {u : ℝ} (A : FiniteDoublingData u U V) (hu : 0 < u) (hu1 : u < 1) (i : U)
    (f : Plane → ℝ) (y : Plane) :
    centreRadius A (.inl i) (centrePoint A (.inl i)+fullAxesAt A hu hu1 i (flatGraph f y)) = flatRadius y := by
  change fullHorizontalRadius (A.fullPole i).val (fullPlace hu hu1 (A.fullPole i).val (flatGraph f y)) = _
  have e := fullPlace_radius_sq hu hu1 (A.fullPole i).val (flatGraph f y)
  change _ = articlePregluingRadiusSq (proj (flatGraph f y)) at e
  rw [proj_graph] at e
  unfold flatRadius
  rw [← e]
  exact (Real.sqrt_sq (show 0 ≤ fullHorizontalRadius (A.fullPole i).val _ from norm_nonneg _)).symm

theorem fullBridgeScale_collar {u τ d : ℝ} {A : FiniteDoublingData u U V} {h : fullGraphs A τ d} {hu : 0 < u}
    {hu1 : u < 1} {i : U} {B gap : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {P : Set ExteriorAmbient} {s : ExteriorAmbient → ℝ}
    (hs : fullBridgeScale h hu hu1 i B gap χ P s) (hv : (fullModel h hu hu1 i B gap χ).valid (Real.sqrt τ))
    {e : ℝ} (he : e = 1 ∨ e = -1) {x : Plane}
    (hx : x ∈ tailAnnulus (fullModel h hu hu1 i B gap χ).a (Real.sqrt τ)) :
    let T := fullModel h hu hu1 i B gap χ
    s (centrePoint A (.inl i)+fullAxesAt A hu hu1 i (flatGraph (T.f e) x)) =
      tailScale T.χ T.a T.k T.b T.c (Real.sqrt τ) e x := by
  intro T
  have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have hρ : 0 < Real.sqrt τ := lt_of_lt_of_le (by positivity) d4
  obtain ⟨_,_,s₃,s₄⟩ := hs
  rcases le_total (Real.sqrt τ) (flatRadius x) with r | r
  · exact s₄ e he x ((mem_fullAnnulus hρ).mpr ⟨r,hx.2⟩)
  · rw [full_model_tailed h hu hu1 i B gap χ hv e he' x hx.1 r]
    obtain ⟨_,s₂,_⟩ := fullCut_spec c1 c2 c3 c4 c5 d1 d2 d3 hx.1 he' (fullAngle x)
    refine (s₃ _ ((show fullRadius T.χ T.a T.k T.b T.c _ = flatRadius x from s₂).le.trans r)).2.trans ?_
    refine (tailScale_inner hρ ?_).symm
    have e : flatRadius x^2 = articlePregluingRadiusSq x := Real.sq_sqrt (by
      unfold articlePregluingRadiusSq; positivity)
    rw [← e]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) r 2

/-- **The tails and the matching annuli of the full bridges of a doubling.** -/
theorem doubling_full_collar {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ {c τ d δ E lo e : ℝ} {A : FiniteDoublingData c U V}
      {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      0 < τ → Real.sqrt τ ≤ 1/400 → doublingSetting A τ d P → doublingScale A τ d δ P s R →
      ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (i : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
      let T := fullModel h hc hc1 i B gap χ
      let X := fun x : Plane => centrePoint A (.inl i)+fullAxesAt A hc hc1 i (flatGraph (T.f e) x)
      P (.inl i) = (fun X => centrePoint A (.inl i)+fullAxesAt A hc hc1 i X) '' T.patch (Real.sqrt τ) →
      fullBridgeScale h hc hc1 i B gap χ (P (.inl i)) (s (.inl i)) → T.valid (Real.sqrt τ) →
      (e = 1 ∨ e = -1) → 0 < lo → lo ≤ Real.sqrt τ → T.a*(Real.cosh 1+1) < lo →
      FullCollarRings T (Real.sqrt τ) e lo α E →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ x : Plane, 2*lo ≤ flatRadius x → flatRadius x ≤ 7/2*Real.sqrt τ →
        X x ∈ doublingSurface A τ d P ∧ R (X x) = tailScale T.χ T.a T.k T.b T.c (Real.sqrt τ) e x ∧
          sourceBoundAt (doublingSurface A τ d P) (R (X x)) α κ (C*E) (fun X => Ω X*(R X^2*H X)) (X x) := by
  obtain ⟨Λ,hΛ,lip⟩ := tailScale_lipschitz
  obtain ⟨C,κ,hC,hκ,_,main⟩ := full_collar_source (α := α) (c := 2) (Λ := Λ) ha ha1 (by norm_num) hΛ.le
  refine ⟨κ,C,hκ,hC,?_⟩
  intro c τ d δ E lo e A P s R ht hρ1 set hR hc hc1 h i B gap χ T X eP hs hv he hlo hloρ hlo' rings ν H hν hH x x₁ x₂
  let ρ := Real.sqrt τ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ ≤ _ at hρ1
  have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  let L := fullAxesAt A hc hc1 i
  let p := centrePoint A (.inl i)
  let Q : ExteriorAmbient ≃ₜ ExteriorAmbient := L.toHomeomorph.trans (Homeomorph.addLeft p)
  have eP' : P (.inl i) = Q '' T.patch ρ := eP
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  obtain ⟨cont,mem,nh,_⟩ := full_collar_graph hv (full_model_tailed h hc hc1 i B gap χ hv) he'
  have sub : Q '' T.patch ρ ⊆ doublingSurface A τ d P := fun X hX => .inr (mem_iUnion.mpr ⟨.inl i,eP' ▸ hX⟩)
  have inP (y : Plane) (hy : y ∈ tailAnnulus T.a ρ) : X y ∈ P (.inl i) := by
    rw [eP']; exact mem_image_of_mem Q (mem y hy)
  have scale (y : Plane) (hy : y ∈ tailAnnulus T.a ρ) : R (X y) = tailScale T.χ T.a T.k T.b T.c ρ e y :=
    (hR.2.1 _ _ (inP y hy)).trans (fullBridgeScale_collar hs hv he hy)
  have rad (y : Plane) : centreRadius A (.inl i) (X y) = flatRadius y := full_centreRadius A hc hc1 i _ y
  have tx : x ∈ tailAnnulus T.a ρ := ⟨by linarith,by linarith⟩
  refine ⟨sub (eP' ▸ inP x tx),scale x tx,?_⟩
  refine main hν hH p L T ρ e lo E hρ0 (by linarith) hlo hloρ hlo' rings (Q.continuous.comp_continuousOn cont)
    (fun y hy => sub (eP' ▸ inP y hy)) (fun y h₁ h₂ => ?_) (fun y hy => ?_) (fun y hy y' hy' => ?_) x x₁ x₂
  · have ty : y ∈ tailAnnulus T.a ρ := ⟨h₁.le,h₂.le⟩
    have nb := set.patch_nhds (e := .inl i) (inP y ty) (by rw [rad y]; exact h₂.ne)
    rw [eP'] at nb
    have e₂ : 𝓝[doublingSurface A τ d P] (X y) = 𝓝[Q '' T.patch ρ] (X y) :=
      le_antisymm (nhdsWithin_le_iff.mpr nb) (nhdsWithin_mono _ sub)
    change map X (𝓝 y) = 𝓝[doublingSurface A τ d P] (X y)
    rw [e₂,show X = Q ∘ flatGraph (T.f e) from rfl,← map_map,nh y h₁ h₂]
    exact Q.isEmbedding.map_nhdsWithin_eq _ _
  · obtain ⟨_,_,h₂,h₃⟩ := hs.1 _ (inP y hy)
    change centreRadius A (.inl i) (X y)/2 ≤ s (.inl i) (X y) at h₂
    change s (.inl i) (X y) ≤ 2*centreRadius A (.inl i) (X y) at h₃
    rw [← hR.2.1 _ _ (inP y hy),rad y] at h₂ h₃
    exact ⟨h₂,h₃,h₃.trans (by linarith [hy.2])⟩
  · change |R (X y)-R (X y')| ≤ _
    rw [scale y hy,scale y' hy',dist_eq_norm]
    exact lip c1 c2 c3 c4 c5 d1 d2 d3 d4 he' y hy y' hy'

end SteklovLean.Realization.Finite.StackOuter
