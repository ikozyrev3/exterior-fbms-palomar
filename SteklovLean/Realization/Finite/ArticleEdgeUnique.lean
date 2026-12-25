module

public import SteklovLean.Realization.Finite.ArticleEdgeChart
public import SteklovLean.Realization.Finite.ArticleEdgeLipschitz

@[expose] public section

/-! Exactly two boundary points of each half-centre cut on each matched sheet. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

variable {c τ d : ℝ} {U V : Type} [Fintype U] [Fintype V]

def edgePatch (A : FiniteDoublingData c U V) (ρ : ℝ) (v : V) :=
  {q ∈ baseAway A ρ | (q.1 : ℝ) = Real.artanh c ∧
    centreDistance (seamPole A (.inr v)) q ≤ 16*ρ}

def graphEdge (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) (v : V) :=
  edgeCoord c (A.boundaryAngle v) ∘ outerSheet c (doublingSheets τ d A i)

theorem edge_lift (hn : 1/4 ≤ neckScale c) (θ : Real.Angle)
    (q : HalfCylinder (Real.artanh c)) (hq : (q.1 : ℝ) = Real.artanh c) :
    ∃ s : ℝ, |s| ≤ 24*centreDistance (boundaryCylinderPoint c θ) q ∧
      q = angularRay (boundaryCylinderPoint c θ) s := by
  let p := boundaryCylinderPoint c θ
  let a := Real.Angle.toReal (q.2-p.2)
  have h := ambient_chord_lower hn p q
  unfold cylinderPoleChordSeparation at h
  refine ⟨a,?_,?_⟩
  · have ha : |a|/3 ≤ angleChord (q.2-p.2) := angleChord_lower_bound_toReal _
    change |a| ≤ 24*centreDistance p q
    unfold centreDistance
    linarith [abs_nonneg ((q.1 : ℝ)-p.1)]
  · apply Prod.ext (Subtype.ext hq)
    change q.2 = p.2 + (a : AddCircle (2*Real.pi))
    rw [show (a : AddCircle (2*Real.pi)) = q.2-p.2 from Real.Angle.coe_toReal _]
    abel

theorem edgePatch_injective :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d < 1/2 → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, edgeBound A τ d 1 →
      ∀ i v, (∀ q ∈ edgePatch A (Real.sqrt τ) v,
        |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      InjOn (graphEdge A τ d i v) (edgePatch A (Real.sqrt τ) v) := by
  obtain ⟨ε,hε,H⟩ := uniform_edgeChart
  refine ⟨min (ε/400) (1/1600),by positivity,?_⟩
  intro d τ hd hd1 hs A hb i v hf q hq w hw he
  let c := realizationCriticalParameter d
  let θ : Real.Angle := A.boundaryAngle v
  let p := boundaryCylinderPoint c θ
  let f := doublingSheets τ d A i
  obtain ⟨s,hs',eq⟩ := edge_lift (critical_neck_lower hd hd1) θ q hq.2.1
  obtain ⟨t,ht',ew⟩ := edge_lift (critical_neck_lower hd hd1) θ w hw.2.1
  have hu (a) (ha : a ∈ edgePatch A (Real.sqrt τ) v) :
      centreDistance p a ≤ 16*Real.sqrt τ := ha.2.2
  obtain ⟨hr,hr'⟩ := le_min_iff.mp hs
  have h₁ : |s| ≤ 384*Real.sqrt τ := by linarith [hu q hq]
  have h₂ : |t| ≤ 384*Real.sqrt τ := by linarith [hu w hw]
  have hst : |t-s| ≤ 1/2 := by linarith [abs_sub t s]
  have eq' : boundaryCylinderPoint c q.2 = q := Prod.ext (Subtype.ext hq.2.1.symm) rfl
  have ew' : boundaryCylinderPoint c (edgeShift q.2 (t-s)) = w := by
    rw [eq,ew]
    refine Prod.ext ?_ ?_
    · rfl
    change (p.2 + (s : AddCircle (2*Real.pi))) + ((t-s : ℝ) : AddCircle (2*Real.pi)) =
      p.2 + (t : AddCircle (2*Real.pi))
    rw [AddCircle.coe_sub]
    abel
  have hh : |f w-f q| ≤ |t-s| := by
    have h := hb i q.2 (t-s) hst (by rw [eq']; exact hq.1) (by rw [ew']; exact hw.1)
    rw [eq',ew',one_mul] at h
    exact h
  have hq' : ‖((s,f q) : ℝ × ℝ)‖ < ε := by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
    have hx : |f q| ≤ Real.sqrt τ := hf q hq
    constructor <;> linarith
  have hw' : ‖((t,f w) : ℝ × ℝ)‖ < ε := by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
    have hx : |f w| ≤ Real.sqrt τ := hf w hw
    constructor <;> linarith
  have h := H hd hd1.le θ _ _ hq' hw' hh
  rw [eq,ew] at h he
  rw [edgeChart_graph,edgeChart_graph] at h
  change edgeCoord c θ (outerSheet c f (angularRay p s)) =
    edgeCoord c θ (outerSheet c f (angularRay p t)) at he
  rw [he,sub_self,abs_zero] at h
  have et : t = s := sub_eq_zero.mp (abs_eq_zero.mp (by
    change |t-s|/4 ≤ 0 at h
    linarith [abs_nonneg (t-s)]))
  rw [eq,ew,et]

def exactEdge (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  ∀ i v, ∃ a b, a ≠ b ∧
    graphEdge A τ d i v a = -(4*Real.sqrt τ) ∧ graphEdge A τ d i v b = 4*Real.sqrt τ ∧
    {q ∈ edgePatch A (Real.sqrt τ) v |
      onHorizontalLevel A (Real.sqrt τ) (.inr v) (outerSheet c (doublingSheets τ d A i) q)} =
        {a,b} ∧
    {q ∈ frontier (verticalSheets A τ d i) | (q.1 : ℝ) = Real.artanh c ∧
      centreDistance (seamPole A (.inr v)) q ≤ 16*Real.sqrt τ} = {a,b}

theorem exactEdge_of_injective {A : FiniteDoublingData c U V}
    (ht : 0 < τ) (hs : separateShells A τ) (hf : horizontalFrontier A τ d)
    (hc : ∀ i, IsClosed (verticalSheets A τ d i)) (he : halfRimEndpoints A τ d)
    (hinj : ∀ i v, InjOn (graphEdge A τ d i v) (edgePatch A (Real.sqrt τ) v))
    (hunit : ∀ i v, ∀ q ∈ edgePatch A (Real.sqrt τ) v,
      ‖outerSheet c (doublingSheets τ d A i) q‖ = 1) : exactEdge A τ d := by
  intro i v
  obtain ⟨s,_,t,_,h₁,h₂,ha,hb,hne,hL,hR⟩ := he i v
  let j : U ⊕ V := .inr v
  let a := angularRay (seamPole A j) s
  let b := angularRay (seamPole A j) t
  let Z := outerSheet c (doublingSheets τ d A i)
  let E := edgePatch A (Real.sqrt τ) v
  let S := {q ∈ E | onHorizontalLevel A (Real.sqrt τ) j (Z q)}
  let T := {q ∈ frontier (verticalSheets A τ d i) | (q.1 : ℝ) = Real.artanh c ∧
    centreDistance (seamPole A j) q ≤ 16*Real.sqrt τ}
  have hr := Real.sqrt_pos.mpr ht
  have h₀ : T ⊆ S := by
    rintro q ⟨hq,ht',hu⟩
    obtain ⟨k,_,hk,hlev⟩ := hf i q hq
    have e : j = k := by
      by_contra h
      exact disjoint_left.mp (hs h) hu (show centreDistance (seamPole A k) q ≤
        16*Real.sqrt τ by linarith)
    subst k
    exact ⟨⟨(frontier_subset_iff_isClosed.mpr (hc i) hq).1,ht',hu⟩,hlev⟩
  have hA : a ∈ T := ⟨h₁.1,rfl,h₁.2.2.1.trans (by linarith)⟩
  have hB : b ∈ T := ⟨h₂.1,rfl,h₂.2.2.1.trans (by linarith)⟩
  have hsub : ({a,b} : Set _) ⊆ T := insert_subset_iff.mpr ⟨hA,singleton_subset_iff.mpr hB⟩
  have hneg : graphEdge A τ d i v a = -(4*Real.sqrt τ) := hL.2.2.2
  have hpos : graphEdge A τ d i v b = 4*Real.sqrt τ := hR.2.2.2
  have hback : S ⊆ {a,b} := by
    rintro q ⟨hq,hl⟩
    let X := rimFrame c (A.boundaryAngle v) (Z q)
    have hx : ‖X‖ = 1 := (rimFrame_norm _ _).trans (hunit i v q hq)
    have hzero : (sphereChartInverse X).ofLp 0 = 0 := by
      rw [sphereChartInverse_axis_coord,hx]; ring
    have hsq : (sphereChartInverse X).ofLp 0 ^ 2 + (sphereChartInverse X).ofLp 1 ^ 2 =
        (4*Real.sqrt τ)^2 := hl.2
    rw [hzero,zero_pow (by decide : 2 ≠ 0),zero_add] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact Or.inr (hinj i v hq (h₀ hB).1 (h.trans hpos.symm))
    · exact Or.inl (hinj i v hq (h₀ hA).1 (h.trans hneg.symm))
  exact ⟨a,b,fun h => hne (congrArg Z h),hneg,hpos,Subset.antisymm hback (hsub.trans h₀),
    Subset.antisymm (h₀.trans hback) hsub⟩

theorem window_exactEdge {G : ℝ} (hg : 0 < G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      Real.sqrt τ ≤ δ → smallWindow d τ 1 A → properCutPair τ d A →
      edgeBound A τ d 1 → halfRimEndpoints A τ d → rimIncidence A τ d →
      horizontalFrontier A τ d → exactEdge A τ d := by
  obtain ⟨r,hr,H⟩ := edgePatch_injective (U := U) (V := V)
  obtain ⟨ε,hε,E⟩ := outerSheet_sphere
  refine ⟨min r (ε/2),by positivity,?_⟩
  filter_upwards [baseAway_separated (U := U) (V := V) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d b hd hd1 u hu τ A ha hs hw hp hb he hi hf
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hsep := b u hu A ha
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  have hsmall (i v) (q) (hq : q ∈ edgePatch A (Real.sqrt τ) v) :
      |doublingSheets τ d A i q| ≤ Real.sqrt τ := by
    have ht : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      rw [hq.2.1,realizationCriticalHeight]
      linarith [Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
    have h := hw q ht (hsep q hq.1)
    unfold doublingSheets
    split <;> simpa only [abs_neg,one_mul] using h
  refine exactEdge_of_injective (finiteDoublingWaistScale_pos _ _) hi.1 hf
    (fun i => verticalDomain_closed hc.1 hc.2 A _ _
      (hp i _ (baseAway_closed hc.1 hc.2 A _) hsep).1) he
    (fun i v => H hd hd1 hs₁ A hb i v (hsmall i v)) ?_
  intro i v q hq
  have h := (hsmall i v q hq).trans_lt (show Real.sqrt τ < ε by linarith)
  have eq : q = boundaryCylinderPoint (realizationCriticalParameter d) q.2 :=
    Prod.ext (Subtype.ext hq.2.1) rfl
  rw [eq] at h ⊢
  exact E hc.1 hc.2 _ _ h

theorem matched_exactEdge (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        exactEdge A τ d := by
  obtain ⟨δ,hδ,H⟩ := window_exactEdge (U := ZMod γ) (V := ZMod b)
    (half_pos (doublingSourceGamma_pos γ b))
  obtain ⟨r,rfl,_,W⟩ := matched_window_height γ b
  obtain ⟨r,L,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  filter_upwards [H,W δ 1 hδ one_pos,P,matched_edgeBound γ b one_pos,
    matched_halfRimEndpoints γ b,matched_rimIncidence γ b,matched_horizontalFrontier γ b]
    with d h w p e m n f F hF
  obtain ⟨z,hz,heq,hs,_,hw,hv,ha⟩ := w F hF
  obtain ⟨a,ha',_,_,hp,_⟩ := p F hF
  obtain ⟨u,hu,_,hb⟩ := e F hF
  obtain ⟨v,hv',_,he⟩ := m F hF
  obtain ⟨x,hx,_,hi⟩ := n F hF
  obtain ⟨y,hy,_,hf⟩ := f F hF
  have ea : a = z := Subtype.ext (ha'.trans hz.symm)
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  have ev : v = z := Subtype.ext (hv'.trans hz.symm)
  have ex : x = z := Subtype.ext (hx.trans hz.symm)
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  subst a u v x y
  exact ⟨z,hz,heq,h _ hv _ ha hs hw hp hb he hi hf⟩

theorem genusZero_exactEdge (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, exactEdge (genusZeroNativeData b d) (genusZeroWaist b d) d := by
  obtain ⟨δ,hδ,H⟩ := window_exactEdge (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b)
  filter_upwards [H,genusZero_window_height b hδ one_pos,genusZero_proper_cuts b,
    genusZero_edgeBound b one_pos,genusZero_halfRimEndpoints b,genusZero_rimIncidence b,
    genusZero_horizontalFrontier b] with d h w p e m n f
  exact h _ le_rfl _ (fun k => Fin.elim0 k) w.1 w.2.2 p.2 e m n f

end SteklovLean.Realization.Finite.BridgeScale
