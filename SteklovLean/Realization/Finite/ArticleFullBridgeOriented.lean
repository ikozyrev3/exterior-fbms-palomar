module

public import SteklovLean.Realization.Finite.ArticleDoublingOriented
public import SteklovLean.Realization.Finite.ArticleFullBridgeNormal
public import SteklovLean.Realization.Finite.ArticleFullGapRegular
public import SteklovLean.Realization.Finite.ArticleMixedAttachment

@[expose] public section

/-! The placed full bridge has a unit normal which on both contact circles agrees, up to
one common sign, with the opposite normals of the two sheets. -/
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

/-- Transport of a unit normal by the placement at a pole. -/
theorem unitNormalOn.place {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
    {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient} (h : unitNormalOn M ν) :
    ∃ μ, unitNormalOn (fullPlace hc hc1 p '' M) μ ∧
      ∀ x ∈ M, μ (fullPlace hc hc1 p x) = fullFrame hc hc1 p.1 (Real.Angle.toReal p.2) (ν x) := by
  let T := fullFrame hc hc1 p.1 (Real.Angle.toReal p.2)
  have emb : IsEmbedding (M.domRestrict (fullPlace hc hc1 p)) :=
    (fullPlace hc hc1 p).isEmbedding.comp IsEmbedding.subtypeVal
  obtain ⟨μ,hμ,val⟩ := h.conformal emb
    (D := fun _ => (T.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient))
    (fun x _ => (T.toContinuousLinearEquiv.hasFDerivAt.const_add
      (annulusCylinderPosition c p)).hasFDerivWithinAt) continuousOn_const
    (c := fun _ => 1) (fun _ _ => one_pos)
    (fun x _ u w => by rw [one_mul]; exact T.inner_map_map u w)
  refine ⟨μ,hμ,fun x hx => (val x hx).trans ?_⟩
  change ‖T (ν x)‖⁻¹ • T (ν x) = T (ν x)
  rw [T.norm_map,(h.2 x hx).1,inv_one,one_smul]

/-- The immersed extensions of the sheets on the shells of the full poles. -/
def shellsRegular {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) : Prop :=
  ∀ (i : Fin 2) (j : U), ∀ q ∈ fullShell (A.fullPole j).val (Real.sqrt τ),
    ∃ Φ, sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ

theorem fullGraphs.sheetGraph {c τ d : ℝ} {A : FiniteDoublingData c U V} (h : fullGraphs A τ d)
    (hc : 0 < c) (hc1 : c < 1) (i : Fin 2) (j : U) :
    ∃ g, fullSheetGraph hc hc1 (A.fullPole j).val (Real.sqrt τ) (doublingSheets τ d A i) g
        (h.graph hc hc1 i j) ∧ MapsTo g (fullCircle (Real.sqrt τ)) (verticalSheets A τ d i) := by
  obtain ⟨h1,_,h2,h3,_,h4⟩ := (h hc hc1 i j).choose_spec.choose_spec
  exact ⟨(h hc hc1 i j).choose,⟨h1,h2,h3⟩,h4⟩

theorem fullSheetBounds_of {c τ d : ℝ} {A : FiniteDoublingData c U V}
    (ctrl : fullShellControl A τ d 1) (diff : fullShellDifference A τ d) (i : Fin 2) (j : U) :
    fullSheetBounds (A.fullPole j).val (Real.sqrt τ) (doublingSheets τ d A i) :=
  let h := ctrl i j
  ⟨h.1,h.2.2.1,h.2.2.2.1,diff i j⟩

/-- The heights of the sheets over the full annuli are regular. -/
theorem full_outer_regular :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c τ d : ℝ} (hc : 0 < c) (hc1 : c < 1), 1/4 ≤ neckScale c → 0 < τ →
      Real.sqrt τ ≤ ε → ∀ {A : FiniteDoublingData c U V}, fullShellControl A τ d 1 →
      fullShellDifference A τ d → shellsRegular A τ d → ∀ (h : fullGraphs A τ d) (i : Fin 2) (j : U),
      annularRegular (Real.sqrt τ) (h.graph hc hc1 i j) := by
  obtain ⟨ε,hε,H⟩ := sheetProjection_orientation
  refine ⟨ε,hε,?_⟩
  intro c τ d hc hc1 hn ht hs A ctrl diff reg h i j x hx
  obtain ⟨g,G,_⟩ := h.sheetGraph hc hc1 i j
  obtain ⟨Φ,hΦ⟩ := reg i j (g x) (G.maps hx)
  obtain ⟨hP,det⟩ := H hc hc1 hn (Real.sqrt_pos.mpr ht) hs _ _ (fullSheetBounds_of ctrl diff i j)
    (g x) (G.maps hx) (by rw [G.plane hx]; exact hx) Φ hΦ
  obtain ⟨Q,_,hQ,_,e,_⟩ := G.regular hx hΦ hP det
  exact ⟨Q,hQ,e⟩

theorem full_bridge_oriented {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d < 1/2 →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      separateShells A t → fullShellControl A t d 1 → fullShellDifference A t d →
      shellsRegular A t d → IsClosedEmbedding (verticalFamily A t d) →
      ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
        (h : fullGraphs A t d), h.ordered →
      ∀ (i : U) (α : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A t d α K i B gap →
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
      tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
      (∀ X ∈ retainedSheets A t d, X ∈ range (h.cylinder hu hu1 i B gap χ) →
        ∃ k φ, X = h.circle hu hu1 k i φ) →
      ∃ δ β, bridgeNormal A t d (range (h.cylinder hu hu1 i B gap χ)) δ β := by
  obtain ⟨ε₁,h₁,plat⟩ := full_plateau_regular (U := U) (V := V)
  obtain ⟨ε₂,h₂,out⟩ := full_outer_regular (U := U) (V := V)
  obtain ⟨ε₃,h₃,ori⟩ := sheetProjection_orientation
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [fullGraphs.extended (U := U) (V := V) K hK,eventually_full_bounds K hK,
    eventually_full_gap_lower hK,hlim.eventually_lt_const h₁,hlim.eventually_lt_const h₂,
    hlim.eventually_lt_const h₃,self_mem_nhdsWithin] with t H E L s₁ s₂ s₃ ht
  intro d hd hd1 A hp hsep ctrl diff reg emb hu hu1 h ho i α B gap hdata χ hc he hs hn hm con
  change 0 < t at ht
  have hneck := critical_neck_lower hd hd1
  have hpl := plat d hd hd1 t ht s₁.le A hp hsep α K i B gap hdata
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
  obtain ⟨μ,hμ,val⟩ := full_bridge_normal hc he hs hn hm ha hk hb (curry B) hB hM' hz rfl hr core
    (gap := gap) (outer := h.outer hu hu1 i) (fun s _ => hpl s)
    (fun s _ => out hu hu1 hneck ht s₂.le ctrl diff reg h _ i) order
  obtain ⟨β,hβ',val'⟩ := hμ.place hu hu1 p
  obtain ⟨δ,hδ,sign⟩ := unitCross_isometry (fullFrame hu hu1 p.1 (Real.Angle.toReal p.2))
  have rg : range (h.cylinder hu hu1 i B gap χ) = fullPlace hu hu1 p ''
      fullExtendedPatch χ a k b c ρ (curry B) gap (h.outer hu hu1 i) := by
    have e := congrArg (fun S => fullPlace hu hu1 p '' S) eq
    refine Eq.trans ?_ e
    exact range_comp (fullPlace hu hu1 p) (fullExtendedMap χ a k b c ρ (curry B) gap (h.outer hu hu1 i))
  refine ⟨δ,β,hδ,rg ▸ hβ',?_⟩
  intro j q hq hX Φ hΦ
  obtain ⟨m,φ,e⟩ := con _ (mem_iUnion.mpr ⟨j,q,hq,rfl⟩) hX
  obtain ⟨g,G,hg⟩ := h.sheetGraph hu hu1 m i
  let x := fullRay (4*ρ) φ
  have hx0 : x ∈ fullCircle ρ := by
    rw [← fullCircle_range hρ]
    exact mem_range_self _
  have hx : x ∈ fullAnnulus ρ := fullCircle_subset hρ hx0
  have e1 : outerSheet _ (doublingSheets t d A j) q = outerSheet _ (doublingSheets t d A m) (g x) :=
    e.trans (G.graph x hx)
  have e2 := emb.injective (show verticalFamily A t d ⟨j,⟨q,hq⟩⟩ =
    verticalFamily A t d ⟨m,⟨_,hg hx0⟩⟩ from e1)
  have e3 : j = m := congrArg Sigma.fst e2
  subst e3
  have e4 : q = g x := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e2).2)
  subst e4
  obtain ⟨hP,det⟩ := ori hu hu1 hneck hρ s₃.le _ _ (fullSheetBounds_of ctrl diff j i)
    (g x) (G.maps hx) (by rw [G.plane hx]; exact hx) Φ hΦ
  have hout : h.outer hu hu1 i (sheetSign j) = h.graph hu hu1 j i := by
    fin_cases j <;> norm_num [fullGraphs.outer,sheetSign]
  obtain ⟨m1,m2⟩ := G.normal_match hρ (fullRay_square _ _) hΦ hP det
    (fullTailHeight χ a k b c (sheetSign j) (curry B)) (hpl (sheetSign j)) hδ sign
  have hF : fullInterpolant χ a k b c ρ (curry B) gap (h.outer hu hu1 i) (sheetSign j) =
      articlePregluingThreeStageInterpolation ρ (fullTailHeight χ a k b c (sheetSign j) (curry B))
        (articlePregluingPlateauGraph (sheetSign j) B gap) (h.graph hu hu1 j i) := by
    unfold fullInterpolant
    rw [hout]
    rfl
  have mem : flatGraph (fullInterpolant χ a k b c ρ (curry B) gap (h.outer hu hu1 i) (sheetSign j)) x ∈
      fullExtendedPatch χ a k b c ρ (curry B) gap (h.outer hu hu1 i) := by
    fin_cases j
    · exact .inr ⟨x,hx,rfl⟩
    · exact .inl (.inr ⟨x,hx,rfl⟩)
  have v1 := val' _ mem
  have v2 : μ (flatGraph (fullInterpolant χ a k b c ρ (curry B) gap (h.outer hu hu1 i) (sheetSign j)) x) =
      sheetSign j • flatNormal ρ (fullInterpolant χ a k b c ρ (curry B) gap (h.outer hu hu1 i)
        (sheetSign j)) x := val _ (sheetSign_abs j) x hx
  rw [v2,map_smul,hF] at v1
  refine (congrArg β m1).symm.trans (v1.trans ?_)
  rw [mul_smul]
  exact congrArg (fun X => sheetSign j • X) m2

/-- A retained point on a bridge of a mixed attachment lies on one of its two edges. -/
theorem mixedAttachment.contact {c τ d : ℝ} {A : FiniteDoublingData c U V}
    {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap} (hm : mixedAttachment A τ d G F)
    (hl : ∀ p : Σ i, bridgeAngles (U := U) (V := V) i, startEdge (mixedBridge G F p.1) p.2 ∈ retainedSheets A τ d)
    (hr : ∀ p : Σ i, bridgeAngles (U := U) (V := V) i, endEdge (mixedBridge G F p.1) p.2 ∈ retainedSheets A τ d) :
    (∀ j, IsClosed (range (mixedBridge G F j))) ∧
    (Pairwise fun j k => Disjoint (range (mixedBridge G F j)) (range (mixedBridge G F k))) ∧
    ∀ j, ∀ X ∈ retainedSheets A τ d, X ∈ range (mixedBridge G F j) →
      (∃ φ, X = startEdge (mixedBridge G F j) φ) ∨ ∃ φ, X = endEdge (mixedBridge G F j) φ := by
  let M := bridgeFamilyMap (mixedBridge G F)
  have inj {t s : Icc (0:ℝ) 1} {p q : Σ i, bridgeAngles (U := U) (V := V) i}
      (h : M (t,p) = M (s,q)) : t = s ∧ p = q := Prod.ext_iff.mp (hm.1.injective h)
  have e := attachment_inter hl hr hm.2
  refine ⟨fun j => ?_,?_,?_⟩
  · have hc : Continuous fun p : Icc (0:ℝ) 1 × bridgeAngles j =>
        ((p.1,⟨j,p.2⟩) : Icc (0:ℝ) 1 × (Σ i, bridgeAngles (U := U) (V := V) i)) :=
      continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
    have hF : Continuous (mixedBridge G F j) := hm.1.continuous.comp hc
    exact (isCompact_range hF).isClosed
  · intro j k hjk
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have h1 := (inj (p := ⟨k,y.2⟩) (q := ⟨j,x.2⟩) (t := y.1) (s := x.1) hy).2
    exact hjk (congrArg Sigma.fst h1).symm
  · rintro j X hX ⟨⟨t,φ⟩,rfl⟩
    have hm' : M (t,⟨j,φ⟩) ∈ range (endEdge M) ∪ range (startEdge M) :=
      e ▸ (show M (t,⟨j,φ⟩) ∈ range M ∩ retainedSheets A τ d from ⟨mem_range_self _,hX⟩)
    rcases hm' with ⟨q,hq⟩|⟨q,hq⟩
    · have h1 := (inj (t := ⟨1,by simp⟩) (s := t) (p := q) (q := ⟨j,φ⟩) hq).1
      subst h1
      exact .inr ⟨φ,rfl⟩
    · have h1 := (inj (t := ⟨0,by simp⟩) (s := t) (p := q) (q := ⟨j,φ⟩) hq).1
      subst h1
      exact .inl ⟨φ,rfl⟩

end SteklovLean.Realization.Finite.BridgeScale
