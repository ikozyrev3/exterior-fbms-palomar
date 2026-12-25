module

public import SteklovLean.Realization.Finite.ArticleMatchedRimBand

@[expose] public section

/-! Each centre cuts out a separate region. Every connected set from that centre
to the outside of its shell meets the corresponding horizontal rim. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

variable {c τ d : ℝ} {U V : Type} [Fintype U] [Fintype V]

def removedRegion (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) (j : U ⊕ V) :=
  {q | centreDistance (seamPole A j) q < 16 * Real.sqrt τ} ∩ (verticalSheets A τ d i)ᶜ

def separateShells (A : FiniteDoublingData c U V) (τ : ℝ) :=
  Pairwise fun j k => Disjoint {q | centreDistance (seamPole A j) q ≤ 16*Real.sqrt τ}
    {q | centreDistance (seamPole A k) q ≤ 16*Real.sqrt τ}

variable {A : FiniteDoublingData c U V}

theorem removedRegion_inner (ht : 0 < τ) (hb : sheetBands A τ d) (i : Fin 2) (j : U ⊕ V) :
    {q | centreDistance (seamPole A j) q ≤ 2*Real.sqrt τ} ⊆ removedRegion A τ d i j := by
  intro q hq
  change centreDistance _ _ ≤ _ at hq
  have hi : centreDistance (seamPole A j) q < 16*Real.sqrt τ := by
    linarith [Real.sqrt_pos.mpr ht]
  exact ⟨hi,fun h => (hb i j q (h.1 j) hi.le).2.1 hq
    ((mem_iInter.mp h.2 j).resolve_left hi.not_ge)⟩

theorem removedRegion_outer (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hb : sheetBands A τ d) (hs : separateShells A τ) (i : Fin 2) (j : U ⊕ V) :
    closure (removedRegion A τ d i j) ⊆
      {q | centreDistance (seamPole A j) q ≤ 15*Real.sqrt τ} := by
  apply closure_minimal _ (isClosed_le (centreDistance_continuous hc hc1 _) continuous_const)
  intro q hq
  have hu : centreDistance (seamPole A j) q < 16*Real.sqrt τ := hq.1
  have hr := Real.sqrt_pos.mpr ht
  have hk (k) (hne : j ≠ k) : 16*Real.sqrt τ < centreDistance (seamPole A k) q :=
    lt_of_not_ge fun h => disjoint_left.mp (hs hne) hu.le h
  change centreDistance _ _ ≤ _
  apply le_of_not_gt
  intro h
  have hl : Real.sqrt τ ≤ centreDistance (seamPole A j) q := by linarith
  apply hq.2
  constructor
  · intro k
    by_cases e : j = k
    · exact e ▸ hl
    · linarith [hk k e]
  · apply mem_iInter.mpr
    intro k
    by_cases e : j = k
    · subst k
      exact Or.inr ((hb i j q hl hu.le).2.2 h.le)
    · exact Or.inl (hk k e).le

theorem removedRegion_frontier (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hb : sheetBands A τ d) (hs : separateShells A τ) (i : Fin 2) (j : U ⊕ V) :
    frontier (removedRegion A τ d i j) = frontier (verticalSheets A τ d i) ∩
      {q | centreDistance (seamPole A j) q < 16*Real.sqrt τ} := by
  let B := {q | centreDistance (seamPole A j) q < 16 * Real.sqrt τ}
  let S := verticalSheets A τ d i
  have ho : IsOpen B := isOpen_lt (centreDistance_continuous hc hc1 _) continuous_const
  rw [← frontier_compl S]
  ext q
  constructor
  · intro h
    have hu : centreDistance (seamPole A j) q ≤ 15*Real.sqrt τ :=
      removedRegion_outer hc hc1 ht hb hs i j h.1
    have hq : q ∈ B := by
      change centreDistance _ _ < _
      linarith [Real.sqrt_pos.mpr ht]
    rcases frontier_inter_subset B Sᶜ h with h'|h'
    · exact False.elim (h'.1.2 (ho.interior_eq.symm ▸ hq))
    · exact ⟨h'.2,hq⟩
  · rintro ⟨h,hq⟩
    exact ⟨(ho.inter_closure (t := Sᶜ)) ⟨hq,h.1⟩,
      fun hi => h.2 (interior_mono inter_subset_right hi)⟩

theorem connected_crosses {X : Type} [TopologicalSpace X] {K S : Set X}
    (hk : IsPreconnected K) (hp : (K ∩ S).Nonempty) (hq : (K ∩ Sᶜ).Nonempty) :
    (K ∩ frontier S).Nonempty := by
  by_contra h
  have hsub : K ⊆ interior S ∪ interior Sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx he => h ⟨x,hx,he⟩
  obtain ⟨p,hp,hs⟩ := hp
  obtain ⟨q,hq,ht⟩ := hq
  have H := hk.subset_left_of_subset_union isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) hsub
    ⟨p,hp,(hsub hp).resolve_right (fun e => interior_subset e hs)⟩
  exact ht (interior_subset (H hq))

def rimCrossing (A : FiniteDoublingData c U V) (τ d : ℝ) : Prop :=
  ∀ (i : Fin 2) (j : U ⊕ V) (K : Set (HalfCylinder (Real.artanh c))), IsPreconnected K →
    seamPole A j ∈ K → (∃ y ∈ K, 16*Real.sqrt τ ≤ centreDistance (seamPole A j) y) →
    ∃ q ∈ K, q ∈ frontier (verticalSheets A τ d i) ∧
      2*Real.sqrt τ < centreDistance (seamPole A j) q ∧
      centreDistance (seamPole A j) q ≤ 15*Real.sqrt τ ∧
      onHorizontalLevel A (Real.sqrt τ) j (outerSheet c (doublingSheets τ d A i) q)

theorem rimCrossing_of_bands (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ)
    (hb : sheetBands A τ d) (hs : separateShells A τ)
    (hf : horizontalFrontier A τ d) : rimCrossing A τ d := by
  rintro i j K hK hp ⟨y,hy,he⟩
  have hm : seamPole A j ∈ removedRegion A τ d i j :=
    removedRegion_inner ht hb i j (by simp [centreDistance,Real.sqrt_nonneg])
  obtain ⟨q,hq,h⟩ := connected_crosses hK ⟨_,hp,hm⟩ ⟨y,hy,fun h => he.not_gt h.1⟩
  rw [removedRegion_frontier hc hc1 ht hb hs] at h
  obtain ⟨k,hl,hu,hv⟩ := hf i q h.1
  have e : j = k := by
    by_contra hn
    exact disjoint_left.mp (hs hn) (show centreDistance (seamPole A j) q ≤ 16*Real.sqrt τ from le_of_lt h.2)
      (show centreDistance (seamPole A k) q ≤ 16*Real.sqrt τ by linarith [Real.sqrt_pos.mpr ht])
  subst k
  exact ⟨q,hq,h.1,hl,hu,hv⟩


def angularRay (p : HalfCylinder (Real.artanh c)) (t : ℝ) : HalfCylinder (Real.artanh c) :=
  (p.1,p.2+(t : AddCircle (2*Real.pi)))

theorem half_turn_far (hn : 1/4 ≤ neckScale c) (p : HalfCylinder (Real.artanh c))
    {t : ℝ} (ht : Real.cos t = -1) :
    1/4 ≤ centreDistance p (angularRay p t) := by
  unfold centreDistance
  apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
  rw [ambient_chord_identity,chord_sq_cos]
  have hr : 1/4 ≤ annulusRadius c p.1 :=
    hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _))
  have e : ((angularRay p t).2 - p.2 : Real.Angle) = (t : Real.Angle) :=
    add_sub_cancel_left (p.2 : Real.Angle) _
  rw [e,Real.Angle.cos_coe,ht]
  change (1/4:ℝ)^2 ≤ (annulusRadius c p.1 - annulusRadius c p.1)^2 +
    annulusRadius c p.1 * annulusRadius c p.1 * (2-2*(-1)) + _
  nlinarith [sq_nonneg (neckScale c * (((angularRay p t).1 : ℝ)-p.1))]

def rimAtAngle (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) (j : U ⊕ V) (t : ℝ) :=
  let q := angularRay (seamPole A j) t
  q ∈ frontier (verticalSheets A τ d i) ∧
    2*Real.sqrt τ < centreDistance (seamPole A j) q ∧
    centreDistance (seamPole A j) q ≤ 15*Real.sqrt τ ∧
    onHorizontalLevel A (Real.sqrt τ) j (outerSheet c (doublingSheets τ d A i) q)

theorem rimCrossing.arc (h : rimCrossing A τ d) (hn : 1/4 ≤ neckScale c)
    (hr : Real.sqrt τ ≤ 1/64) (i : Fin 2) (j : U ⊕ V) {t : ℝ} (ht : Real.cos t = -1) :
    ∃ s ∈ uIcc 0 t, s ≠ 0 ∧ s ≠ t ∧ rimAtAngle A τ d i j s := by
  let p := seamPole A j
  have hc : Continuous (angularRay p) :=
    continuous_const.prodMk (continuous_const.add Real.Angle.continuous_coe)
  have he : angularRay p 0 = p := by
    unfold angularRay
    simp
  have hf := half_turn_far hn p ht
  have hu : 16*Real.sqrt τ ≤ 1/4 := by linarith
  obtain ⟨q,⟨s,hs,rfl⟩,hq,hl,hb,hv⟩ := h i j _ (isPreconnected_uIcc.image _ hc.continuousOn)
    ⟨0,left_mem_uIcc,he⟩ ⟨_,⟨t,right_mem_uIcc,rfl⟩,hu.trans hf⟩
  refine ⟨s,hs,?_,?_,hq,hl,hb,hv⟩
  · rintro rfl
    rw [he] at hl
    change 2*Real.sqrt τ < centreDistance p p at hl
    simp [centreDistance] at hl
    linarith [Real.sqrt_nonneg τ]
  · rintro rfl
    change centreDistance p (angularRay p s) ≤ _ at hb
    linarith

theorem rimCrossing.two_points (h : rimCrossing A τ d) (hn : 1/4 ≤ neckScale c)
    (hr : Real.sqrt τ ≤ 1/64) (i : Fin 2) (j : U ⊕ V) :
    ∃ s ∈ Ioo (-Real.pi) 0, ∃ t ∈ Ioo 0 Real.pi,
      angularRay (seamPole A j) s ≠ angularRay (seamPole A j) t ∧
      rimAtAngle A τ d i j s ∧ rimAtAngle A τ d i j t := by
  obtain ⟨s,hs,hs0,hsπ,hs'⟩ := h.arc hn hr i j
    (show Real.cos (-Real.pi) = -1 by rw [Real.cos_neg,Real.cos_pi])
  obtain ⟨t,ht,ht0,htπ,ht'⟩ := h.arc hn hr i j Real.cos_pi
  rw [uIcc_of_ge (neg_nonpos.mpr Real.pi_pos.le)] at hs
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have hs1 := lt_of_le_of_ne hs.1 hsπ.symm
  have hs2 := lt_of_le_of_ne hs.2 hs0
  have ht1 := lt_of_le_of_ne ht.1 ht0.symm
  have ht2 := lt_of_le_of_ne ht.2 htπ
  refine ⟨s,⟨hs1,hs2⟩,t,⟨ht1,ht2⟩,?_,hs',ht'⟩
  intro e
  have he : (s : Real.Angle) = (t : Real.Angle) :=
    add_left_cancel (a := (seamPole A j).2) (congrArg Prod.snd e)
  have hh := congrArg Real.Angle.sin he
  rw [Real.Angle.sin_coe,Real.Angle.sin_coe] at hh
  have hl := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hs2) (show -s < Real.pi by linarith)
  rw [Real.sin_neg] at hl
  linarith [Real.sin_pos_of_pos_of_lt_pi ht1 ht2]

def rimIncidence (A : FiniteDoublingData c U V) (τ d : ℝ) :=
  separateShells A τ ∧ rimCrossing A τ d ∧
    ∀ i j, ∃ s ∈ Ioo (-Real.pi) 0, ∃ t ∈ Ioo 0 Real.pi,
      angularRay (seamPole A j) s ≠ angularRay (seamPole A j) t ∧
      rimAtAngle A τ d i j s ∧ rimAtAngle A τ d i j t

theorem rimIncidence_of_gap {ε : ℝ} (hd : 0 < d) (hd1 : d < 1/2)
    {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    (hg : seamGap A ε) (he : ε ≤ 1) (ht : 0 < τ) (hr : Real.sqrt τ ≤ ε/256)
    (hb : sheetBands A τ d) (hf : horizontalFrontier A τ d) : rimIncidence A τ d := by
  have hs : separateShells A τ := gap_ambient_disjoint hd hd1 hg
    (show 8*(16*Real.sqrt τ) < ε by linarith [Real.sqrt_pos.mpr ht])
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have H := rimCrossing_of_bands hc.1 hc.2 ht hb hs hf
  exact ⟨hs,H,H.two_points (critical_neck_lower hd hd1) (by linarith)⟩

theorem matched_rimIncidence (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        rimIncidence A τ d := by
  obtain ⟨ε,he,he1,E⟩ := matched_seam_gap γ b
  obtain ⟨r,L,rfl,_,_,H⟩ := matched_proper_cuts_weights γ b
  filter_upwards [E,H,matched_sheet_bands γ b,matched_horizontalFrontier γ b,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b))
      (show 0 < ε/256 by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d e h hb hf hs hd hd1 F hF
  obtain ⟨z,hz,heq,_,_,hv,_⟩ := h F hF
  obtain ⟨w,hw,_,hband⟩ := hb F hF
  obtain ⟨u,hu,_,hfront⟩ := hf F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have eu : u = z := Subtype.ext (hu.trans hz.symm)
  subst w u
  exact ⟨z,hz,heq,rimIncidence_of_gap hd hd1 (e F hF z hz).1 he1
    (finiteDoublingWaistScale_pos _ _) (hs _ hv) hband hfront⟩

theorem genusZero_rimIncidence (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, rimIncidence (genusZeroNativeData b d) (genusZeroWaist b d) d := by
  obtain ⟨ε,he,he1,E⟩ := genusZero_seam_gap b
  filter_upwards [E,genusZero_sheet_bands b,genusZero_horizontalFrontier b,
    waist_eventually_small (genusZeroGamma_pos b) (show 0 < ε/256 by positivity),
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d e hb hf hs hd hd1
  exact rimIncidence_of_gap hd hd1 e.1 he1 (genusZeroWaist_pos _ _) (hs _ le_rfl) hb hf

end SteklovLean.Realization.Finite.BridgeScale
