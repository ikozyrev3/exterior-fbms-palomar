module

public import SteklovLean.Realization.Finite.ArticlePolygonEndpoints

@[expose] public section

/-! The open angular intervals deleted by the half-bridge cuts. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

theorem arc_const {X : Type} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    {K : Set ℝ} (hk : IsPreconnected K) {S : Set X}
    (h : ∀ u ∈ K, f u ∉ frontier S) {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (hm : f a ∈ S) : f b ∈ S := by
  have sub : f '' K ⊆ interior S ∪ interior Sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    rintro _ ⟨u,hu,rfl⟩
    exact h u hu
  have H := (hk.image f hf.continuousOn).subset_left_of_subset_union
    isOpen_interior isOpen_interior (disjoint_compl_right.mono interior_subset interior_subset)
    sub ⟨_,mem_image_of_mem f ha,(sub (mem_image_of_mem f ha)).resolve_right
      (fun e => interior_subset e hm)⟩
  exact interior_subset (H (mem_image_of_mem f hb))

theorem angularRay_interval {p : HalfCylinder (Real.artanh c)} {S : Set (HalfCylinder (Real.artanh c))}
    (ho : IsOpen S) (hm : p ∈ S) (hf : ∀ t, Real.cos t = -1 → angularRay p t ∉ S)
    {s t : ℝ} (hs : s ∈ Ioo (-Real.pi) 0) (ht : t ∈ Ioo 0 Real.pi)
    (he : ∀ u, angularRay p u ∈ frontier S ↔
      angularRay p u = angularRay p s ∨ angularRay p u = angularRay p t)
    {u : ℝ} (hu : u ∈ Icc (-Real.pi) Real.pi) :
    angularRay p u ∈ S ↔ u ∈ Ioo s t := by
  let q := angularRay p
  have hc : Continuous q :=
    continuous_const.prodMk (continuous_const.add Real.Angle.continuous_coe)
  have inj : InjOn q (Ioc (-Real.pi) Real.pi) := by
    intro a ha b hb hab
    have e : (a : Real.Angle) = (b : Real.Angle) :=
      add_left_cancel (congrArg Prod.snd hab : (p.2 : AddCircle (2*Real.pi)) + (a : AddCircle (2*Real.pi)) = (p.2 : AddCircle (2*Real.pi)) + (b : AddCircle (2*Real.pi)))
    simpa only [Real.Angle.toReal_coe_eq_self_iff.mpr ha,
      Real.Angle.toReal_coe_eq_self_iff.mpr hb] using congrArg Real.Angle.toReal e
  rcases hs with ⟨hs,hs'⟩
  rcases ht with ⟨ht,ht'⟩
  have avoid (x : ℝ) (hx : -Real.pi < x) (hx' : x ≤ Real.pi)
      (hxs : x ≠ s) (hxt : x ≠ t) : q x ∉ frontier S := by
    intro h
    rcases (he x).mp h with e|e
    · exact hxs (inj ⟨hx,hx'⟩ ⟨hs,by linarith⟩ e)
    · exact hxt (inj ⟨hx,hx'⟩ ⟨by linarith,ht'.le⟩ e)
  constructor
  · intro h
    have hne : u ≠ s ∧ u ≠ t := by
      have hn : q u ∉ frontier S := fun e => e.2 (ho.interior_eq.symm ▸ h)
      exact ⟨fun e => hn ((he u).mpr (.inl (congrArg q e))),
        fun e => hn ((he u).mpr (.inr (congrArg q e)))⟩
    rcases hu with ⟨hu,hu'⟩
    constructor
    · by_contra! hle
      have hl : u < s := lt_of_le_of_ne hle hne.1
      have hpi : q (-Real.pi) ∉ S := hf _ (by rw [Real.cos_neg,Real.cos_pi])
      have hstrict := hu.lt_of_ne (fun e => hpi (e.symm ▸ h))
      apply hpi
      apply arc_const hc (isPreconnected_Ico (a := -Real.pi) (b := s)) _
        ⟨hstrict.le,hl⟩ ⟨le_rfl,hs⟩ h
      intro x hx
      rcases hx with ⟨hx,hx'⟩
      rcases hx.eq_or_lt with rfl|hx
      · intro H
        have E : q (-Real.pi) = q Real.pi := by
          unfold q angularRay
          exact congrArg (fun z : AddCircle (2*Real.pi) => (p.1,p.2 + z)) (show ((-Real.pi : ℝ) : Real.Angle) = (Real.pi : Real.Angle) by simp)
        exact avoid Real.pi (by linarith) le_rfl (by linarith) (by linarith) (E ▸ H)
      exact avoid x hx (by linarith) (by linarith) (by linarith)
    · by_contra! hle
      apply hf _ Real.cos_pi
      apply arc_const hc (isPreconnected_Ioc (a := t) (b := Real.pi)) _
        ⟨lt_of_le_of_ne hle hne.2.symm,hu'⟩ ⟨ht',le_rfl⟩ h
      rintro x ⟨hx,hx'⟩
      exact avoid x (by linarith) hx' (by linarith) (by linarith)
  · intro h
    have h0 : q 0 = p := by simp [q,angularRay]
    apply arc_const hc isPreconnected_Ioo _ (show 0 ∈ Ioo s t from ⟨hs',ht⟩) h (h0.symm ▸ hm)
    rintro x ⟨hx,hx'⟩
    exact avoid x (by linarith) (by linarith) (by linarith) (by linarith)

def rimIntervals (h : collarAtlas A τ d r) :=
  ∀ i j, ∃ s ∈ Ioo (-Real.pi) 0, ∃ t ∈ Ioo 0 Real.pi,
    let q := angularRay (seamPole A (.inr j))
    h.source i j (collarRay (Real.sqrt τ) (sideAngle false)) = q s ∧
    h.source i j (collarRay (Real.sqrt τ) (sideAngle true)) = q t ∧
    ∀ u ∈ Icc (-Real.pi) Real.pi, q u ∈ removedRegion A τ d i (.inr j) ↔ u ∈ Ioo s t

theorem cornerIncidence.intervals {h : collarAtlas A τ d r} (he : cornerIncidence h)
    (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c) (ht : 0 < τ)
    (hr : Real.sqrt τ ≤ 1/64) (hb : sheetBands A τ d) (hs : separateShells A τ)
    (hv : ∀ i, IsClosed (verticalSheets A τ d i)) : rimIntervals h := by
  intro i j
  obtain ⟨s,h₁,t,h₂,es,et,e⟩ := he i j
  let p := seamPole A (.inr j)
  let q := angularRay p
  let D := removedRegion A τ d i (.inr j)
  have ho : IsOpen D := (isOpen_lt (centreDistance_continuous hc hc1 p)
    continuous_const).inter (hv i).isOpen_compl
  have hm : p ∈ D := removedRegion_inner ht hb i (.inr j)
    (show centreDistance p p ≤ 2*Real.sqrt τ by simp [centreDistance])
  have hf (x : ℝ) (hx : Real.cos x = -1) : q x ∉ D := fun hq =>
    (half_turn_far hn p hx).not_gt (hq.1.trans_le (by linarith))
  have H (u : ℝ) : q u ∈ frontier D ↔ q u = q s ∨ q u = q t := by
    unfold D
    rw [
      removedRegion_frontier hc hc1 ht hb hs]
    have E := Set.ext_iff.mp e (q u)
    simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff] at E
    constructor
    · exact fun hq => E.mp ⟨hq.1,rfl,le_of_lt hq.2⟩
    intro hq
    refine ⟨(E.mpr hq).1,?_⟩
    have hp := Real.sqrt_pos.mpr ht
    change centreDistance p (q u) < 16*Real.sqrt τ
    rcases hq with g|g
    · rw [g.trans es.symm]
      exact (h.source_spec i j (collarRay_mem hp (sideAngle false))).2.1.trans_lt (by linarith)
    · rw [g.trans et.symm]
      exact (h.source_spec i j (collarRay_mem hp (sideAngle true))).2.1.trans_lt (by linarith)
  exact ⟨s,h₁,t,h₂,es,et,fun _ hu => angularRay_interval ho hm hf h₁ h₂ H hu⟩

theorem genusZero_rimIntervals (b : ℕ) [NeZero b] {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ h : collarAtlas (genusZeroNativeData b d)
      (genusZeroWaist b d) d r, rimIntervals h := by
  filter_upwards [genusZero_corners b hr,genusZero_sheet_bands b,genusZero_rimIncidence b,
    genusZero_proper_cuts b,genusZero_window_height b (by norm_num : (0:ℝ) < 1/64) one_pos,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d he hb hs hp hw H hd hd1 h
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have sep := H _ le_rfl (genusZeroNativeData b d) (fun i => Fin.elim0 i)
  exact (he h).intervals hc.1 hc.2 (critical_neck_lower hd hd1) (genusZeroWaist_pos b d)
    hw.1 hb hs.1 (fun i => verticalDomain_closed hc.1 hc.2 _ _ _
      (hp.2 i _ (baseAway_closed hc.1 hc.2 _ _) sep).1)

/-- Principal angles measured from the individual poles describe the whole retained rim. -/
theorem rimIntervals.retained [IsEmpty U] {h : collarAtlas A τ d r} (he : rimIntervals h)
    (ht : 0 < τ) (i : Fin 2) :
    ∃ s t : V → ℝ, (∀ j, s j ∈ Ioo (-Real.pi) 0 ∧ t j ∈ Ioo 0 Real.pi ∧
      h.source i j (collarRay (Real.sqrt τ) (sideAngle false)) =
        angularRay (seamPole A (.inr j)) (s j) ∧
      h.source i j (collarRay (Real.sqrt τ) (sideAngle true)) =
        angularRay (seamPole A (.inr j)) (t j)) ∧
    ∀ θ : Real.Angle, boundaryCylinderPoint c θ ∈ verticalSheets A τ d i ↔
      ∀ j, (θ - (show Real.Angle from A.boundaryAngle j)).toReal ∉ Ioo (s j) (t j) := by
  choose s hs t ht' H using he i
  refine ⟨s,t,fun j => ⟨hs j,ht' j,(H j).1,(H j).2.1⟩,?_⟩
  intro θ
  have eq (j : V) : boundaryCylinderPoint c θ ∈ removedRegion A τ d i (.inr j) ↔
      (θ - (show Real.Angle from A.boundaryAngle j)).toReal ∈ Ioo (s j) (t j) := by
    let φ : Real.Angle := A.boundaryAngle j
    have e : angularRay (seamPole A (.inr j)) (θ - φ).toReal = boundaryCylinderPoint c θ :=
      Prod.ext rfl (show φ + (((θ - φ).toReal : ℝ) : Real.Angle) = θ by
        rw [Real.Angle.coe_toReal,add_comm,sub_add_cancel])
    rw [← e]
    exact (H j).2.2 _ ⟨(Real.Angle.neg_pi_lt_toReal _).le,Real.Angle.toReal_le_pi _⟩
  constructor
  · exact fun hq j hj => ((eq j).mpr hj).2 hq
  intro hn
  by_contra hq
  have far (j : U ⊕ V) : 16*Real.sqrt τ ≤
      centreDistance (seamPole A j) (boundaryCylinderPoint c θ) := by
    cases j with
    | inl k => exact isEmptyElim k
    | inr j => exact le_of_not_gt fun hj => hn j ((eq j).mp ⟨hj,hq⟩)
  exact hq ⟨fun j => le_trans (by linarith [Real.sqrt_pos.mpr ht]) (far j),
    mem_iInter.mpr fun j => Or.inl (far j)⟩

end SteklovLean.Realization.Finite.BridgeScale
