module

public import SteklovLean.Realization.Finite.ArticleDoublingHalfNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Gluing the normals of the two sheets of a doubling with the normals of its
bridges, and the genus zero family. -/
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

/-- Local immersed extensions of both sheets at all retained points. -/
def sheetsRegular {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) : Prop :=
  ∀ i, ∀ q ∈ verticalSheets A τ d i, ∃ Φ,
    sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ ∧
      Function.Injective (fderiv ℝ Φ (cylinderLift q q))

/-- The surface `M` has a continuous unit normal which on the upper sheet is the normal of
the parametrization and on the lower sheet its negative. -/
def sheetOriented {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (M : Set ExteriorAmbient) : Prop :=
  ∃ ν, unitNormalOn M ν ∧ ∀ i, ∀ q ∈ verticalSheets A τ d i, ∀ Φ : Plane → ExteriorAmbient,
    sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ →
    ν (outerSheet c (doublingSheets τ d A i) q) =
      sheetSign i • unitCross (fderiv ℝ Φ (cylinderLift q q))

/-- A normal field on a bridge which on the contact with sheet `i` is a common sign times
`sheetSign i` times the normal of the sheet. -/
def bridgeNormal {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (P : Set ExteriorAmbient)
    (δ : ℝ) (β : ExteriorAmbient → ExteriorAmbient) : Prop :=
  |δ| = 1 ∧ unitNormalOn P β ∧ ∀ i, ∀ q ∈ verticalSheets A τ d i,
    outerSheet c (doublingSheets τ d A i) q ∈ P → ∀ Φ : Plane → ExteriorAmbient,
      sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ →
      β (outerSheet c (doublingSheets τ d A i) q) =
        (sheetSign i * δ) • unitCross (fderiv ℝ Φ (cylinderLift q q))

theorem sheet_closedEmbedding {c τ d : ℝ} {A : FiniteDoublingData c U V}
    (emb : IsClosedEmbedding (verticalFamily A τ d)) (i : Fin 2) :
    IsClosedEmbedding ((verticalSheets A τ d i).domRestrict
      (outerSheet c (doublingSheets τ d A i))) := by
  have h : IsClosedEmbedding (fun q : ↥(verticalSheets A τ d i) => verticalFamily A τ d ⟨i,q⟩) :=
    emb.comp IsClosedEmbedding.sigmaMk
  have e : (fun q : ↥(verticalSheets A τ d i) => verticalFamily A τ d ⟨i,q⟩) =
      (verticalSheets A τ d i).domRestrict (outerSheet c (doublingSheets τ d A i)) := by
    funext q
    rfl
  rw [← e]
  exact h

/-- The two sheets with opposite normals and finitely many disjoint bridges form an
oriented surface. -/
theorem doubling_glue_normal {c τ d : ℝ} {A : FiniteDoublingData c U V} {W : Type} [Finite W]
    (emb : IsClosedEmbedding (verticalFamily A τ d)) (reg : sheetsRegular A τ d)
    {P : W → Set ExteriorAmbient} (pc : ∀ j, IsClosed (P j))
    (pd : Pairwise fun j k => Disjoint (P j) (P k)) {δ : W → ℝ}
    {β : W → ExteriorAmbient → ExteriorAmbient}
    (hβ : ∀ j, bridgeNormal A τ d (P j) (δ j) (β j)) :
    sheetOriented A τ d (retainedSheets A τ d ∪ ⋃ j, P j) := by
  let sheet := fun i => outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i
  have ei := sheet_closedEmbedding emb
  have hsheet (i : Fin 2) := sheet_unitNormal (ei i).isEmbedding (reg i)
  choose νs hνs vals using hsheet
  have vs (i) (q) (hq : q ∈ verticalSheets A τ d i) (Φ : Plane → ExteriorAmbient)
      (hΦ : sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ) :
      νs i (outerSheet c (doublingSheets τ d A i) q) = unitCross (fderiv ℝ Φ (cylinderLift q q)) :=
    vals i q hq _ Φ rfl (congrArg Prod.snd (cylinderLift_coe q q)) hΦ
  have sc (i) : IsClosed (sheet i) := by
    have h := (ei i).isClosed_range
    rwa [range_domRestrict] at h
  have sd (i k) (X) (h1 : X ∈ sheet i) (h2 : X ∈ sheet k) : i = k := by
    obtain ⟨p,hp,rfl⟩ := h1
    obtain ⟨q,hq,e⟩ := h2
    have h := emb.injective (show verticalFamily A τ d ⟨k,⟨q,hq⟩⟩ =
      verticalFamily A τ d ⟨i,⟨p,hp⟩⟩ from e)
    exact (congrArg Sigma.fst h).symm
  have mixed (i) (j) (X) (h1 : X ∈ sheet i) (h2 : X ∈ P j) :
      sheetSign i • νs i X = δ j • β j X := by
    obtain ⟨q,hq,rfl⟩ := h1
    obtain ⟨Φ,hΦ,_⟩ := reg i q hq
    have dd : δ j * δ j = 1 := by nlinarith [sq_abs (δ j),(hβ j).1]
    rw [vs i q hq Φ hΦ,(hβ j).2.2 i q hq h2 Φ hΦ,smul_smul]
    congr 1
    linear_combination -sheetSign i * dd
  obtain ⟨ν,hν,val⟩ := unitNormalOn_glue (J := Fin 2 ⊕ W) (P := Sum.elim sheet P) (by
      rintro (i|j)
      · exact sc i
      · exact pc j) (Sum.elim (fun i X => sheetSign i • νs i X) (fun j X => δ j • β j X)) (by
      rintro (i|j)
      · exact (hνs i).sign (sheetSign_abs i)
      · exact (hβ j).2.1.sign (hβ j).1) (by
      rintro (i|j) (k|l) X h1 h2
      · rw [sd i k X h1 h2]
      · exact mixed i l X h1 h2
      · exact (mixed k j X h2 h1).symm
      · by_cases e : j = l
        · rw [e]
        · exact absurd h2 (Set.disjoint_left.mp (pd e) h1))
  have eq : ⋃ j, Sum.elim sheet P j = retainedSheets A τ d ∪ ⋃ j, P j := by
    rw [iUnion_sumElim]
    rfl
  refine ⟨ν,eq ▸ hν,fun i q hq Φ hΦ => ?_⟩
  rw [val (.inl i) _ ⟨q,hq,rfl⟩]
  change sheetSign i • νs i _ = _
  rw [vs i q hq Φ hΦ]

/-- A retained point of sheet `i` on a half bridge is the source of a point of the
contact arc with this sheet. -/
theorem half_contact_source {c τ d r : ℝ} {A : FiniteDoublingData c U V}
    (emb : IsClosedEmbedding (verticalFamily A τ d)) (ht : 0 < τ) (hs : separateShells A τ)
    (a : collarAtlas A τ d r) (j : V) {i : Fin 2} {q : HalfCylinder (Real.artanh c)}
    (hq : q ∈ verticalSheets A τ d i)
    (h : ∃ k φ, outerSheet c (doublingSheets τ d A i) q = a.arc k j φ) :
    ∃ φ, q = a.source i j (collarRay (Real.sqrt τ) φ) := by
  obtain ⟨k,φ,e⟩ := h
  have hr := Real.sqrt_pos.mpr ht
  have hy : collarRay (Real.sqrt τ) φ ∈ collarArc (Real.sqrt τ) := by
    rw [← collarRay_range hr]
    exact mem_range_self _
  have mem := (a.source_retained ht hs k j (collarRay_mem hr φ)).mpr hy.2
  have h1 := emb.injective (show verticalFamily A τ d ⟨i,⟨q,hq⟩⟩ =
    verticalFamily A τ d ⟨k,⟨_,mem⟩⟩ from e)
  have h2 : i = k := congrArg Sigma.fst h1
  subst h2
  exact ⟨φ,congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h1).2)⟩

/-- The regularity of the sheets and the normals of the half bridges under window bounds. -/
theorem window_half_normal {G K L : ℝ} (hg : 0 < G) (hK : 0 < K) (hL : 0 < L) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      Real.sqrt τ ≤ ε → smallWindow d τ κ A → smallWindow d τ 1 A → properCutPair τ d A →
      collarBound A τ d (1/2) → separateShells A τ → IsClosedEmbedding (verticalFamily A τ d) →
      sheetsRegular A τ d ∧
      ∀ {r : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs V), D.valid a K →
      ∀ j : V, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j) →
      (∀ X ∈ retainedSheets A τ d, X ∈ range (D.patch a j) → ∃ k φ, X = a.arc k j φ) →
      ∃ δ β, bridgeNormal A τ d (range (D.patch a j)) δ β := by
  obtain ⟨ε,κ,hε,hκ,graphs⟩ := window_collarGraphs (U := U) (V := V) (η := 1) hg one_pos
  obtain ⟨s,_,wide⟩ := window_wideAtlas (U := U) (V := V) hg
  refine ⟨ε,κ,hε,hκ,?_⟩
  filter_upwards [graphs,wide,doubling_half_normal (U := U) (V := V) hg hK,
    doubling_sheets_immersed (U := U) (V := V) hg hL,baseAway_separated (U := U) (V := V) hg]
    with d gr wd nor imm away u hu τ A hbg hbw hfw hp hh hs hw hw1 hprop hb hsep emb
  have im := imm u hu A hbg hbw hfw hp
  refine ⟨fun i q hq => im q (away u hu A hh q hq.1) i,?_⟩
  intro r a D hD j hgap con
  obtain ⟨_,H⟩ := gr u hu A hh hs hw hprop r a
  obtain ⟨δ,μ,hδ,hμ,val⟩ := nor u hu A hh hp hw1 hb hsep im (wd u hu A hh hw1 hb hsep) a D hD j hgap
    (fun i => ⟨(H i j).2.1,fun y hy => by simpa only [one_mul] using ((H i j).2.2 y hy).1⟩)
  refine ⟨δ,μ,hδ,hμ,?_⟩
  intro i q hq hX Φ hΦ
  obtain ⟨φ,rfl⟩ := half_contact_source emb (finiteDoublingWaistScale_pos u d) hsep a j hq
    (con _ (mem_iUnion.mpr ⟨i,q,hq,rfl⟩) hX)
  exact val i φ Φ hΦ

theorem bridgeFamily_contact {c τ d r : ℝ} {A : FiniteDoublingData c U V}
    (a : collarAtlas A τ d r) (ht : 0 < τ) (hs : separateShells A τ) (F : V → RectMap)
    (bemb : IsClosedEmbedding (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F))
    (ends : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (att : realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
      (fun p : Σ _ : V, ↥coreAngles => startEdge (F p.1) p.2)
      (fun p : Σ _ : V, ↥coreAngles => endEdge (F p.1) p.2)
      (bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F)) :
    (∀ j, IsClosed (range (F j))) ∧ (Pairwise fun j k => Disjoint (range (F j)) (range (F k))) ∧
      ∀ j, ∀ X ∈ retainedSheets A τ d, X ∈ range (F j) → ∃ k φ, X = a.arc k j φ := by
  let M := bridgeFamilyMap (A := fun _ : V => ↥coreAngles) F
  have inj {t s : Icc (0:ℝ) 1} {p q : Σ _ : V, ↥coreAngles} (h : M (t,p) = M (s,q)) :
      t = s ∧ p = q := Prod.ext_iff.mp (bemb.injective h)
  have e := attachment_inter
    (fun p => (congrFun (ends p.1).1 p.2).symm ▸ a.arc_retained ht hs p.1 0 p.2)
    (fun p => (congrFun (ends p.1).2 p.2).symm ▸ a.arc_retained ht hs p.1 1 p.2) att
  refine ⟨fun j => ?_,?_,?_⟩
  · have hc : Continuous fun p : coreRectangle =>
        ((p.1,⟨j,p.2⟩) : Icc (0:ℝ) 1 × (Σ _ : V, ↥coreAngles)) :=
      continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)
    have hF : Continuous (F j) := bemb.continuous.comp hc
    exact (isCompact_range hF).isClosed
  · intro j k hjk
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have h1 := (inj (p := ⟨k,y.2⟩) (q := ⟨j,x.2⟩) (t := y.1) (s := x.1) hy).2
    exact hjk (congrArg Sigma.fst h1).symm
  · rintro j X hX ⟨⟨t,φ⟩,rfl⟩
    have hm : M (t,⟨j,φ⟩) ∈ range (endEdge M) ∪ range (startEdge M) :=
      e ▸ (show M (t,⟨j,φ⟩) ∈ range M ∩ retainedSheets A τ d from ⟨mem_range_self _,hX⟩)
    rcases hm with ⟨q,hq⟩|⟨q,hq⟩
    · have h1 := (inj (t := ⟨1,by simp⟩) (s := t) (p := q) (q := ⟨j,φ⟩) hq).1
      subst h1
      exact ⟨1,φ,congrFun (ends j).2 φ⟩
    · have h1 := (inj (t := ⟨0,by simp⟩) (s := t) (p := q) (q := ⟨j,φ⟩) hq).1
      subst h1
      exact ⟨0,φ,congrFun (ends j).1 φ⟩

theorem genusZero_oriented (b : ℕ) [NeZero b] {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ {r : ℝ} (a : collarAtlas A τ d r) (D : HalfInputs (ZMod b)), D.valid a K →
      (∀ j, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j)) →
      let F := D.patch a
      IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
      (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
      realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
        (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
        (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
        (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
      sheetOriented A τ d (retainedSheets A τ d ∪ ⋃ j, range (F j)) := by
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  obtain ⟨ε,κ,hε,hκ,H⟩ := window_half_normal (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hK hl
  filter_upwards [H,hlim,genusZero_window_height b hε hκ,genusZero_window_height b one_pos one_pos,
    genusZero_proper_cuts b,genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b,
    genusZero_vertical_embedding b] with d h hbg w w1 p cb rim emb A τ r a D hD hgap F bemb ends att
  have ht : 0 < τ := genusZeroWaist_pos b d
  obtain ⟨reg,half⟩ := h _ le_rfl A hbg.le
    (by
      simp [A,genusZeroNativeData,ZMod.card]
      unfold L
      linarith [abs_nonneg (-genusZeroGamma b)])
    (by simpa [A,genusZeroNativeData] using hl.le) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    w.1 w.2.2 w1.2.2 p.2 cb rim.1 emb
  obtain ⟨cl,dis,con⟩ := bridgeFamily_contact a ht rim.1 F bemb ends att
  choose δ β hβ using fun j => half a D hD j (hgap j) (con j)
  exact doubling_glue_normal emb reg cl dis hβ

end SteklovLean.Realization.Finite.BridgeScale
