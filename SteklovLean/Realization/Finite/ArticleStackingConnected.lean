module

public import SteklovLean.Realization.Finite.ArticleBridgeAssembly
public import SteklovLean.Realization.Finite.ArticleFilledSheetCuts
public import SteklovLean.Realization.Finite.ArticleSheetCuts
public import SteklovLean.Realization.Finite.ArticleStackingCollarGraph
public import SteklovLean.Realization.Finite.ArticleStackingSphereSlice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Connectedness of the constructed stacking surface, for any number of sheets. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds

private abbrev Plane := ℝ × ℝ

/-- The complementary closed cut test. -/
def halfCutInner (ρ : ℝ) (X : ExteriorAmbient) : Prop :=
  (2 * (‖X‖^2-1))^2 + (4 * X.ofLp 1)^2 ≤ (4*ρ * ‖X + sphereChartXAxis‖^2)^2

theorem halfCutInner_iff {ρ : ℝ} {X : ExteriorAmbient} (h : X + sphereChartXAxis ≠ 0) :
    halfCutInner ρ X ↔ (sphereChartInverse X).ofLp 0 ^ 2 +
      (sphereChartInverse X).ofLp 1 ^ 2 ≤ (4*ρ)^2 := by
  rw [halfCutInner,sphereChartInverse_axis_coord,sphereChartInverse_first_transverse_coord]
  have hp := norm_pos_iff.mpr h
  field_simp
  constructor <;> intro H <;> linarith

theorem halfCutInner_of_not {ρ : ℝ} {X : ExteriorAmbient} (h : ¬ halfCutTest ρ X) :
    halfCutInner ρ X := (not_le.mp h).le

/-- The removed part of a cut sheet consists of disjoint closed regions, one at
each mark, which meet the retained part exactly in the collar arcs. -/
theorem stackCut_arcs {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {o s : (i : ℕ) → Fin (n i) → ℝ} {ell k : ℕ} {ρ : ℝ} {f : stackCylinder → ℝ}
    (hρ : 0 < ρ) (cont : ContinuousOn (outerSheet (4/5) f) (stackBase a ell ρ k))
    (sep : ∀ j l : stackMarks ell n k, l ≠ j → 33*ρ ≤ centreDistance (stackCentre a l)
      (stackCentre a j))
    (ext : ∀ x ∈ stackBase a ell ρ k, 1 ≤ ‖outerSheet (4/5) f x‖)
    (band : ∀ x ∈ stackBase a ell ρ k, ∀ j : stackMarks ell n k,
      centreDistance (stackCentre a j) x ≤ 16*ρ →
      stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) + sphereChartXAxis ≠ 0 ∧
      (centreDistance (stackCentre a j) x ≤ 2*ρ →
        ¬ stackCutTest a o s ρ j (outerSheet (4/5) f x)) ∧
      (159/10*ρ ≤ centreDistance (stackCentre a j) x →
        stackCutTest a o s ρ j (outerSheet (4/5) f x)))
    {g : stackMarks ell n k → Plane → stackCylinder} {h : stackMarks ell n k → Plane → ℝ}
    (graph : ∀ j : stackMarks ell n k,
      stackSheetGraph (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2) ρ f
        (stackBase a ell ρ k) (g j) (h j))
    (inj : ∀ j : stackMarks ell n k, ∀ x ∈ stackBase a ell ρ k, ∀ y ∈ stackBase a ell ρ k,
      centreDistance (stackCentre a j) x ≤ 16*ρ → centreDistance (stackCentre a j) y ≤ 16*ρ →
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) =
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f y) → x = y) :
    ∃ D : stackMarks ell n k → Set stackCylinder, (∀ j, IsClosed (D j)) ∧
      (Pairwise fun j l => Disjoint (D j) (D l)) ∧
      stackCut a o s ell ρ k f ∪ ⋃ j, D j = univ ∧
      (∀ j, D j ⊆ {x | centreDistance (stackCentre a j) x ≤ 16*ρ}) ∧
      ∀ j, stackCut a o s ell ρ k f ∩ D j = g j '' collarArc ρ := by
  let B := stackBase a ell ρ k
  let S := stackCut a o s ell ρ k f
  let dist' := fun j : stackMarks ell n k => centreDistance (stackCentre a j)
  have dc (j) : Continuous (dist' j) :=
    centreDistance_continuous (by norm_num : (0:ℝ)<4/5) (by norm_num) (stackCentre a j)
  let I := fun j : stackMarks ell n k => {x ∈ B | dist' j x ≤ 16*ρ ∧
    halfCutInner ρ (stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
      (outerSheet (4/5) f x))}
  let D := fun j => {x | dist' j x ≤ 2*ρ} ∪ I j
  have Icl (j) : IsClosed (I j) := by
    let g := B.domRestrict (outerSheet (4/5) f)
    have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp cont
    let Q : Set B := {x | dist' j x.val ≤ 16*ρ} ∩ g ⁻¹' {Z | halfCutInner ρ
      (stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2) Z)}
    have hQ : IsClosed Q := by
      apply IsClosed.inter
      · exact isClosed_le ((dc j).comp continuous_subtype_val) continuous_const
      apply IsClosed.preimage hg
      unfold halfCutInner stackCutFrame
      apply isClosed_le <;> fun_prop
    have e : I j = Subtype.val '' Q := by
      ext x
      constructor
      · intro h
        exact ⟨⟨x,h.1⟩,h.2,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.property,hx⟩
    rw [e]
    exact (stackBase_closed a ρ).isClosedMap_subtype_val _ hQ
  have near (j) : D j ⊆ {x | dist' j x ≤ 16*ρ} := by
    rintro x (hx|hx)
    · change dist' j x ≤ 2*ρ at hx
      change dist' j x ≤ 16*ρ
      linarith
    · exact hx.2.1
  refine ⟨D,fun j => (isClosed_le (dc j) continuous_const).union (Icl j),?_,?_,near,?_⟩
  · intro j l hjl
    change Disjoint (D j) (D l)
    rw [disjoint_left]
    intro x hx hy
    have h1 : dist' j x ≤ 16*ρ := near j hx
    have h2 : dist' l x ≤ 16*ρ := near l hy
    let P := fun q : stackCylinder => annulusCylinderPosition (4/5) q
    have h3 := dist_triangle (P (stackCentre a j)) (P x) (P (stackCentre a l))
    rw [dist_comm (P x)] at h3
    have h4 := sep l j hjl
    change 33*ρ ≤ dist (P (stackCentre a j)) (P (stackCentre a l)) at h4
    change dist (P (stackCentre a j)) (P x) ≤ _ at h1
    change dist (P (stackCentre a l)) (P x) ≤ _ at h2
    linarith
  · have hf : S ∪ ⋃ j, D j = univ := by
      apply eq_univ_of_forall
      intro x
      by_contra h
      rw [mem_union,not_or] at h
      obtain ⟨hS,hD⟩ := h
      have hD' (j) : x ∉ D j := fun e => hD (mem_iUnion.mpr ⟨j,e⟩)
      have far (j) : 2*ρ < dist' j x := not_le.mp fun e => hD' j (Or.inl e)
      have hB : x ∈ B := fun j => by
        have := far j
        change ρ ≤ dist' j x
        linarith
      apply hS
      refine ⟨hB,mem_iInter.mpr fun j => ?_⟩
      rcases le_or_gt (16*ρ) (dist' j x) with e|e
      · exact Or.inl e
      · right
        by_contra e'
        exact hD' j (Or.inr ⟨hB,e.le,halfCutInner_of_not e'⟩)
    exact hf
  intro j
  have G := graph j
  let g := g j
  have eq : S ∩ D j = g '' collarArc ρ := by
    ext x
    constructor
    · rintro ⟨hS,hD⟩
      have hB : x ∈ B := hS.1
      have hn : dist' j x ≤ 16*ρ := near j hD
      obtain ⟨hne,hin,hout⟩ := band x hB j hn
      have hin' : ¬ dist' j x ≤ 2*ρ := by
        intro h2
        rcases mem_iInter.mp hS.2 j with e|e
        · change 16*ρ ≤ dist' j x at e
          linarith
        · exact hin h2 e
      have hI := (hD.resolve_left hin').2.2
      have hO : halfCutTest ρ (stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2)
          (s j.1.val.val j.2) (outerSheet (4/5) f x)) := by
        rcases mem_iInter.mp hS.2 j with e|e
        · exact hout (by
            change 16*ρ ≤ centreDistance (stackCentre a j) x at e
            linarith)
        · exact e
      let y := stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x)
      have e1 := (halfCutInner_iff hne).mp hI
      have e2 := (halfCutTest_iff hne).mp hO
      change y.1^2 + y.2^2 ≤ (4*ρ)^2 at e1
      change (4*ρ)^2 ≤ y.1^2 + y.2^2 at e2
      have y0 : 0 ≤ y.1 := by
        change 0 ≤ (sphereChartInverse (stackCutFrame _ _ _ (outerSheet (4/5) f x))).ofLp 0
        rw [sphereChartInverse_axis_coord,stackCutFrame_norm]
        have := ext x hB
        exact mul_nonneg (by positivity) (by nlinarith)
      have hy : y ∈ collarArc ρ := by
        refine ⟨y0,?_⟩
        change Real.sqrt (y.1^2 + y.2^2) = 4*ρ
        rw [le_antisymm e1 e2,Real.sqrt_sq (by positivity)]
      have hy' := collarArc_subset hρ.le hy
      refine ⟨y,hy,(inj j x hB (g y) (G.base y hy').1 hn ?_ ?_).symm⟩
      · have := (G.base y hy').2
        change centreDistance (stackCentre a j) (g y) ≤ 15*ρ at this
        linarith
      · exact (G.horizontal y hy').symm
    · rintro ⟨y,hy,rfl⟩
      have hy' := collarArc_subset hρ.le hy
      obtain ⟨hB,hn⟩ := G.base y hy'
      change centreDistance (stackCentre a j) (g y) ≤ 15*ρ at hn
      have hn' : centreDistance (stackCentre a j) (g y) ≤ 16*ρ := by linarith
      have hsq : y.1^2 + y.2^2 = (4*ρ)^2 := by
        have h1 := hy.2
        rw [← h1,physicalRadiusFlatDisplacement_sq]
      refine ⟨G.cut_mem hρ (fun l hl => by linarith [sep j l hl]) hy' hsq.ge,
        Or.inr ⟨hB,hn',?_⟩⟩
      have e := G.horizontal y hy'
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      change (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 0 = y.1 at e1
      change (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 1 = y.2 at e2
      rw [halfCutInner_iff (band _ hB j hn').1,e1,e2]
      exact hsq.le
  exact eq

/-- A closed base region cut along one collar arc at each mark is path connected. -/
theorem stackCut_connected {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {o s : (i : ℕ) → Fin (n i) → ℝ} {ell k : ℕ} {ρ : ℝ} {f : stackCylinder → ℝ}
    (hρ : 0 < ρ) (cont : ContinuousOn (outerSheet (4/5) f) (stackBase a ell ρ k))
    (sep : ∀ j l : stackMarks ell n k, l ≠ j → 33*ρ ≤ centreDistance (stackCentre a l)
      (stackCentre a j))
    (ext : ∀ x ∈ stackBase a ell ρ k, 1 ≤ ‖outerSheet (4/5) f x‖)
    (band : ∀ x ∈ stackBase a ell ρ k, ∀ j : stackMarks ell n k,
      centreDistance (stackCentre a j) x ≤ 16*ρ →
      stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) + sphereChartXAxis ≠ 0 ∧
      (centreDistance (stackCentre a j) x ≤ 2*ρ →
        ¬ stackCutTest a o s ρ j (outerSheet (4/5) f x)) ∧
      (159/10*ρ ≤ centreDistance (stackCentre a j) x →
        stackCutTest a o s ρ j (outerSheet (4/5) f x)))
    (graph : ∀ j : stackMarks ell n k, ∃ (g : Plane → stackCylinder) (h : Plane → ℝ),
      stackSheetGraph (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2) ρ f
        (stackBase a ell ρ k) g h)
    (inj : ∀ j : stackMarks ell n k, ∀ x ∈ stackBase a ell ρ k, ∀ y ∈ stackBase a ell ρ k,
      centreDistance (stackCentre a j) x ≤ 16*ρ → centreDistance (stackCentre a j) y ≤ 16*ρ →
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) =
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f y) → x = y) :
    IsPathConnected (stackCut a o s ell ρ k f) := by
  let T := Real.artanh (4/5)
  let _ : PathConnectedSpace (AddCircle (2*Real.pi)) :=
    Function.Surjective.pathConnectedSpace (f := fun x : ℝ => (x : Real.Angle))
      (fun φ => ⟨Real.Angle.toReal φ,Real.Angle.coe_toReal φ⟩) Real.Angle.continuous_coe
  let _ : PathConnectedSpace (Ici T) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ici T).isPathConnected ⟨T,mem_Ici.mpr le_rfl⟩)
  let _ : PathConnectedSpace stackCylinder :=
    inferInstanceAs (PathConnectedSpace (Ici T × AddCircle (2*Real.pi)))
  let _ : PathConnectedSpace coreAngles := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by constructor <;> linarith [Real.pi_pos]⟩)
  choose g h G using graph
  obtain ⟨D,hD,dis,cov,_,arc⟩ := stackCut_arcs hρ cont sep ext band G inj
  refine pathConnected_after_finite_cuts D (stackCut_closed a o s ρ f cont) hD dis
    (cov ▸ isPathConnected_univ) fun j => ?_
  rw [arc,← collarRay_range hρ,← range_comp]
  exact isPathConnected_range ((G j).continuous_base.comp_continuous
    (by unfold collarRay ray; fun_prop) (collarRay_mem hρ))

/-- With its end filled by a point, a cut sheet is contractible and locally path
connected. -/
theorem stackCut_filled {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {o s : (i : ℕ) → Fin (n i) → ℝ} {ell k : ℕ} {ρ : ℝ} {f : stackCylinder → ℝ}
    (hρ : 0 < ρ) (cont : ContinuousOn (outerSheet (4/5) f) (stackBase a ell ρ k))
    (sep : ∀ j l : stackMarks ell n k, l ≠ j → 33*ρ ≤ centreDistance (stackCentre a l)
      (stackCentre a j))
    (ext : ∀ x ∈ stackBase a ell ρ k, 1 ≤ ‖outerSheet (4/5) f x‖)
    (band : ∀ x ∈ stackBase a ell ρ k, ∀ j : stackMarks ell n k,
      centreDistance (stackCentre a j) x ≤ 16*ρ →
      stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) + sphereChartXAxis ≠ 0 ∧
      (centreDistance (stackCentre a j) x ≤ 2*ρ →
        ¬ stackCutTest a o s ρ j (outerSheet (4/5) f x)) ∧
      (159/10*ρ ≤ centreDistance (stackCentre a j) x →
        stackCutTest a o s ρ j (outerSheet (4/5) f x)))
    (graph : ∀ j : stackMarks ell n k, ∃ (g : Plane → stackCylinder) (h : Plane → ℝ),
      stackSheetGraph (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2) ρ f
        (stackBase a ell ρ k) g h)
    (inj : ∀ j : stackMarks ell n k, ∀ x ∈ stackBase a ell ρ k, ∀ y ∈ stackBase a ell ρ k,
      centreDistance (stackCentre a j) x ≤ 16*ρ → centreDistance (stackCentre a j) y ≤ 16*ρ →
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) =
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f y) → x = y) :
    letI := cylinderFilledTopology (Real.artanh (4/5))
    sheetPatch ↥(filledCut (stackCut a o s ell ρ k f)) := by
  let := cylinderFilledTopology (Real.artanh (4/5))
  choose g h G using graph
  obtain ⟨D,hD,dis,cov,near,arc⟩ := stackCut_arcs hρ cont sep ext band G inj
  let S := stackCut a o s ell ρ k f
  have cS : IsClosed S := stackCut_closed a o s ρ f cont
  have cover (x) (hx : x ∉ S) : ∃ j, x ∈ D j :=
    mem_iUnion.mp ((cov.symm.subset (mem_univ x)).resolve_left hx)
  let U := fun j => Sᶜ ∩ D j
  have same {j l x} (h1 : x ∈ D j) (h2 : x ∈ D l) : l = j := by
    by_contra hne
    exact disjoint_left.mp (dis hne) h2 h1
  have open_ (j) : IsOpen (U j) := by
    have e : U j = (S ∪ ⋃ l : {l // l ≠ j}, D l)ᶜ := by
      ext x
      constructor
      · rintro ⟨h1,h2⟩ (h3|h3)
        · exact h1 h3
        · obtain ⟨⟨l,hl⟩,h3⟩ := mem_iUnion.mp h3
          exact hl (same h2 h3)
      · intro hx
        rw [mem_compl_iff,mem_union,not_or] at hx
        obtain ⟨l,hl⟩ := cover x hx.1
        have : l = j := by
          by_contra hne
          exact hx.2 (mem_iUnion.mpr ⟨⟨l,hne⟩,hl⟩)
        exact ⟨hx.1,this ▸ hl⟩
    rw [e]
    exact (cS.union (isClosed_iUnion_of_finite fun l : {l // l ≠ j} => hD l.val)).isOpen_compl
  apply filledCut_contractible U (stackCut_cocompact a o s hρ f) ?_ open_
  · intro j l hne
    exact (dis hne).mono inter_subset_right inter_subset_right
  · intro j
    refine ⟨g j ∘ collarRay ρ,?_,?_⟩
    · apply ((G j).continuous_base.comp_continuous
        (by unfold collarRay ray; fun_prop) (collarRay_mem hρ)).isClosedEmbedding
      intro x y e
      have e' : g j (collarRay ρ x) = g j (collarRay ρ y) := e
      have hx := (G j).horizontal _ (collarRay_mem hρ x)
      have hy := (G j).horizontal _ (collarRay_mem hρ y)
      rw [e'] at hx
      exact collarRay_injective hρ (hx.symm.trans hy)
    rw [range_comp,collarRay_range hρ,← arc]
    apply Subset.antisymm
    · intro x hx
      refine ⟨?_,fun hi => (interior_subset hi).1 hx.1⟩
      obtain ⟨y,hy,rfl⟩ := (arc j).subset hx
      have hy' := collarArc_subset hρ.le hy
      have hc := ((G j).continuous_base y hy').mono
        (show {z ∈ halfAnnulus ρ | physicalRadiusFlatDisplacement z < 4*ρ} ⊆ halfAnnulus ρ from
          fun _ hz => hz.1)
      refine closure_mono ?_ (hc.mem_closure_image (collarArc_approach hρ hy))
      rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
      obtain ⟨hB,hn⟩ := (G j).base z hz
      change centreDistance (stackCentre a j) (g j z) ≤ 15*ρ at hn
      have hn' : centreDistance (stackCentre a j) (g j z) ≤ 16*ρ := by linarith
      have out : g j z ∉ S := by
        intro hS
        rcases mem_iInter.mp hS.2 j with e|e
        · change 16*ρ ≤ centreDistance (stackCentre a j) (g j z) at e
          linarith
        · have e2 := (halfCutTest_iff (band _ hB j hn').1).mp e
          have e' := (G j).horizontal z hz
          have h1 := congrArg Prod.fst e'
          have h2 := congrArg Prod.snd e'
          change (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 0 = z.1 at h1
          change (sphereChartInverse (stackCutFrame _ _ _ _)).ofLp 1 = z.2 at h2
          rw [h1,h2,← physicalRadiusFlatDisplacement_sq,
            sq_le_sq₀ (by positivity) (physicalRadiusFlatDisplacement_nonneg _)] at e2
          linarith
      obtain ⟨l,hl⟩ := cover _ out
      have : l = j := by
        by_contra hne
        have h1 : centreDistance (stackCentre a l) (g j z) ≤ 16*ρ := near l hl
        have h3 := dist_triangle (annulusCylinderPosition (4/5) (stackCentre a l))
          (annulusCylinderPosition (4/5) (g j z)) (annulusCylinderPosition (4/5) (stackCentre a j))
        rw [dist_comm (annulusCylinderPosition (4/5) (g j z))] at h3
        have h4 := sep j l hne
        change 33*ρ ≤ dist _ _ at h4
        change dist _ _ ≤ _ at h1
        change dist _ _ ≤ _ at hn'
        linarith
      exact ⟨out,this ▸ hl⟩
    · intro x hx
      have hx1 : x ∈ D j := (hD j).closure_subset_iff.mpr inter_subset_right hx.1
      have hx2 : x ∉ U j := by
        have := hx.2
        rwa [(open_ j).interior_eq] at this
      exact ⟨by by_contra h; exact hx2 ⟨h,hx1⟩,hx1⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := cover x hx
      exact mem_iUnion.mpr ⟨j,hx,hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hj.1

/-- Both statements about a cut sheet. -/
theorem stackCut_sheet {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {o s : (i : ℕ) → Fin (n i) → ℝ} {ell k : ℕ} {ρ : ℝ} {f : stackCylinder → ℝ}
    (hρ : 0 < ρ) (cont : ContinuousOn (outerSheet (4/5) f) (stackBase a ell ρ k))
    (sep : ∀ j l : stackMarks ell n k, l ≠ j → 33*ρ ≤ centreDistance (stackCentre a l)
      (stackCentre a j))
    (ext : ∀ x ∈ stackBase a ell ρ k, 1 ≤ ‖outerSheet (4/5) f x‖)
    (band : ∀ x ∈ stackBase a ell ρ k, ∀ j : stackMarks ell n k,
      centreDistance (stackCentre a j) x ≤ 16*ρ →
      stackCutFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) + sphereChartXAxis ≠ 0 ∧
      (centreDistance (stackCentre a j) x ≤ 2*ρ →
        ¬ stackCutTest a o s ρ j (outerSheet (4/5) f x)) ∧
      (159/10*ρ ≤ centreDistance (stackCentre a j) x →
        stackCutTest a o s ρ j (outerSheet (4/5) f x)))
    (graph : ∀ j : stackMarks ell n k, ∃ (g : Plane → stackCylinder) (h : Plane → ℝ),
      stackSheetGraph (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2) ρ f
        (stackBase a ell ρ k) g h)
    (inj : ∀ j : stackMarks ell n k, ∀ x ∈ stackBase a ell ρ k, ∀ y ∈ stackBase a ell ρ k,
      centreDistance (stackCentre a j) x ≤ 16*ρ → centreDistance (stackCentre a j) y ≤ 16*ρ →
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f x) =
      stackCollarCoord (a j.1.val.val j.2) (o j.1.val.val j.2) (s j.1.val.val j.2)
        (outerSheet (4/5) f y) → x = y) :
    IsPathConnected (stackCut a o s ell ρ k f) ∧
      letI := cylinderFilledTopology (Real.artanh (4/5))
      sheetPatch ↥(filledCut (stackCut a o s ell ρ k f)) :=
  ⟨stackCut_connected hρ cont sep ext band graph inj,
    stackCut_filled hρ cont sep ext band graph inj⟩

/-- Every cut sheet of the physical stacking is path connected, and contractible
after its end is filled in. -/
theorem stack_sheets_connected (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N M), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (M+2), IsPathConnected (stackCut a o p (M+2) ρ k (u k)) ∧
        IsPathConnected (outerSheet (4/5) (u k) '' stackCut a o p (M+2) ρ k (u k))  ∧
        letI := cylinderFilledTopology (Real.artanh (4/5))
        sheetPatch ↥(filledCut (stackCut a o p (M+2) ρ k (u k))) := by
  obtain ⟨δ,κ₁,hδ,hκ₁,band⟩ := stack_cut_band
  obtain ⟨κ₂,hκ₂,graphs⟩ := stack_adjacent_graphs N M (C := C) hq hq1 hd
  obtain ⟨κ₃,r,hκ₃,hr,atlas⟩ := stack_collar_atlas N M hd
  let κ := min κ₁ (min κ₂ κ₃)
  have hκ : 0 < κ := by unfold κ; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [graphs,atlas,stack_shell_regular N M,stackFactor_small N M hκ,
    stack_middle_slope N M hd hκ,stack_physical_embeddings N M,stack_physical_exterior N M,
    self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (by positivity : 0 < d/3),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 12 C + 1)),
    hrt.eventually_lt_const hδ,hrt.eventually_lt_const (by positivity : 0 < d/200),
    hrt.eventually_lt_const (by positivity : 0 < min r (1/2)/400)]
    with τ G atl reg small slope emb ext ht ht1 hτd hlog hρδ hρd hρr
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ k hk
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < δ at hρδ
  change ρ < d/200 at hρd
  change ρ < min r (1/2)/400 at hρr
  have hl : max 12 C + 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hl12 : 12 < |Real.log τ| := by linarith [le_max_left 12 C]
  have hzs : ‖z.2.2‖ < |Real.log τ| := by linarith [le_max_right 12 C]
  have κρ {x : ℝ} (hx : κ ≤ x) : κ*ρ ≤ x*ρ := mul_le_mul_of_nonneg_right hx pos.le
  have k1 := κρ (min_le_left κ₁ (min κ₂ κ₃))
  have k2 := κρ ((min_le_right κ₁ (min κ₂ κ₃)).trans (min_le_left _ _))
  have k3 := κρ ((min_le_right κ₁ (min κ₂ κ₃)).trans (min_le_right _ _))
  let B := stackBase a (M+2) ρ k
  have hb (j : stackMarks (M+2) (stackingHeightSourceCount N) k) :
      |o j.1.val.val j.2| ≤ κ*ρ ∧ |p j.1.val.val j.2| ≤ κ*ρ :=
    ⟨(stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data _
      ⟨j.1.property.1,j.1.val.isLt⟩ j.2).1.trans small,
     (slope w q z hq hq1 hzs sep data _ ⟨j.1.property.1,j.1.val.isLt⟩ j.2).2⟩
  have cont : ContinuousOn (outerSheet (4/5) (u k)) B := by
    have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
      (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    have keep : B ⊆ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
      intro x hx
      have sub := stackBase_retained a ht ht1 hl12 hx
      exact ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((emb w q z hq hq1 hzs data).1 k hk B keep (stackBase_closed a ρ)).1.continuous
  have patch (j : stackMarks (M+2) (stackingHeightSourceCount N) k) (x) (hx : x ∈ B)
      (hn : centreDistance (stackCentre a j) x ≤ 16*ρ) :
      x ∈ stackCollarPatch a (M+2) ρ k r (a j.1.val.val j.2) := by
    have h1 := collarLift_le_distance stack_neck (a j.1.val.val j.2) x
    change _ ≤ 24*centreDistance (stackCentre a j) x at h1
    have h2 : ‖collarLift (a j.1.val.val j.2) x‖ < min r (1/2) := by linarith
    refine ⟨⟨hx,?_⟩,(lt_min_iff.mp h2).1,hn⟩
    have h3 := (norm_fst_le (collarLift (a j.1.val.val j.2) x)).trans_lt (lt_min_iff.mp h2).2
    change |(x.1 : ℝ) - Real.artanh (4/5)| < 1/2 at h3
    linarith [(abs_lt.mp h3).2]
  have both : IsPathConnected (stackCut a o p (M+2) ρ k (u k)) ∧
      letI := cylinderFilledTopology (Real.artanh (4/5))
      sheetPatch ↥(filledCut (stackCut a o p (M+2) ρ k (u k))) := by
    refine stackCut_sheet pos cont ?_ (fun x hx => (ext w q z hq hq1 hzs data k hk x hx).1)
      ?_ ?_ ?_
    · intro j l hlj
      have := stack_marks_separated sep l j hlj
      change 4/15*d ≤ centreDistance (stackCentre a l) (stackCentre a j) at this
      linarith
    · intro x hx j hn
      exact band pos hρδ.le ((hb j).1.trans k1) ((hb j).2.trans k1) (a j.1.val.val j.2) x _
        (reg w q z hq hq1 hzs data k hk x hx _ hn).1 hn
    · rintro ⟨⟨⟨i,hi⟩,hi0,hik⟩,j⟩
      obtain ⟨g₁,g₂,h₁,h₂,G₁,G₂,_⟩ := G w z hz sep data i ⟨hi0,hi⟩ j (o i j) (p i j)
        ((hb ⟨⟨⟨i,hi⟩,hi0,hik⟩,j⟩).1.trans k2) ((hb ⟨⟨⟨i,hi⟩,hi0,hik⟩,j⟩).2.trans k2)
      dsimp only at hi0 hik
      obtain ⟨k1',_⟩ := Finset.mem_Icc.mp hk
      rcases hik with e|e
      · obtain rfl : k = i+1 := by omega
        exact ⟨g₂,h₂,G₂⟩
      · subst e
        exact ⟨g₁,h₁,G₁⟩
    · intro j x hx y hy hnx hny e
      have h1 := ((atl w q z hq hq1 hzs sep data k hk j _ _ ((hb j).1.trans k3)
        ((hb j).2.trans k3)).1 x (patch j x hx hnx) y (patch j y hy hny)).1
      change collarMetric x y ≤ 4*‖stackCollarCoord _ _ _ _ - stackCollarCoord _ _ _ _‖ at h1
      have h2 : collarMetric x y ≤ 0 := by
        refine h1.trans_eq ?_
        rw [← e,sub_self,norm_zero,mul_zero]
      exact (dist_le_zero.mp ((collar_dist x y).trans h2)).symm
  exact ⟨both.1,both.1.image' (cont.mono fun x hx => hx.1),both.2⟩

theorem StackHalfBridge.patch_connected (D : StackHalfBridge) {ρ : ℝ} (θ : Real.Angle) (b p : ℝ)
    (h : D.valid ρ) : IsPathConnected (D.patch ρ θ b p) := by
  let _ : PathConnectedSpace coreAngles := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by constructor <;> linarith [Real.pi_pos]⟩)
  let _ : PathConnectedSpace (Icc (0:ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected ⟨0,by simp⟩)
  exact (isPathConnected_range h.2.2.2.continuous).image (stackFrame θ b p).continuous

/-- Path connected cut sheets joined by one or more bridges across each interface. -/
theorem stackSurface_connected {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {o p : (i : ℕ) → Fin (n i) → ℝ} {M : ℕ} {ρ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (n i) → StackHalfBridge} (hρ : 0 < ρ)
    (sheet : ∀ k ∈ Finset.Icc 1 (M+2),
      IsPathConnected (outerSheet (4/5) (u k) '' stackCut a o p (M+2) ρ k (u k)))
    (mark : ∀ i ∈ Finset.Ioo 0 (M+2), Nonempty (Fin (n i)))
    (bridge : ∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ ∧ ∀ side,
      (D i j).corner ρ (a i j) (o i j) (p i j) side (-1) ∈
        stackBoundaryCurve (u i) '' retainedAngles (stackCut a o p (M+2) ρ i (u i)) ∧
      (D i j).corner ρ (a i j) (o i j) (p i j) side 1 ∈
        stackBoundaryCurve (u (i+1)) ''
          retainedAngles (stackCut a o p (M+2) ρ (i+1) (u (i+1)))) :
    IsPathConnected (stackSurface a o p (M+2) ρ u D) := by
  let ι := Σ i : Finset.Ioo 0 (M+2), Fin (n i)
  let R : ι → RectMap := fun x t => stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)
    ((D x.1 x.2).rectangle ρ t)
  let S : Fin (M+2) → Set ExteriorAmbient := fun k =>
    outerSheet (4/5) (u (k.val+1)) '' stackCut a o p (M+2) ρ (k.val+1) (u (k.val+1))
  have hR (x : ι) : range (R x) = (D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) :=
    range_comp _ _
  have hit (x : ι) : ((S ⟨x.1.val-1,by have := Finset.mem_Ioo.mp x.1.property; omega⟩) ∩
      range (R x)).Nonempty ∧ ((S ⟨x.1.val,(Finset.mem_Ioo.mp x.1.property).2⟩) ∩
      range (R x)).Nonempty := by
    obtain ⟨⟨i,hi⟩,j⟩ := x
    obtain ⟨i0,i1⟩ := Finset.mem_Ioo.mp hi
    obtain ⟨t,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by omega⟩
    obtain ⟨⟨φ,hφ,e1⟩,⟨ψ,hψ,e2⟩⟩ := (bridge _ hi j).2 true
    obtain ⟨f1,f2⟩ := (D (t+1) j).edge_ends (a (t+1) j) (o (t+1) j) (p (t+1) j) true hρ
    constructor
    · exact ⟨_,⟨_,hφ,rfl⟩,_,f1.trans e1.symm⟩
    · exact ⟨_,⟨_,hψ,rfl⟩,_,f2.trans e2.symm⟩
  have main := assembly_pathConnected (A := fun _ : ι => ↥coreAngles) R (n := M+1) S
    (fun k => sheet _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
    (fun x => by
      rw [hR]
      exact (D x.1 x.2).patch_connected _ _ _ (bridge _ x.1.property x.2).1)
    (fun x => ⟨_,(hit x).1⟩)
    (fun i => by
      have hi : i.val+1 ∈ Finset.Ioo 0 (M+2) := Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
      obtain ⟨j⟩ := mark _ hi
      exact ⟨⟨⟨i.val+1,hi⟩,j⟩,hit ⟨⟨i.val+1,hi⟩,j⟩⟩)
  have eq : stackSurface a o p (M+2) ρ u D = (⋃ k, S k) ∪ ⋃ x, range (R x) := by
    unfold stackSurface
    congr 1
    · ext X
      constructor
      · intro hX
        obtain ⟨⟨k,hk⟩,hX⟩ := mem_iUnion.mp hX
        have := Finset.mem_Icc.mp hk
        obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
        exact mem_iUnion.mpr ⟨⟨l,by omega⟩,hX⟩
      · intro hX
        obtain ⟨k,hX⟩ := mem_iUnion.mp hX
        exact mem_iUnion.mpr ⟨⟨k.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,hX⟩
    · ext X
      constructor
      · intro hX
        obtain ⟨i,hX⟩ := mem_iUnion.mp hX
        obtain ⟨j,hX⟩ := mem_iUnion.mp hX
        exact mem_iUnion.mpr ⟨⟨i,j⟩,hR ⟨i,j⟩ ▸ hX⟩
      · intro hX
        obtain ⟨⟨i,j⟩,hX⟩ := mem_iUnion.mp hX
        rw [hR] at hX
        exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hX⟩⟩
  rw [eq]
  exact main

/-- The physical stacking surface is path connected for every number of sheets,
for all half bridges that are valid and end on the adjacent rims. -/
theorem stack_physical_connected (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N M), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ ∧ ∀ side,
          (D i j).corner ρ (a i j) (o i j) (p i j) side (-1) ∈
            stackBoundaryCurve (u i) '' retainedAngles (stackCut a o p (M+2) ρ i (u i)) ∧
          (D i j).corner ρ (a i j) (o i j) (p i j) side 1 ∈
            stackBoundaryCurve (u (i+1)) ''
              retainedAngles (stackCut a o p (M+2) ρ (i+1) (u (i+1)))) →
        IsPathConnected (stackSurface a o p (M+2) ρ u D) := by
  filter_upwards [stack_sheets_connected N M (C := C) hq hq1 hd,self_mem_nhdsWithin] with τ S ht
  intro w z hz sep data α a u o p ρ D hD
  refine stackSurface_connected (Real.sqrt_pos.mpr ht)
    (fun k hk => (S w z hz sep data k hk).2.1) ?_ hD
  intro i hi
  obtain ⟨t,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by have := Finset.mem_Ioo.mp hi; omega⟩
  exact ⟨(⟨0,Nat.succ_pos _⟩ : Fin (N t+1))⟩

theorem stackSurface_eq_cutSheetUnion {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle)
    (o p : (i : ℕ) → Fin (n i) → ℝ) (ell : ℕ) (ρ : ℝ) (u : ℕ → stackCylinder → ℝ)
    (D : (i : ℕ) → Fin (n i) → StackHalfBridge) :
    stackSurface a o p ell ρ u D = cutSheetUnion (c := 4/5) (fun k : Fin ell => u (k.val+1))
      (fun k : Fin ell => stackCut a o p ell ρ (k.val+1) (u (k.val+1)))
      (fun x : Σ i : Finset.Ioo 0 ell, Fin (n i) =>
        (D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)) := by
  unfold stackSurface cutSheetUnion
  congr 1
  · ext X
    constructor
    · intro hX
      obtain ⟨⟨k,hk⟩,hX⟩ := mem_iUnion.mp hX
      have := Finset.mem_Icc.mp hk
      obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
      exact mem_iUnion.mpr ⟨⟨l,by omega⟩,hX⟩
    · intro hX
      obtain ⟨k,hX⟩ := mem_iUnion.mp hX
      exact mem_iUnion.mpr ⟨⟨k.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,hX⟩
  · ext X
    constructor
    · intro hX
      obtain ⟨i,hX⟩ := mem_iUnion.mp hX
      obtain ⟨j,hX⟩ := mem_iUnion.mp hX
      exact mem_iUnion.mpr ⟨⟨i,j⟩,hX⟩
    · intro hX
      obtain ⟨⟨i,j⟩,hX⟩ := mem_iUnion.mp hX
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hX⟩⟩

end SteklovLean.Realization.Finite.BridgeScale
