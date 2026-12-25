module

public import SteklovLean.Realization.Finite.ArticleOutsidePolar
public import SteklovLean.Realization.Finite.ArticleSeamCharts
public import SteklovLean.Realization.Finite.ArticleWideLocalization

@[expose] public section

/-! Simultaneous open half strips along all attaching arcs of one sheet. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

theorem family_open_strip {X Y B J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (f : J → X × Y → B) (hf : ∀ j, IsOpenEmbedding (f j))
    (hd : Pairwise fun j k => Disjoint (range (f j)) (range (f k))) :
    IsOpenEmbedding (fun p : X × (Σ _ : J, Y) => f p.2.1 (p.1,p.2.2)) := by
  let g : (Σ _ : J, Y × X) → B := fun p => f p.1 p.2.swap
  have hg (j : J) : IsOpenEmbedding (fun p : Y × X => g ⟨j,p⟩) :=
    (hf j).comp (Homeomorph.prodComm Y X).isOpenEmbedding
  have he : IsOpenEmbedding g := by
    refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨continuous_sigma (fun j => (hg j).continuous),?_,isOpenMap_sigma.mpr fun j => (hg j).isOpenMap⟩
    rintro ⟨j,x⟩ ⟨k,y⟩ e
    have ej : j = k := by
      by_contra ne
      exact disjoint_left.mp (hd ne) (mem_range_self x.swap) ⟨y.swap,e.symm⟩
    subst k
    exact congrArg (fun z => Sigma.mk j z) ((hg j).injective e)
  let u : X × (Σ _ : J, Y) ≃ₜ (Σ _ : J, Y × X) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  exact he.comp u.isOpenEmbedding

theorem collarAtlas.sheet_strips (a : collarAtlas A τ d r) (ht : 0 < τ) (hs : separateShells A τ)
    {s : ℝ} (ho : openOutside A τ d s) (i : Fin 2) :
    ∃ f : seamHalf × (Σ _ : V, ↥coreAngles) → (Σ k, ↥(verticalSheets A τ d k)),
      IsOpenEmbedding f ∧ (∀ p, f (seamOrigin,p) = a.sourceEdge ht hs i p) ∧
      (∀ p, (f p).1 = i) ∧
      ∀ t p, (((f (t,p)).2.val.1 : ℝ) = Real.artanh c ↔ |p.2.val| = Real.pi/2) := by
  obtain ⟨h,_,_,H⟩ := ho
  have hr := Real.sqrt_pos.mpr ht
  let F := fun j => h.outside ht hs i j ∘ bandPolar hr
  have he (j) : IsOpenEmbedding (F j) := (H i j).1.comp (bandPolar_open hr)
  have hd : Pairwise fun j k => Disjoint (range (F j)) (range (F k)) := by
    have bound (j) (p) : centreDistance (seamPole A (.inr j)) (F j p).val ≤ 16*Real.sqrt τ :=
      (h.source_spec i j (outsideBand_wide (bandPolar hr p).property)).2.2.1.trans (by linarith)
    intro j k ne
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,e⟩
    have hq := bound k q
    rw [e] at hq
    exact disjoint_left.mp (hs (show Sum.inr j ≠ (Sum.inr k : U ⊕ V) from
      fun e => ne (Sum.inr.inj e))) (bound j p) hq
  have hi := IsOpenEmbedding.sigmaMk (σ := fun k => ↥(verticalSheets A τ d k)) (i := i)
  refine ⟨_,hi.comp (family_open_strip F he hd),?_,fun _ => rfl,?_⟩
  · rintro ⟨j,b⟩
    apply congrArg (fun z => Sigma.mk i z)
    apply Subtype.ext
    change h.source i j (bandPolar hr (seamOrigin,b)).val = a.source i j (collarRay _ b)
    rw [bandPolar_zero]
    exact h.agree i j a (collarRay_mem hr b)
  rintro t ⟨j,b⟩
  exact ((H i j).2 (bandPolar hr (t,b))).symm.trans (bandPolar_axis hr t b)

def collarAtlas.seamCharts (a : collarAtlas A τ d r) (ht : 0 < τ) (hs : separateShells A τ) :=
  ∀ i : Fin 2, ∃ e : seamInterval × (Σ _ : V, ↥coreAngles) → a.sourceAssembly ht hs,
    IsOpenEmbedding e ∧
    (∀ p, e (seamNegative seamOrigin,p) = Quot.mk _ (.inl (a.sourceEdge ht hs i p))) ∧
    e ⁻¹' a.sourceRim ht hs = {p | |p.2.2.val| = Real.pi/2}

theorem collarAtlas.seamCharts_of_openOutside (a : collarAtlas A τ d r)
    (ht : 0 < τ) (hs : separateShells A τ) {s : ℝ} (ho : openOutside A τ d s) :
    a.seamCharts ht hs := by
  obtain ⟨f,hf,ef,if',bf⟩ := a.sheet_strips ht hs ho 0
  obtain ⟨g,hg,eg,ig,bg⟩ := a.sheet_strips ht hs ho 1
  let l := a.sourceEdge ht hs 0
  let m := a.sourceEdge ht hs 1
  let P := fun x : Σ k, ↥(verticalSheets A τ d k) => (x.2.val.1 : ℝ) = Real.artanh c
  let Q := fun p : Σ _ : V, ↥coreAngles => |p.2.val| = Real.pi/2
  have hl (p) : P (l p) ↔ Q p := by
    change P (a.sourceEdge ht hs 0 p) ↔ _
    rw [← ef]
    exact bf _ _
  have hm (p) : P (m p) ↔ Q p := by
    change P (a.sourceEdge ht hs 1 p) ↔ _
    rw [← eg]
    exact bg _ _
  intro i
  fin_cases i
  · have avoid (p) : m p ∉ range f := by
      rintro ⟨x,e⟩
      have h : (0 : Fin 2) = 1 := (if' x).symm.trans (congrArg Sigma.fst e)
      exact zero_ne_one h
    obtain ⟨e,he,hn,hp⟩ := sourceSeam.left_chart l m hf ef avoid
    refine ⟨e,he,fun p => (hn _ p).trans (congrArg (fun x => Quot.mk (sourceSeam l m) (.inl x)) (ef p)),?_⟩
    exact sourceSeam.rim_strip l m hl hm (f := f) bf hn hp
  · have avoid (p) : l p ∉ range g := by
      rintro ⟨x,e⟩
      have h : (1 : Fin 2) = 0 := (ig x).symm.trans (congrArg Sigma.fst e)
      exact one_ne_zero h
    obtain ⟨e,he,hn,hp⟩ := sourceSeam.right_chart l m hg eg avoid
    refine ⟨e,he,fun p => (hn _ p).trans (congrArg (fun x => Quot.mk (sourceSeam l m) (.inl x)) (eg p)),?_⟩
    exact sourceSeam.rim_strip l m hl hm (f := g) bg hn hp

def collarAtlas.imageSeams (a : collarAtlas A τ d r) (M : Set ExteriorAmbient) :=
  ∀ i : Fin 2, ∀ j : V, ∃ g : seamInterval × ↥coreAngles → ↥M, IsOpenEmbedding g ∧
    (∀ φ, (g (seamNegative seamOrigin,φ)).val = a.arc i j φ) ∧
    (∀ p, ‖(g p).val‖ = 1 ↔ |p.2.val| = Real.pi/2)

theorem collarAtlas.imageSeams_of_source (a : collarAtlas A τ d r)
    {ht : 0 < τ} {hs : separateShells A τ} {M : Set ExteriorAmbient}
    (e : a.sourceAssembly ht hs ≃ₜ ↥M)
    (el : ∀ x, (e (Quot.mk _ (.inl x))).val = verticalFamily A τ d x)
    (es : (fun x => (e x).val) ⁻¹' {Z | ‖Z‖ = 1} = a.sourceRim ht hs)
    (h : a.seamCharts ht hs) : a.imageSeams M := by
  intro i j
  obtain ⟨g,hg,h0,hr⟩ := h i
  have hi := IsOpenEmbedding.sigmaMk (σ := fun _ : V => ↥coreAngles) (i := j)
  refine ⟨_,e.isOpenEmbedding.comp (hg.comp
    ((IsOpenEmbedding.id (X := seamInterval)).prodMap hi)),?_,?_⟩
  · intro φ
    change (e (g (seamNegative seamOrigin,⟨j,φ⟩))).val = _
    rw [h0,el]
    rfl
  rintro ⟨t,φ⟩
  change g (t,⟨j,φ⟩) ∈ (fun x => (e x).val) ⁻¹' {Z | ‖Z‖ = 1} ↔ |φ.val| = Real.pi/2
  rw [es]
  exact Set.ext_iff.mp hr (t,⟨j,φ⟩)

end SteklovLean.Realization.Finite.BridgeScale
