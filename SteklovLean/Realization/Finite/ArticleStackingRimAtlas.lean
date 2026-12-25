module

public import SteklovLean.Realization.Finite.ArticleHalfSpaceAtlas
public import SteklovLean.Realization.Finite.ArticleOutsideFamily
public import SteklovLean.Realization.Finite.ArticleStackingOutside
public import SteklovLean.Realization.Finite.ArticleStackingSource

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The stacking surface is a topological surface with boundary, and its
boundary is the contact set with the unit sphere. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds

private abbrev Plane := ℝ × ℝ

section
variable {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ)
  (ell : ℕ) (ρ : ℝ) (u : ℕ → stackCylinder → ℝ)

/-- Disjoint union of the cut sheets. -/
abbrev stackSheetSource := Σ k : Finset.Icc 1 ell, ↥(stackCut a o p ell ρ k (u k))

/-- The sheet at the lower (`false`) or upper (`true`) end of a strip. -/
def endSheet {ell : ℕ} (x : stackBridges N ell) (b : Bool) : Finset.Icc 1 ell :=
  ⟨x.1.val+b.toNat,by
    have := Finset.mem_Ioo.mp x.1.property
    cases b <;> simp <;> omega⟩

/-- The mark of this sheet where the strip is attached. -/
def endMark {ell : ℕ} (x : stackBridges N ell) (b : Bool) : stackMarks ell N (endSheet x b) :=
  ⟨⟨⟨x.1.val,(Finset.mem_Ioo.mp x.1.property).2⟩,(Finset.mem_Ioo.mp x.1.property).1,by
    cases b <;> simp [endSheet]⟩,x.2⟩

variable {a o p ell ρ u}

theorem marks_apart
    (loc : ∀ k ∈ Finset.Icc 1 ell, stackCutLocal a o p ell k ρ (u k))
    {k k' : Finset.Icc 1 ell} (hk : k = k') (J : stackMarks ell N k) (J' : stackMarks ell N k')
    (hne : (⟨J.1.val.val,J.2⟩ : Σ i, Fin (N i)) ≠ ⟨J'.1.val.val,J'.2⟩) :
    33*ρ ≤ centreDistance (stackCentre a J) (stackCentre a J') := by
  subst hk
  exact (loc k k.property).sep J' J fun e => hne (by rw [e])

/-- Pairwise disjoint open half strips at all attaching arcs. -/
theorem stack_end_strips (hρ : 0 < ρ)
    (loc : ∀ k ∈ Finset.Icc 1 ell, stackCutLocal a o p ell k ρ (u k)) :
    ∃ S : stackBridges N ell → Bool → seamHalf × ↥coreAngles → stackSheetSource a o p ell ρ u,
      (∀ x b, IsOpenEmbedding (S x b)) ∧ (∀ x b t, (S x b t).1 = endSheet x b) ∧
      (∀ x b y c, (x,b) ≠ (y,c) → Disjoint (range (S x b)) (range (S y c))) ∧
      (∀ x b φ, ∀ q : ↥(stackCut a o p ell ρ (endSheet x b) (u (endSheet x b))),
        centreDistance (stackCentre a (endMark x b)) q.val ≤ 16*ρ →
        markCoord a o p (u (endSheet x b)) (endMark x b) q.val = collarRay ρ φ →
        S x b (seamOrigin,φ) = ⟨endSheet x b,q⟩) ∧
      ∀ x b t φ, (((S x b (t,φ)).2.val.1 : ℝ) = Real.artanh (4/5) ↔ |φ.val| = Real.pi/2) := by
  choose G hG eG dG bG using fun (x : stackBridges N ell) (b : Bool) =>
    (loc (endSheet x b) (endSheet x b).property).outside hρ (endMark x b)
  refine ⟨fun x b t => ⟨endSheet x b,G x b (bandPolar hρ t)⟩,?_,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro x b
    exact (IsOpenEmbedding.sigmaMk
      (σ := fun k : Finset.Icc 1 ell => ↥(stackCut a o p ell ρ k (u k)))
      (i := endSheet x b)).comp ((hG x b).comp (bandPolar_open hρ))
  · intro x b y c hne
    rw [disjoint_left]
    rintro _ ⟨t,rfl⟩ ⟨t',e⟩
    have e1 : endSheet y c = endSheet x b := congrArg Sigma.fst e
    have e2 : (G y c (bandPolar hρ t')).val = (G x b (bandPolar hρ t)).val :=
      congrArg (fun z : stackSheetSource a o p ell ρ u => z.2.val) e
    have hxy : x ≠ y := by
      rintro rfl
      apply hne
      have h3 : x.1.val+c.toNat = x.1.val+b.toNat := congrArg Subtype.val e1
      have h4 : c.toNat = b.toNat := by omega
      rw [show c = b by revert h4; cases b <;> cases c <;> simp]
    have h3 := marks_apart loc e1 (endMark y c) (endMark x b) (by
      intro h
      apply hxy
      rcases x with ⟨⟨i,hi⟩,j⟩
      rcases y with ⟨⟨i',hi'⟩,j'⟩
      change (⟨i',j'⟩ : Σ i, Fin (N i)) = ⟨i,j⟩ at h
      obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
      rw [eq_of_heq h])
    have h4 := dG y c (bandPolar hρ t')
    have h5 := dG x b (bandPolar hρ t)
    rw [e2] at h4
    let P := fun q : stackCylinder => annulusCylinderPosition (4/5) q
    have h6 := dist_triangle (P (stackCentre a (endMark y c))) (P (G x b (bandPolar hρ t)).val)
      (P (stackCentre a (endMark x b)))
    rw [dist_comm (P (G x b (bandPolar hρ t)).val)] at h6
    change 33*ρ ≤ dist (P (stackCentre a (endMark y c))) (P (stackCentre a (endMark x b))) at h3
    change dist (P (stackCentre a (endMark y c))) (P (G x b (bandPolar hρ t)).val) ≤ _ at h4
    change dist (P (stackCentre a (endMark x b))) (P (G x b (bandPolar hρ t)).val) ≤ _ at h5
    linarith
  · intro x b φ q hq e
    have h1 := eG x b (bandPolar hρ (seamOrigin,φ))
    rw [bandPolar_zero,← e] at h1
    refine congrArg (Sigma.mk (endSheet x b)) (Subtype.ext ?_)
    exact (loc _ (endSheet x b).property).inj (endMark x b)
      (G x b (bandPolar hρ (seamOrigin,φ))).property.1 q.property.1
      (by linarith [dG x b (bandPolar hρ (seamOrigin,φ))]) hq h1
  · intro x b t φ
    exact (bG x b (bandPolar hρ (t,φ))).symm.trans (bandPolar_axis hρ t φ)

end

theorem StackHalfBridge.map_exterior (D : StackHalfBridge) {ρ : ℝ} (θ : Real.Angle) (b p : ℝ)
    (h : D.valid ρ) (hρ : 4*ρ < 1) : rectangleExterior (D.map ρ θ b p) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := h
  have ext : rectangleExterior (D.rectangle ρ) :=
    extendedRectangle_exterior c1 c2 c3 c4 c5 d1 d2 d3 d4 hρ D.B D.gap D.outer
  intro t
  unfold StackHalfBridge.map
  rw [LinearIsometryEquiv.norm_map]
  exact ext t

/-- The stacking surface has half-space charts whose edges are its contact
points with the sphere. -/
theorem stackSurface_rimAtlas {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
    {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (hρ : 0 < ρ) (hρ1 : 4*ρ < 1)
    (loc : ∀ k ∈ Finset.Icc 1 ell, stackCutLocal a o p ell k ρ (u k))
    (emb : ∀ k ∈ Finset.Icc 1 ell, IsClosedEmbedding
      (fun x : ↥(stackCut a o p ell ρ k (u k)) => outerSheet (4/5) (u k) x.val))
    (sdisj : ∀ k ∈ Finset.Icc 1 ell, ∀ l ∈ Finset.Icc 1 ell, k ≠ l →
      Disjoint (outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k))
        (outerSheet (4/5) (u l) '' stackCut a o p ell ρ l (u l)))
    (valid : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (disj : Pairwise fun x y : stackBridges N ell =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (contact : ∀ i ∈ Finset.Ioo 0 ell, ∀ j,
      let P := (D i j).patch ρ (a i j) (o i j) (p i j)
      let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)
      P ∩ sheet i = range ((D i j).arc ρ (a i j) (o i j) (p i j) (-1)) ∧
      P ∩ sheet (i+1) = range ((D i j).arc ρ (a i j) (o i j) (p i j) 1) ∧
      ∀ k ∈ Finset.Icc 1 ell, k ≠ i → k ≠ i+1 → Disjoint P (sheet k))
    (graph : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a ell ρ i) g₁
        ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a ell ρ (i+1)) g₂
        ((D i j).outer 1)) :
    hasRimAtlas (fun x : ↥(stackSurface a o p ell ρ u D) => ‖x.val‖ = 1) := by
  let F := stackStrips a o p ell ρ D
  let X := stackSheetSource a o p ell ρ u
  let A := Σ _ : stackBridges N ell, ↥coreAngles
  let Φ : X → ExteriorAmbient := fun x => outerSheet (4/5) (u x.1) x.2.val
  have hΦ : IsClosedEmbedding Φ := by
    refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨continuous_sigma fun k => (emb k k.property).continuous,?_,?_⟩
    · rintro ⟨k,x⟩ ⟨l,y⟩ e
      have hkl : k = l := by
        by_contra h
        exact disjoint_left.mp (sdisj k k.property l l.property fun h' => h (Subtype.ext h'))
          ⟨x.val,x.property,rfl⟩ ⟨y.val,y.property,e.symm⟩
      subst hkl
      exact congrArg (Sigma.mk k) ((emb k k.property).injective e)
    · intro C hC
      have eq : Φ '' C = ⋃ k : Finset.Icc 1 ell,
          (fun x : ↥(stackCut a o p ell ρ k (u k)) => outerSheet (4/5) (u k) x.val) ''
            ((fun x : ↥(stackCut a o p ell ρ k (u k)) => (⟨k,x⟩ : X)) ⁻¹' C) := by
        ext Y
        constructor
        · rintro ⟨⟨k,x⟩,hx,rfl⟩
          exact mem_iUnion.mpr ⟨k,x,hx,rfl⟩
        · intro h
          obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp h
          exact ⟨⟨k,x⟩,hx,rfl⟩
      rw [eq]
      exact isClosed_iUnion_of_finite fun k =>
        (emb k k.property).isClosedMap _ (hC.preimage continuous_sigmaMk)
  have rΦ : range Φ = stackSheets a o p ell ρ u := by
    ext Y
    constructor
    · rintro ⟨⟨k,x⟩,rfl⟩
      exact mem_iUnion.mpr ⟨k,x.val,x.property,rfl⟩
    · intro h
      obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp h
      exact ⟨⟨k,⟨x,hx⟩⟩,rfl⟩
  obtain ⟨S,oS,sS,dS,zS,bS⟩ := stack_end_strips hρ loc
  let l : A → X := fun t => S t.1 false (seamOrigin,t.2)
  let r : A → X := fun t => S t.1 true (seamOrigin,t.2)
  have ray2 (φ : ↥coreAngles) : (4*ρ)^2 ≤ (collarRay ρ φ).1^2 + (collarRay ρ φ).2^2 := by
    refine le_of_eq ?_
    simp only [collarRay,ray]
    linear_combination -(4*ρ)^2 * Real.cos_sq_add_sin_sq φ.val
  -- the arcs of a strip are the origins of the half strips
  have arcs (x : stackBridges N ell) (φ : ↥coreAngles) :
      Φ (l ⟨x,φ⟩) = startEdge (F x) φ ∧ Φ (r ⟨x,φ⟩) = endEdge (F x) φ := by
    rcases x with ⟨⟨i,hi⟩,j⟩
    let x : stackBridges N ell := ⟨⟨i,hi⟩,j⟩
    obtain ⟨g₁,g₂,G₁,G₂⟩ := graph i hi j
    obtain ⟨e0,e1⟩ := (D i j).map_ends hρ (a i j) (o i j) (p i j)
    have hy := collarRay_mem hρ φ
    have L₁ := loc _ (endSheet x false).property
    have L₂ := loc _ (endSheet x true).property
    have n₁ : centreDistance (stackCentre a (endMark x false)) (g₁ (collarRay ρ φ)) ≤ 16*ρ := by
      have := (G₁.base _ hy).2
      change centreDistance (boundaryCylinderPoint (4/5) (a i j)) _ ≤ _
      linarith
    have n₂ : centreDistance (stackCentre a (endMark x true)) (g₂ (collarRay ρ φ)) ≤ 16*ρ := by
      have := (G₂.base _ hy).2
      change centreDistance (boundaryCylinderPoint (4/5) (a i j)) _ ≤ _
      linarith
    have c₁ : markCoord a o p (u (endSheet x false)) (endMark x false) (g₁ (collarRay ρ φ)) =
        collarRay ρ φ := G₁.horizontal _ hy
    have c₂ : markCoord a o p (u (endSheet x true)) (endMark x true) (g₂ (collarRay ρ φ)) =
        collarRay ρ φ := G₂.horizontal _ hy
    have m₁ := L₁.mem hρ (endMark x false) (G₁.base _ hy).1 n₁ (by rw [c₁]; exact ray2 φ)
    have m₂ := L₂.mem hρ (endMark x true) (G₂.base _ hy).1 n₂ (by rw [c₂]; exact ray2 φ)
    constructor
    · change Φ (S x false (seamOrigin,φ)) = startEdge ((D i j).map ρ (a i j) (o i j) (p i j)) φ
      rw [zS x false φ ⟨_,m₁⟩ n₁ c₁,e0]
      exact (G₁.graph _ hy).symm
    · change Φ (S x true (seamOrigin,φ)) = endEdge ((D i j).map ρ (a i j) (o i j) (p i j)) φ
      rw [zS x true φ ⟨_,m₂⟩ n₂ c₂,e1]
      exact (G₂.graph _ hy).symm
  have closedS : IsClosed (stackSheets a o p ell ρ u) := rΦ ▸ hΦ.isClosed_range
  obtain ⟨union,_⟩ := stackSurface_attach (u := u) (D := D) hρ closedS valid disj contact
  have eF (x : stackBridges N ell) : IsClosedEmbedding (F x) :=
    (D x.1 x.2).map_embedding _ _ _ (valid x.1 x.1.property x.2)
  have dF : Pairwise fun x y => Disjoint (range (F x)) (range (F y)) := by
    intro x y hxy
    change Disjoint (range ((D x.1 x.2).map _ _ _ _)) (range ((D y.1 y.2).map _ _ _ _))
    rw [StackHalfBridge.map_range,StackHalfBridge.map_range]
    exact disj hxy
  have xF (x : stackBridges N ell) : rectangleExterior (F x) :=
    (D x.1 x.2).map_exterior _ _ _ (valid x.1 x.1.property x.2) hρ1
  have meet : range (bridgeFamilyMap F) ∩ stackSheets a o p ell ρ u =
      range (endEdge (bridgeFamilyMap F)) ∪ range (startEdge (bridgeFamilyMap F)) := by
    have hi := stackStrips_meet (u := u) (D := D) hρ contact
    rw [bridgeFamily_range]
    ext Y
    rw [iUnion_inter]
    constructor
    · intro hY
      obtain ⟨x,hY⟩ := mem_iUnion.mp hY
      rw [hi x] at hY
      rcases hY with ⟨φ,rfl⟩|⟨φ,rfl⟩
      · exact Or.inl ⟨⟨x,φ⟩,rfl⟩
      · exact Or.inr ⟨⟨x,φ⟩,rfl⟩
    · rintro (⟨⟨x,φ⟩,rfl⟩|⟨⟨x,φ⟩,rfl⟩)
      · exact mem_iUnion.mpr ⟨x,by rw [hi]; exact Or.inl ⟨φ,rfl⟩⟩
      · exact mem_iUnion.mpr ⟨x,by rw [hi]; exact Or.inr ⟨φ,rfl⟩⟩
  obtain ⟨e,el,er⟩ := source_attachment l r hΦ rΦ (bridgeFamily_embedding F eF dF)
    (bridgeFamily_range F) (fun t => (arcs t.1 t.2).1) (fun t => (arcs t.1 t.2).2) meet
  rw [union]
  let P := fun x : ↥(stackSheets a o p ell ρ u ∪ ⋃ x, range (F x)) => ‖x.val‖ = 1
  have hΦ1 (x : X) : ‖Φ x‖ = 1 ↔ (x.2.val.1 : ℝ) = Real.artanh (4/5) :=
    ((loc x.1 x.1.property).ext _ x.2.property.1).2
  have Pl (x : X) : P (e (Quot.mk _ (.inl x))) ↔ (x.2.val.1 : ℝ) = Real.artanh (4/5) := by
    change ‖(e (Quot.mk _ (.inl x))).val‖ = 1 ↔ _
    rw [el]
    exact hΦ1 x
  have Pr (t : Icc (0:ℝ) 1) (y : A) : P (e (Quot.mk _ (.inr (t,y)))) ↔ |y.2.val| = Real.pi/2 := by
    change ‖(e (Quot.mk _ (.inr (t,y)))).val‖ = 1 ↔ _
    rw [er]
    exact (xF y.1 (t,y.2)).2
  -- half strips of all lower, or all upper, ends together
  let f (b : Bool) : seamHalf × A → X := fun t => S t.2.1 b (t.1,t.2.2)
  have of (b : Bool) : IsOpenEmbedding (f b) :=
    family_open_strip (fun x => S x b) (fun x => oS x b)
      fun x y hxy => dS x b y b fun h => hxy (congrArg Prod.fst h)
  have seam (b : Bool) (c : Bool) (hbc : b ≠ c) (y : A) : S y.1 c (seamOrigin,y.2) ∉ range (f b) := by
    rintro ⟨t,h⟩
    exact disjoint_left.mp (dS t.2.1 b y.1 c fun h => hbc (congrArg Prod.snd h))
      ⟨_,rfl⟩ ⟨_,h.symm⟩
  have chart (b : Bool) (k : seamHalf → Icc (0:ℝ) 1) (g : seamInterval × A → Quot (sourceSeam l r))
      (hg : IsOpenEmbedding g) (hn : ∀ t y, g (seamNegative t,y) = Quot.mk _ (.inl (f b (t,y))))
      (hp : ∀ t y, g (seamPositive t,y) = Quot.mk _ (.inr (k t,y))) (y : A) :
      rimChartAt P (e (Quot.mk _ (.inl (S y.1 b (seamOrigin,y.2))))) := by
    have eq : e (Quot.mk _ (.inl (S y.1 b (seamOrigin,y.2)))) =
        e (g (seamNegative seamOrigin,⟨y.1,y.2⟩)) := congrArg e (hn seamOrigin y).symm
    rw [eq]
    have hi := IsOpenEmbedding.sigmaMk (σ := fun _ : stackBridges N ell => ↥coreAngles) (i := y.1)
    have hc := e.isOpenEmbedding.comp (hg.comp
      ((IsOpenEmbedding.id (X := seamInterval)).prodMap hi))
    refine (strip_rimChartAt (isOpen_Ioo.isOpenEmbedding_subtypeVal (s := Ioo (-1:ℝ) 1))
      (seamNegative seamOrigin,y.2)).push hc fun z => ?_
    obtain ⟨⟨t,φ⟩|⟨t,φ⟩,rfl⟩ := (seam_halves ↥coreAngles).surjective z
    · change |φ.val| = Real.pi/2 ↔ P (e (g (seamNegative t,⟨y.1,φ⟩)))
      rw [hn,Pl]
      exact (bS y.1 b t φ).symm
    · change |φ.val| = Real.pi/2 ↔ P (e (g (seamPositive t,⟨y.1,φ⟩)))
      rw [hp,Pr]
  apply hasRimAtlas_of_cover
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  rcases sourceSeam.cover l r z with ⟨q,hq,rfl⟩|⟨t,ht,y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
  · rcases q with ⟨k,q⟩
    have Lk := loc k k.property
    -- points at radius `4ρ` lie on an attaching arc
    have hi : q.val ∈ interior (stackCut a o p ell ρ k (u k)) := by
      refine Lk.interior hρ q.property fun J hJ hr => hq ?_
      have hy : markCoord a o p (u k) J q.val ∈ collarArc ρ := by
        refine ⟨(Lk.coord J q.property.1 hJ).1,?_⟩
        change Real.sqrt _ = 4*ρ
        rw [hr,Real.sqrt_sq (by positivity)]
      rw [← collarRay_range hρ] at hy
      obtain ⟨φ,hφ⟩ := hy
      rcases k with ⟨k,hk⟩
      rcases J with ⟨⟨⟨i,hi⟩,hi0,hik⟩,j⟩
      dsimp only at hi0 hik j
      have hk' := Finset.mem_Icc.mp hk
      rcases hik with h|h
      · obtain rfl : k = i+1 := by omega
        right
        exact ⟨⟨⟨⟨i,Finset.mem_Ioo.mpr ⟨hi0,hi⟩⟩,j⟩,φ⟩,
          zS ⟨⟨i,Finset.mem_Ioo.mpr ⟨hi0,hi⟩⟩,j⟩ true φ q hJ hφ.symm⟩
      · subst h
        left
        exact ⟨⟨⟨⟨i,Finset.mem_Ioo.mpr ⟨hi0,hi⟩⟩,j⟩,φ⟩,
          zS ⟨⟨i,Finset.mem_Ioo.mpr ⟨hi0,hi⟩⟩,j⟩ false φ q hJ hφ.symm⟩
    have cl : Continuous l := (of false).continuous.comp
      (f := fun y : A => ((seamOrigin,y) : seamHalf × A)) (by fun_prop)
    have cr : Continuous r := (of true).continuous.comp
      (f := fun y : A => ((seamOrigin,y) : seamHalf × A)) (by fun_prop)
    let E : Set X := range l ∪ range r
    have hE : IsClosed E := (isCompact_range cl).isClosed.union (isCompact_range cr).isClosed
    let C := stackCut a o p ell ρ k (u k)
    have hC : IsClosed C := stackCut_closed a o p ρ (u k) Lk.cont
    let W : Set stackCylinder := interior C \ (Subtype.val '' (Sigma.mk (β := fun k : Finset.Icc 1 ell =>
      ↥(stackCut a o p ell ρ k (u k))) k ⁻¹' E))
    have hW : IsOpen W := isOpen_interior.sdiff
      (hC.isClosedMap_subtype_val _ (hE.preimage continuous_sigmaMk))
    have hqW : q.val ∈ W := by
      refine ⟨hi,?_⟩
      rintro ⟨q',hq',h⟩
      rw [Subtype.ext h] at hq'
      exact hq hq'
    let ι : W → X := fun v => ⟨k,⟨v.val,interior_subset v.property.1⟩⟩
    have hι : IsOpenEmbedding ι :=
      (IsOpenEmbedding.sigmaMk (σ := fun k : Finset.Icc 1 ell =>
        ↥(stackCut a o p ell ρ k (u k))) (i := k)).comp
        (IsOpenEmbedding.inclusion (fun v hv => interior_subset hv.1)
          (hW.preimage continuous_subtype_val))
    have off (v : W) : ι v ∉ E := fun h => v.property.2 ⟨_,h,rfl⟩
    have hQ : IsOpenEmbedding (fun v : W => Quot.mk (sourceSeam l r) (.inl (ι v))) := by
      apply open_quot_map (sourceSeam l r) (IsOpenEmbedding.inl.comp hι)
      intro x y h
      cases h with
      | left t => exact ⟨fun ⟨v,h⟩ => off v (Or.inl ⟨t,(Sum.inl.inj h).symm⟩),by simp⟩
      | right t => exact ⟨fun ⟨v,h⟩ => off v (Or.inr ⟨t,(Sum.inl.inj h).symm⟩),by simp⟩
    exact (cylinder_rimChartAt hW ⟨q.val,hqW⟩).push (e.isOpenEmbedding.comp hQ)
      fun v => (Pl (ι v)).symm
  · obtain ⟨g,hg,h0,hr⟩ := sourceSeam.bridge_charts (V := stackBridges N ell) (F := F) e er xF y.1
    have eq : e (Quot.mk _ (.inr (t,y))) = g (⟨t,ht⟩,y.2) := by
      apply Subtype.ext
      rw [er,h0]
      rfl
    rw [eq]
    exact (strip_rimChartAt bridgeTime_open _).push hg (fun z => (hr z).symm)
  · obtain ⟨g,hg,hn,hp⟩ := sourceSeam.left_chart l r (of false) (fun _ => rfl)
      (fun y => seam false true (by simp) y)
    exact chart false _ g hg hn hp y
  · obtain ⟨g,hg,hn,hp⟩ := sourceSeam.right_chart l r (of true) (fun _ => rfl)
      (fun y => seam true false (by simp) y)
    exact chart true _ g hg hn hp y

end SteklovLean.Realization.Finite.BridgeScale
