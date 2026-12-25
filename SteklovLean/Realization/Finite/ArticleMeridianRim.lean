module

public import SteklovLean.Realization.Finite.ArticleMeridianRectangle
public import SteklovLean.Realization.Finite.ArticleMixedCircles

@[expose] public section

/-! Real functions on the retained boundary arcs with exact corner values. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem paste_real {X : Type} [TopologicalSpace X] [NormalSpace X] {S T : Set X}
    (hs : IsClosed S) (ht : IsClosed T) (f g : C(X,ℝ)) (h : EqOn f g (S ∩ T)) :
    ∃ u : C(X,ℝ), EqOn u f S ∧ EqOn u g T := by
  classical
  let v := S.piecewise f g
  have vf : EqOn v f S := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have vg : EqOn v g T := by
    intro x hx
    by_cases m : x ∈ S
    · exact (vf m).trans (h ⟨m,hx⟩)
    exact piecewise_eq_of_notMem _ _ _ m
  have cv : ContinuousOn v (S ∪ T) :=
    (f.continuous.continuousOn.congr vf).union_of_isClosed
      (g.continuous.continuousOn.congr vg) hs ht
  let V : C(↥(S ∪ T),ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cv⟩
  obtain ⟨u,e⟩ := V.exists_extension' (hs.union ht).isClosedEmbedding_subtypeVal
  exact ⟨u,fun x hx => (congrFun e ⟨x,.inl hx⟩).trans (vf hx),
    fun x hx => (congrFun e ⟨x,.inr hx⟩).trans (vg hx)⟩

variable {b : ℕ} [NeZero b] {U : Type} [Fintype U] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U (ZMod b)} {a : collarAtlas A τ d r}
variable {w : HalfCylinder (Real.artanh c) → ℝ}

def liftedRim (a : collarAtlas A τ d r) (i : Fin 2)
    (R : ZMod b → Set ExteriorAmbient) (w : HalfCylinder (Real.artanh c) → ℝ) :=
  ∀ j, ∃ f : C(ExteriorAmbient,ℝ),
    f (a.arc i j (sideAngle true)) = halfLift a w i j (sideAngle true) ∧
    f (a.arc i (j+1) (sideAngle false)) = halfLift a w i (j+1) (sideAngle false) - polygonStep b ∧
    ∀ X ∈ R j, ∃ θ ∈ parameterRim A τ d i, rimMap A τ d i θ = X ∧
      (f X : Real.Angle) - (regularPolygonPhase b j : Real.Angle) =
        (w (boundaryCylinderPoint c θ) : Real.Angle) - θ

theorem shiftedRim.lifted {i : Fin 2} (ho : shiftedRim a i)
    (hv : IsClosedEmbedding (verticalFamily A τ d)) (k : U)
    (hw : ContinuousOn w {q | (q.1 : ℝ) < (A.fullPole k).val.1}) :
    ∃ R, mixedChain a i R ∧ mixedPaths a i R ∧ liftedRim a i R w := by
  obtain ⟨hc,hi⟩ := (verticalFamily_rims hv).1 i
  obtain ⟨s,t,hs,e,H⟩ := ho
  obtain ⟨hg,hd⟩ := hs.geometry
  let f := rimMap A τ d i
  have sub (j) : polygonGap s t j ⊆ parameterRim A τ d i := by
    rw [e]
    exact subset_iUnion _ j
  have lift (j) :
      ∃ l : C(ExteriorAmbient,ℝ), ∀ x ∈ Icc (t j) (polygonStep b + s (j+1)),
        l (f (polygonRay j x)) = gapLift w j x := by
    let D := Icc (t j) (polygonStep b + s (j+1))
    let g := fun x : ↥D => f (polygonRay j x.val)
    have m (x : ↥D) := sub j ⟨x.val,x.property,rfl⟩
    have cg : Continuous g := hc.comp_continuous
      (show Continuous (fun x : ↥D => polygonRay j x.val) by unfold polygonRay; fun_prop) m
    have inj : Function.Injective g := fun x y eq => Subtype.ext
      (hs.unique x.property y.property (hi (m x) (m y) eq)).2
    let u : C(↥D,ℝ) := ⟨_,(gapLift_continuous w k hw j).comp continuous_subtype_val⟩
    obtain ⟨l,el⟩ := u.exists_extension' (cg.isClosedEmbedding inj)
    exact ⟨l,fun x hx => congrFun el ⟨x,hx⟩⟩
  have paths : mixedPaths a i (fun j => f '' polygonGap s t j) := by
    intro j
    let I := Icc (t j) (polygonStep b + s (j+1))
    have hl : t j < polygonStep b + s (j+1) := by linarith [(hs j).2.2,(hs (j+1)).1]
    have hm : MapsTo (polygonRay j) I (parameterRim A τ d i) :=
      fun x hx => sub j ⟨x,hx,rfl⟩
    have cont : Continuous (polygonRay j) := by unfold polygonRay; fun_prop
    have inj : InjOn (f ∘ polygonRay j) I := fun _ hx _ hy he =>
      (hs.unique hx hy (hi (hm hx) (hm hy) he)).2
    obtain ⟨p,hp,ep⟩ := interval_image_path hl _ (hc.comp cont.continuousOn hm) inj
    rw [image_comp] at ep
    unfold collarAtlas.arc collarAtlas.sheet
    rw [(H j).1,(H j).2]
    exact ⟨p,hp,ep⟩
  refine ⟨_,⟨by rw [e,image_iUnion],?_,?_⟩,paths,?_⟩
  · intro j
    obtain ⟨p,_,ep⟩ := paths j
    change range p = f '' polygonGap s t j at ep
    refine ⟨(hg j).1.image_of_continuousOn (hc.mono (sub j)),
      (hg j).2.image' (hc.mono (sub j)),?_,?_⟩
    · rw [← ep]; exact ⟨0,p.source⟩
    · rw [← ep]; exact ⟨1,p.target⟩
  · intro j k hjk
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain rfl := hi (sub k hy) (sub j hx) eq
    exact disjoint_left.mp (hd hjk) hx hy

  intro j
  obtain ⟨l,el⟩ := lift j
  have hle : t j ≤ polygonStep b + s (j+1) := by linarith [(hs j).2.2,(hs (j+1)).1]
  have ec := gapLift_corners a w hs i j (H j).1 (H j).2
  refine ⟨l,?_,?_,?_⟩
  · unfold collarAtlas.arc collarAtlas.sheet
    rw [(H j).1]
    exact (el _ (left_mem_Icc.mpr hle)).trans ec.1
  · unfold collarAtlas.arc collarAtlas.sheet
    rw [(H j).2]
    exact (el _ (right_mem_Icc.mpr hle)).trans ec.2
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨_,sub j ⟨x,hx,rfl⟩,rfl,?_⟩
  rw [el x hx,gapLift_angle]

variable {G : U → fullCylinder → ExteriorAmbient} {F : ZMod b → RectMap}

theorem mixedAttachment.lifted_side (hm : mixedAttachment A τ d G F)
    (hc : ∀ j, Continuous (rectangleLift a w j)) (j : ZMod b) (s : Bool) :
    IsClosed (range (rectangleSide (F j) s)) ∧
    ∃ f : C(ExteriorAmbient,ℝ), ∀ t,
      f (rectangleSide (F j) s t) = rectangleLift a w j (t,sideAngle s) := by
  have he := hm.halfEmbedding
  have c : Continuous (rectangleSide (F j) s) := he.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨j,sideAngle s⟩ : Σ _ : ZMod b, ↥coreAngles))))
  have e := c.isClosedEmbedding (fun x y h => congrArg Prod.fst (he.injective
    (a₁ := (x,⟨j,sideAngle s⟩)) (a₂ := (y,⟨j,sideAngle s⟩)) h))
  let u : C(↥(Icc (0:ℝ) 1),ℝ) := ⟨fun t => rectangleLift a w j (t,sideAngle s),
    (hc j).comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨f,hf⟩ := u.exists_extension' e
  exact ⟨e.isClosed_range,f,congrFun hf⟩

set_option maxHeartbeats 1600000
theorem mixedAttachment.lifted_loop (hm : mixedAttachment A τ d G F)
    {R S : ZMod b → Set ExteriorAmbient} (hR : mixedChain a 0 R) (hS : mixedChain a 1 S)
    (hr : liftedRim a 0 R w) (hs : liftedRim a 1 S w)
    (hd : Disjoint (⋃ j, R j) (⋃ j, S j))
    (ha : ∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j)
    (hc : ∀ j, Continuous (rectangleLift a w j)) (j : ZMod b)
    (u : ExteriorAmbient → Real.Angle)
    (sheet : ∀ i θ, θ ∈ parameterRim A τ d i →
      u (rimMap A τ d i θ) = (w (boundaryCylinderPoint c θ) : Real.Angle) - θ)
    (bridge : ∀ k p, u (F k p) = rectangleAngle a w k p) :
    ∃ l : C(ExteriorAmbient,ℝ), ∀ x ∈ polygonLoop F R S j, (l x : Real.Angle) = u x := by
  obtain ⟨f,f₀,f₁,ef⟩ := hr j
  obtain ⟨g,g₀,g₁,eg⟩ := hs j
  obtain ⟨c₀,p,ep⟩ := hm.lifted_side hc j true
  obtain ⟨c₁,q,eq⟩ := hm.lifted_side hc (j+1) false
  have cr := (hR.2.1 j).1.isClosed
  have cs := (hS.2.1 j).1.isClosed
  obtain ⟨v,vf,vg⟩ := paste_real cr cs f g (fun _ m =>
    (disjoint_left.mp hd (mem_iUnion.mpr ⟨j,m.1⟩) (mem_iUnion.mpr ⟨j,m.2⟩)).elim)
  let q' : C(ExteriorAmbient,ℝ) := ⟨fun x => q x - polygonStep b,q.continuous.sub continuous_const⟩
  have dis : Disjoint (range (rectangleSide (F j) true))
      (range (rectangleSide (F (j+1)) false)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have E : (y,(⟨j+1,sideAngle false⟩ : Σ _ : ZMod b, ↥coreAngles)) =
        (x,(⟨j,sideAngle true⟩ : Σ _ : ZMod b, ↥coreAngles)) := hm.halfEmbedding.injective e
    have h' := congrArg (fun z => z.2.2.val) E
    simp [sideAngle,edgeAngle] at h'
    linarith [Real.pi_pos]
  obtain ⟨z,zp,zq⟩ := paste_real c₀ c₁ p q' (fun _ m => (disjoint_left.mp dis m.1 m.2).elim)
  have contact (x) (m : x ∈ (R j ∪ S j) ∩ loopSides F j) : v x = z x := by
    have hx := union_subset (hR.sub j) (hS.sub j) m.1
    rcases m.2 with l|l
    · rw [zp l]
      rcases hm.side_contact ha j true x hx l with rfl|rfl
      · rw [vf (hR.2.1 j).2.2.1,f₀,← congrFun (ha j).1 (sideAngle true)]
        exact (ep 0).trans (rectangleLift_end a w 0 j _ ) |>.symm
      rw [vg (hS.2.1 j).2.2.1,g₀,← congrFun (ha j).2 (sideAngle true)]
      exact ((ep 1).trans (rectangleLift_end a w 1 j _)).symm
    rw [zq l]
    change _ = q x - polygonStep b
    rcases hm.side_contact ha (j+1) false x hx l with rfl|rfl
    · rw [vf (hR.2.1 j).2.2.2,f₁,← congrFun (ha (j+1)).1 (sideAngle false)]
      exact congrArg (· - polygonStep b) ((eq 0).trans (rectangleLift_end a w 0 _ _)).symm
    rw [vg (hS.2.1 j).2.2.2,g₁,← congrFun (ha (j+1)).2 (sideAngle false)]
    exact congrArg (· - polygonStep b) ((eq 1).trans (rectangleLift_end a w 1 _ _)).symm
  obtain ⟨l,lv,lz⟩ := paste_real (cr.union cs) (c₀.union c₁) v z (fun x m => contact x m)
  refine ⟨⟨fun x => l x - regularPolygonPhase b j,l.continuous.sub continuous_const⟩,?_⟩
  intro x hx
  change ((l x - regularPolygonPhase b j : ℝ) : Real.Angle) = _
  rw [Real.Angle.coe_sub]
  rcases hx with ((m|m)|m)|m
  · obtain ⟨θ,hθ,e,hx⟩ := ef x m
    rw [lv (.inl m),vf m,hx,← e,sheet _ _ hθ]
  · rw [lz (.inl m),zp m]
    obtain ⟨t,rfl⟩ := m
    rw [ep]
    exact (bridge j (t,sideAngle true)).symm
  · obtain ⟨θ,hθ,e,hx⟩ := eg x m
    rw [lv (.inr m),vg m,hx,← e,sheet _ _ hθ]
  rw [lz (.inr m),zq m]
  change ((q x - polygonStep b : ℝ) : Real.Angle) - _ = _
  obtain ⟨t,rfl⟩ := m
  rw [eq,rectangleAngle_next]
  exact (bridge (j+1) (t,sideAngle false)).symm

end SteklovLean.Realization.Finite.BridgeScale
