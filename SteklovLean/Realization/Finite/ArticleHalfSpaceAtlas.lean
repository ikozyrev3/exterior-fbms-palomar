module

public import SteklovLean.Realization.Finite.ArticlePolygonSource

@[expose] public section

/-! Half-space charts respecting the marked rim on their entire domains. -/
noncomputable section
open Set Filter Topology
open scoped Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def rimChartAt (P : X → Prop) (x : X) :=
  ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 2), x ∈ e.source ∧
    ∀ z ∈ e.source, (e z).val 0 = 0 ↔ P z

theorem rimChartAt.push {P : X → Prop} {Q : Y → Prop} {x : X} (h : rimChartAt P x)
    {f : X → Y} (hf : IsOpenEmbedding f) (hp : ∀ z, P z ↔ Q (f z)) :
    rimChartAt Q (f x) := by
  let _ : Nonempty X := ⟨x⟩
  let u := hf.toOpenPartialHomeomorph f
  obtain ⟨e,hx,he⟩ := h
  have hu (z) : u.symm (f z) = z := hf.toOpenPartialHomeomorph_left_inv f
  refine ⟨u.symm.trans e,⟨?_,show u.symm (f x) ∈ e.source by rwa [hu]⟩,?_⟩
  · change f x ∈ u.target
    rw [show u.target = range f from hf.toOpenPartialHomeomorph_target f]
    exact mem_range_self _
  intro y hy
  have hm := hy.1
  change y ∈ u.target at hm
  rw [show u.target = range f from hf.toOpenPartialHomeomorph_target f] at hm
  obtain ⟨z,rfl⟩ := hm
  have hz : u.symm (f z) ∈ e.source := hy.2
  rw [OpenPartialHomeomorph.trans_apply,he _ hz,hu]
  exact hp z

theorem cylinder_rimChartAt {T : ℝ} {S : Set (HalfCylinder T)} (ho : IsOpen S) (q : S) :
    rimChartAt (fun z : S => (z.val.1 : ℝ) = T) q := by
  let _ : Nonempty S := ⟨q⟩
  obtain ⟨a,ha⟩ := exists_boundaryChart T q.val
  let u := ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  refine ⟨u.trans (boundaryChart T a),⟨?_,ha⟩,fun z _ => boundaryChart_first_eq_zero_iff T a z.val⟩
  change q ∈ u.source
  rw [show u.source = univ from ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _]
  trivial

def halfLineReading : EuclideanHalfSpace 1 ≃ₜ ↥(Ici (0:ℝ)) where
  toFun p := ⟨p.val 0,p.property⟩
  invFun x := ⟨WithLp.toLp 2 (fun _ => x.val),x.property⟩
  left_inv p := by
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def halfStripReading : ℝ × EuclideanHalfSpace 1 ≃ₜ EuclideanHalfSpace 2 :=
  ((Homeomorph.prodComm _ _).trans
    (halfLineReading.prodCongr (Homeomorph.refl ℝ))).trans (halfSpaceCoordinates 0).symm

theorem halfStripReading_zero (p : ℝ × EuclideanHalfSpace 1) :
    (halfStripReading p).val 0 = 0 ↔ p.2.val 0 = 0 := by
  change p.2.val 0 - 0 = 0 ↔ _
  rw [sub_zero]

theorem angle_rimChartAt (a : coreAngles) :
    ∃ e : OpenPartialHomeomorph ↥coreAngles (EuclideanHalfSpace 1), a ∈ e.source ∧
      ∀ b ∈ e.source, (e b).val 0 = 0 ↔ |b.val| = Real.pi/2 := by
  let _ : Fact (-(Real.pi/2) < Real.pi/2) := ⟨by linarith [Real.pi_pos]⟩
  rcases a.property.2.lt_or_eq with h|h
  · refine ⟨IccLeftChart _ _,h,?_⟩
    intro b hb
    change b.val < Real.pi/2 at hb
    change b.val - -(Real.pi/2) = 0 ↔ _
    rw [sub_eq_zero,abs_eq (by positivity : 0 ≤ Real.pi/2)]
    exact ⟨Or.inr,fun e => e.resolve_left hb.ne⟩
  refine ⟨IccRightChart _ _,show -(Real.pi/2) < a.val by linarith [Real.pi_pos],?_⟩
  intro b hb
  change -(Real.pi/2) < b.val at hb
  change Real.pi/2 - b.val = 0 ↔ _
  rw [sub_eq_zero,eq_comm,abs_eq (by positivity : 0 ≤ Real.pi/2)]
  exact ⟨Or.inl,fun e => e.resolve_right hb.ne'⟩

theorem strip_rimChartAt {t : X → ℝ} (ht : IsOpenEmbedding t) (p : X × ↥coreAngles) :
    rimChartAt (fun z : X × ↥coreAngles => |z.2.val| = Real.pi/2) p := by
  let _ : Nonempty X := ⟨p.1⟩
  obtain ⟨e,he,hb⟩ := angle_rimChartAt p.2
  let u := ht.toOpenPartialHomeomorph t
  let v := u.prod e
  have hp : p ∈ v.source := by
    refine ⟨?_,he⟩
    rw [show u.source = univ from ht.toOpenPartialHomeomorph_source t]
    trivial
  refine ⟨v.trans halfStripReading.toOpenPartialHomeomorph,⟨hp,mem_univ _⟩,?_⟩
  intro z hz
  exact (halfStripReading_zero (v z)).trans (hb z.2 hz.1.2)

theorem bridgeTime_open : IsOpenEmbedding (fun t : bridgeTime => t.val.val) := by
  refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,?_⟩
  have e : range (fun t : bridgeTime => t.val.val) = Ioo (0:ℝ) 1 := by
    ext x
    exact ⟨by rintro ⟨t,rfl⟩; exact t.property,fun h =>
      ⟨⟨⟨x,h.1.le,h.2.le⟩,h⟩,rfl⟩⟩
  rw [e]
  exact isOpen_Ioo

def hasRimAtlas (P : X → Prop) :=
  ∃ _ : ChartedSpace (EuclideanHalfSpace 2) X, IsManifold (𝓡∂ 2) 0 X ∧
    (∀ x : X, (𝓡∂ 2).IsBoundaryPoint x ↔ P x) ∧
    ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ y ∈ e.source, (e y).val 0 = 0 ↔ P y

theorem hasRimAtlas_of_cover {P : X → Prop} (h : ∀ x, rimChartAt P x) : hasRimAtlas P := by
  choose e he hb using h
  let a : ChartedSpace (EuclideanHalfSpace 2) X :=
    ⟨range e,e,he,fun x => mem_range_self x⟩
  refine ⟨a,inferInstance,?_,?_⟩
  · intro x
    rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
    change 0 = (e x x).val 0 ↔ _
    rw [eq_comm]
    exact hb x x (he x)
  rintro _ ⟨x,rfl⟩
  exact hb x

end SteklovLean.Realization.Finite.BridgeScale
