module

public import SteklovLean.Realization.Analytic.FieldLift
public import SteklovLean.Realization.Finite.ReflectedHalfGapJets
public import SteklovLean.Realization.Finite.StripJacobiPoles

@[expose] public section

/-! **lem:continuity: the doubling field across the boundary circle.** Near a point with `artanh c ≤ t` the lifted field is the restriction of a function that is smooth, jointly in the data and
the point, in a full neighbourhood. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {U V : Type} [Fintype U] [Fintype V]

/-- `f` agrees near `z` on `S` with a function smooth in a full neighbourhood of `z`. -/
def HasSmoothGerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (S : Set E) (z : E) : Prop := ∃ G : E → ℝ, ContDiffAt ℝ ∞ G z ∧ ∀ᶠ y in 𝓝 z, y ∈ S → f y = G y

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem HasSmoothGerm.add {f g : E → ℝ} {S : Set E} {z : E} (hf : HasSmoothGerm f S z) (hg : HasSmoothGerm g S z) : HasSmoothGerm (fun y => f y + g y) S z := by
  obtain ⟨F, cF, eF⟩ := hf
  obtain ⟨G, cG, eG⟩ := hg
  refine ⟨fun y => F y + G y, cF.add cG, ?_⟩
  filter_upwards [eF, eG] with y h1 h2 hy
  rw [h1 hy, h2 hy]

theorem HasSmoothGerm.mul {f g : E → ℝ} {S : Set E} {z : E} (hf : HasSmoothGerm f S z) (hg : HasSmoothGerm g S z) : HasSmoothGerm (fun y => f y * g y) S z := by
  obtain ⟨F, cF, eF⟩ := hf
  obtain ⟨G, cG, eG⟩ := hg
  refine ⟨fun y => F y * G y, cF.mul cG, ?_⟩
  filter_upwards [eF, eG] with y h1 h2 hy
  rw [h1 hy, h2 hy]

theorem HasSmoothGerm.of_contDiffAt {f : E → ℝ} {S : Set E} {z : E} (hf : ContDiffAt ℝ ∞ f z) : HasSmoothGerm f S z := ⟨f, hf, Eventually.of_forall fun _ _ => rfl⟩

theorem HasSmoothGerm.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {S : Set E} {z : E} (hf : ∀ i, HasSmoothGerm (f i) S z) : HasSmoothGerm (fun y => ∑ i ∈ s, f i y) S z := by
  choose G cG eG using hf
  refine ⟨fun y => ∑ i ∈ s, G i y, ContDiffAt.sum fun i _ => cG i, ?_⟩
  filter_upwards [(eventually_all_finset s).mpr fun i _ => eG i] with y h hy using Finset.sum_congr rfl fun i hi => h i hi hy

theorem HasSmoothGerm.comp {f : E' → ℝ} {S : Set E'} {T : Set E} {m : E → E'} {z : E} (hf : HasSmoothGerm f S (m z)) (hm : ContDiffAt ℝ ∞ m z) (hS : ∀ y ∈ T, m y ∈ S) : HasSmoothGerm (fun y => f (m y)) T z := by
  obtain ⟨F, cF, eF⟩ := hf
  exact ⟨fun y => F (m y), ContDiffAt.comp z cF hm, (hm.continuousAt.eventually eF).mono fun y h hy => h (hS y hy)⟩

/-- The field of a boundary pole across the circle, off the pole. -/
theorem boundaryPullback_germ {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {z : ℝ × ℝ} (hz : Real.artanh c ≤ z.1) (off : Real.artanh c < z.1 ∨ (z.2 : Real.Angle) ≠ 0) :
    HasSmoothGerm (fun z : ℝ × ℝ => boundaryCylinderPolePullback c 0 z.1 z.2) {z | Real.artanh c ≤ z.1} z := by
  rcases hz.lt_or_eq with h | h
  · exact .of_contDiffAt (StripJacobi.boundary_smooth hc hc1 0 h)
  · have hz2 : (z.2 : Real.Angle) ≠ 0 := off.resolve_left (by rw [h]; exact lt_irrefl _)
    obtain ⟨G, hG, e⟩ := boundaryPole_pullback_smooth_boundary_germ hc hc1 0 hz2
    have ez : z = (Real.artanh c, z.2) := Prod.ext h.symm rfl
    rw [ez]
    exact ⟨G, hG, e.mono fun w h hw => (h hw).symm⟩

/-- The field of a full pole across the circle, jointly in the pole and the point. -/
theorem interiorPullback_germ {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hcrit : criticality c ≠ 0) (z p : ℝ × ℝ) (hz : Real.artanh c ≤ z.1) (hp : Real.artanh c + 1 < p.1)
    (off : OffPole z p) : HasSmoothGerm (fun y : (ℝ × ℝ) × ℝ × ℝ => interiorCylinderTwoAnglePullback c 0 y.1.1 y.2.1 y.1.2 y.2.2) {y | Real.artanh c ≤ y.1.1} (z, p) := by
  have a0 : 0 < Real.artanh c := Real.artanh_pos ⟨hc, hc1⟩
  have rel := (twoAngleComplexPoints_ne_iff_relative z.1 p.1 z.2 p.2).mp off
  have m : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ × ℝ => ((y.1.1, y.2.1), y.1.2 - y.2.2) := by fun_prop
  have m2 : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × ℝ × ℝ => ((y.1.1, y.1.2 - y.2.2), (y.2.1, (0 : ℝ))) := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ × ℝ => interiorNonreflectedError c y.1.1 y.2.1 (y.1.2 - y.2.2)) (z, p) :=
    ContDiffAt.comp (z, p) (f := fun y : (ℝ × ℝ) × ℝ × ℝ => ((y.1.1, y.2.1), y.1.2 - y.2.2)) (interiorNonreflectedError_contDiffAt hc hc1 hcrit ((z.1, p.1), z.2 - p.2) rel) m.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ × ℝ => greenReflectedSeries c y.2.1 (y.1.1, y.1.2 - y.2.2)) (z, p) :=
    ContDiffAt.comp (z, p) (f := fun y : (ℝ × ℝ) × ℝ × ℝ => ((y.1.1, y.2.1), y.1.2 - y.2.2))
      (greenReflectedSeries_joint_contDiffAt_halfGap (t := z.1) (s := p.1) (φ := z.2 - p.2) hc hc1 (by linarith) (by linarith) (by linarith)) m.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ × ℝ => interiorFlatLogTarget y.1.1 y.2.1 (y.1.2 - y.2.2) 0) (z, p) :=
    ContDiffAt.comp (z, p) (f := fun y : (ℝ × ℝ) × ℝ × ℝ => ((y.1.1, y.1.2 - y.2.2), (y.2.1, (0 : ℝ)))) (interiorFlatLogTarget_contDiffAt ((z.1, z.2 - p.2), (p.1, (0 : ℝ))) (by simpa using rel)) m2.contDiffAt
  refine ⟨_, h3.add (h1.sub ((contDiffAt_const (c := (2 : ℝ))).mul h2)), ?_⟩
  have o : ∀ᶠ y : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (z, p), OffPole y.1 y.2 := by
    have c1 : Continuous fun y : (ℝ × ℝ) × ℝ × ℝ => Complex.exp ((y.1.1 : ℂ) + (y.1.2 : ℂ) * Complex.I) := by fun_prop
    have c2 : Continuous fun y : (ℝ × ℝ) × ℝ × ℝ => Complex.exp ((y.2.1 : ℂ) + (y.2.2 : ℂ) * Complex.I) := by fun_prop
    exact (isOpen_ne_fun c1 c2).mem_nhds off
  have s : ∀ᶠ y : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (z, p), Real.artanh c < y.2.1 := (isOpen_lt continuous_const (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℝ × ℝ => y.2.1)).mem_nhds (by change _ < p.1; linarith)
  filter_upwards [o, s] with y o hs ht
  have := interiorCylinderTwoPointPullback_sub_target_eq_error hc hc1 (0 + (y.2.2 : AddCircle (2 * Real.pi))) ht hs ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp o)
  unfold interiorTwoPointError at this
  unfold interiorCylinderTwoAnglePullback
  linarith

/-- **The lifted field extends smoothly across the boundary circle**, jointly in the data and the point, off the full poles and the boundary poles. -/
theorem liftedField_germ {c : ℝ} (d : ℝ) (hc : 0 < c) (hc1 : c < 1) (hcrit : criticality c ≠ 0) (y : LiftedData U V × ℝ × ℝ) (ht : Real.artanh c ≤ y.2.1)
    (hs : ∀ i, Real.artanh c + 1 < (y.1.1 i).1) (off : ∀ i, OffPole y.2 (y.1.1 i)) (off' : ∀ j, Real.artanh c < y.2.1 ∨ ((y.2.2 - y.1.2.1 j : ℝ) : Real.Angle) ≠ 0) :
    HasSmoothGerm (liftedField (U := U) (V := V) c d) {y | Real.artanh c ≤ y.2.1} y := by
  have h1 : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.2 / d * upsilon c y.2.1) y := by
    have := (upsilon_contDiff c).comp (g := upsilon c) (f := fun y : LiftedData U V × ℝ × ℝ => y.2.1) (by fun_prop)
    exact ((by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.2 / d).mul this).contDiffAt
  have h2 (j : V) : HasSmoothGerm (fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.1 j * boundaryCylinderPolePullback c 0 y.2.1 (y.2.2 - y.1.2.1 j)) {y | Real.artanh c ≤ y.2.1} y := by
    have e : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => (y.2.1, y.2.2 - y.1.2.1 j) := by fun_prop
    exact (HasSmoothGerm.of_contDiffAt (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.2.1 j).contDiffAt).mul
      (HasSmoothGerm.comp (m := fun y : LiftedData U V × ℝ × ℝ => (y.2.1, y.2.2 - y.1.2.1 j)) (boundaryPullback_germ hc hc1 (z := (y.2.1, y.2.2 - y.1.2.1 j)) ht (off' j)) e.contDiffAt fun _ h => h)
  have h3 (i : U) : HasSmoothGerm (fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.1 i * interiorCylinderTwoAnglePullback c 0 y.2.1 (y.1.1 i).1 y.2.2 (y.1.1 i).2) {y | Real.artanh c ≤ y.2.1} y := by
    have e : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => (y.2, y.1.1 i) := by fun_prop
    exact (HasSmoothGerm.of_contDiffAt (by fun_prop : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => y.1.2.2.1 i).contDiffAt).mul
      (HasSmoothGerm.comp (m := fun y : LiftedData U V × ℝ × ℝ => (y.2, y.1.1 i)) (interiorPullback_germ hc hc1 hcrit y.2 (y.1.1 i) ht (hs i) (off i)) e.contDiffAt fun _ h => h)
  exact ((HasSmoothGerm.of_contDiffAt h1).add (HasSmoothGerm.sum _ h2)).add (HasSmoothGerm.sum _ h3)


end Steklov.Realization.Analytic
