module

public import SteklovLean.Realization.Finite.ReflectionCoordinateEquivs
public import SteklovLean.Realization.Finite.ZeroMeanWaistBlock

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- ALL seven source variation groups, with ONLY original linear input
constraints: normalized full waist/offset, even waists/offset and odd phases. -/
abbrev DoublingInputVariations (gamma b : ℕ) [NeZero gamma] [NeZero b] :=
  ℝ × ℝ × ReflectedZeroMeanWaists gamma × ReflectedEvenData b ×
    ReflectedZeroMeanWaists gamma × ReflectedBoundaryPhases gamma × ReflectedBoundaryPhases b

/-- Literal embedding into the ORIGINAL seven-group coordinate space. -/
def doublingInputEmbedding (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    DoublingInputVariations gamma b →ₗ[ℝ] FiniteDoublingCoordinates (ZMod gamma) (ZMod b) where
  toFun v := (v.1,v.2.1,v.2.2.1.1,v.2.2.2.1.1,v.2.2.2.2.1.1,
    v.2.2.2.2.2.1.1,v.2.2.2.2.2.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- No source variable is discarded by the input coordinates. -/
theorem doublingInputEmbedding_injective (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    Function.Injective (doublingInputEmbedding gamma b) := by
  intro u v h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · exact congrArg doublingVarsigma h
  · exact congrArg doublingBackground h
  · exact Subtype.ext (congrArg doublingFullWeight h)
  · exact Subtype.ext (congrArg doublingBoundaryWeight h)
  · exact Subtype.ext (congrArg doublingOffset h)
  · exact Subtype.ext (congrArg doublingAngle h)
  · exact Subtype.ext (congrArg doublingBoundaryAngle h)


/-- Literal affine source chart about the EXACT polygon point. -/
def polygonDoublingInputChart (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) :=
  (-doublingSourceGamma gamma b+v.1, ((gamma : ℝ)-1)/2+v.2.1,
    (fun i => 1+v.2.2.1.1 i), (fun j => realizationCriticalParameter 0+v.2.2.2.1.1 j),
    v.2.2.2.2.1.1, (fun i => regularPolygonPhase gamma i+v.2.2.2.2.2.1.1 i),
    (fun j => regularPolygonPhase b j+v.2.2.2.2.2.2.1 j))

theorem polygonDoublingInputChart_eq_add (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) :
    polygonDoublingInputChart gamma b v = regularPolygonDoublingCoordinates gamma b+
      doublingInputEmbedding gamma b v := by
  simp [polygonDoublingInputChart, regularPolygonDoublingCoordinates, doublingInputEmbedding]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem polygonDoublingInputChart_zero (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    polygonDoublingInputChart gamma b 0 = regularPolygonDoublingCoordinates gamma b := by
  rw [polygonDoublingInputChart_eq_add, map_zero, add_zero]


/-- BOTH source affine normalizations hold for EVERY chart parameter. -/
theorem polygonDoublingInputChart_normalized (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) :
    DoublingCoordinatesNormalized (polygonDoublingInputChart gamma b v) := by
  have hn : (gamma : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne gamma
  constructor
  · change (gamma : ℝ)⁻¹*(∑ i, (1+v.2.2.1.1 i)) = 1
    rw [Finset.sum_add_distrib, v.2.2.1.2.2]
    simp [ZMod.card,hn]
  · exact v.2.2.2.2.1.2.2

/-- Every chart parameter has the ORIGINAL native-circle reflection and
both angular anchors. The real polygon phases are never falsely equated
across a principal-representative cut. -/
theorem polygonDoublingInputChart_reflected (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : DoublingInputVariations gamma b) :
    DoublingCoordinatesReflected (polygonDoublingInputChart gamma b v) := by
  have hθ0 : v.2.2.2.2.2.1.1 0 = 0 := by
    have h := v.2.2.2.2.2.1.2 0
    simp only [neg_zero] at h
    linarith
  have hv0 : v.2.2.2.2.2.2.1 0 = 0 := by
    have h := v.2.2.2.2.2.2.2 0
    simp only [neg_zero] at h
    linarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    change 1+v.2.2.1.1 (-i) = 1+v.2.2.1.1 i
    rw [v.2.2.1.2.1 i]
  · exact v.2.2.2.2.1.2.1
  · intro i
    change ((regularPolygonPhase gamma (-i)+v.2.2.2.2.2.1.1 (-i) : ℝ) : Real.Angle) =
      -((regularPolygonPhase gamma i+v.2.2.2.2.2.1.1 i : ℝ) : Real.Angle)
    have hp : (regularPolygonPhase gamma (-i) : Real.Angle) = -(regularPolygonPhase gamma i : Real.Angle) :=
      regularPolygonPhase_neg gamma i
    rw [Real.Angle.coe_add, Real.Angle.coe_add, hp,
      v.2.2.2.2.2.1.2 i, Real.Angle.coe_neg, neg_add]
  · intro j
    change realizationCriticalParameter 0+v.2.2.2.1.1 (-j) = realizationCriticalParameter 0+v.2.2.2.1.1 j
    rw [v.2.2.2.1.2 j]
  · intro j
    change ((regularPolygonPhase b (-j)+v.2.2.2.2.2.2.1 (-j) : ℝ) : Real.Angle) =
      -((regularPolygonPhase b j+v.2.2.2.2.2.2.1 j : ℝ) : Real.Angle)
    have hp : (regularPolygonPhase b (-j) : Real.Angle) = -(regularPolygonPhase b j : Real.Angle) :=
      regularPolygonPhase_neg b j
    rw [Real.Angle.coe_add, Real.Angle.coe_add, hp,
      v.2.2.2.2.2.2.2 j, Real.Angle.coe_neg, neg_add]
  · change ((regularPolygonPhase gamma 0+v.2.2.2.2.2.1.1 0 : ℝ) : Real.Angle) = 0
    rw [hθ0, add_zero]
    exact regularPolygonPhase_zero gamma
  · change ((regularPolygonPhase b 0+v.2.2.2.2.2.2.1 0 : ℝ) : Real.Angle) = 0
    rw [hv0, add_zero]
    exact regularPolygonPhase_zero b

/-- The source input chart is continuous in the STANDARD product/submodule
norms. There is no assumed analytic regularity among its parameter fields. -/
theorem polygonDoublingInputChart_continuous (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    Continuous (polygonDoublingInputChart gamma b) := by
  have hc := (doublingInputEmbedding gamma b).continuous_of_finiteDimensional
  have he : polygonDoublingInputChart gamma b =
      (fun v => regularPolygonDoublingCoordinates gamma b+doublingInputEmbedding gamma b v) :=
    funext (polygonDoublingInputChart_eq_add gamma b)
  rw [he]
  exact continuous_const.add hc

/-- General finite simultaneous separation from ACTUAL continuous centres.
No separation of the neighboring family is a premise. -/
theorem finiteCentres_eventually_injective {I X Y : Type*} [Fintype I]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (f : X → I → Y) (x : X)
    (hc : ∀ i, ContinuousAt (fun v => f v i) x) (hx : Function.Injective (f x)) :
    ∀ᶠ v in 𝓝 x, Function.Injective (f v) := by
  have hp (i k : I) : ∀ᶠ v in 𝓝 x, i ≠ k → f v i ≠ f v k := by
    by_cases h : i = k
    · exact Eventually.of_forall (by intro v hn; exact (hn h).elim)
    · exact (((hc i).ne_iff_eventually_ne (hc k)).mp
        (fun hh => h (hx hh))).mono (fun v hv _ => hv)
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hp i))
  filter_upwards [hall] with v hv
  intro i k h
  by_contra hn
  exact hv i k hn h

/-- Positive ORIGINAL full and boundary waist ratios in an actual neighborhood
of the exact source point. Every finite family is handled simultaneously. -/
theorem polygonDoublingInputChart_eventually_positive (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∀ᶠ v : DoublingInputVariations gamma b in 𝓝 0,
      DoublingCoordinatesPositive (polygonDoublingInputChart gamma b v) := by
  have hf (i : ZMod gamma) : ∀ᶠ v : DoublingInputVariations gamma b in 𝓝 0,
      0 < doublingFullWeight (polygonDoublingInputChart gamma b v) i := by
    have hc : ContinuousAt (fun v : DoublingInputVariations gamma b =>
        doublingFullWeight (polygonDoublingInputChart gamma b v) i) 0 := by
      have he : Continuous (fun y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => doublingFullWeight y i) :=
        (continuous_apply i).comp continuous_id.snd.snd.fst
      exact (he.comp (polygonDoublingInputChart_continuous gamma b)).continuousAt
    have h0 : 0 < doublingFullWeight (polygonDoublingInputChart gamma b 0) i := by
      rw [polygonDoublingInputChart_zero]
      exact (regularPolygonDoublingCoordinates_positive gamma b).1 i
    exact hc.tendsto.eventually (lt_mem_nhds h0)
  have hb (j : ZMod b) : ∀ᶠ v : DoublingInputVariations gamma b in 𝓝 0,
      0 < doublingBoundaryWeight (polygonDoublingInputChart gamma b v) j := by
    have hc : ContinuousAt (fun v : DoublingInputVariations gamma b =>
        doublingBoundaryWeight (polygonDoublingInputChart gamma b v) j) 0 := by
      have he : Continuous (fun y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => doublingBoundaryWeight y j) :=
        (continuous_apply j).comp continuous_id.snd.snd.snd.fst
      exact (he.comp (polygonDoublingInputChart_continuous gamma b)).continuousAt
    have h0 : 0 < doublingBoundaryWeight (polygonDoublingInputChart gamma b 0) j := by
      rw [polygonDoublingInputChart_zero]
      exact (regularPolygonDoublingCoordinates_positive gamma b).2 j
    exact hc.tendsto.eventually (lt_mem_nhds h0)
  filter_upwards [Filter.eventually_all.mpr hf, Filter.eventually_all.mpr hb] with v hv hj
  exact ⟨hv,hj⟩

/-- The chart REALLY enters the original admissible source data on a whole
neighborhood. Original positivity, normalization, circle reflection and
BOTH actual separation requirements are CONCLUSIONS, never input fields. -/
theorem polygonDoublingInputChart_eventually_admissible (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∀ᶠ v : DoublingInputVariations gamma b in 𝓝 0,
      DoublingCoordinatesAdmissible (polygonDoublingInputChart gamma b v) := by
  have hbase := regularPolygonDoublingCoordinates_admissible gamma b
  have hf := finiteCentres_eventually_injective
    (fun v : DoublingInputVariations gamma b => doublingComplexPoint (polygonDoublingInputChart gamma b v)) 0
    (by
      intro i
      have hx : Continuous (fun y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => doublingOffset y i) :=
        (continuous_apply i).comp continuous_id.snd.snd.snd.snd.fst
      have ha : Continuous (fun y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => doublingAngle y i) :=
        (continuous_apply i).comp continuous_id.snd.snd.snd.snd.snd.fst
      have hc := ((Complex.continuous_ofReal.comp hx).add
        ((Complex.continuous_ofReal.comp ha).mul_const Complex.I)).cexp
      exact (hc.comp (polygonDoublingInputChart_continuous gamma b)).continuousAt)
    (by simpa only [polygonDoublingInputChart_zero] using hbase.2.2.2.1)
  have hb := finiteCentres_eventually_injective
    (fun (v : DoublingInputVariations gamma b) (j : ZMod b) =>
      (doublingBoundaryAngle (polygonDoublingInputChart gamma b v) j : AddCircle (2*Real.pi))) 0
    (by
      intro j
      have he : Continuous (fun y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) => doublingBoundaryAngle y j) :=
        (continuous_apply j).comp continuous_id.snd.snd.snd.snd.snd.snd
      exact ((AddCircle.continuous_mk' (2*Real.pi)).comp
        (he.comp (polygonDoublingInputChart_continuous gamma b))).continuousAt)
    (by simpa only [polygonDoublingInputChart_zero] using hbase.2.2.2.2)
  filter_upwards [polygonDoublingInputChart_eventually_positive gamma b,hf,hb] with v hv hfull hboundary
  exact ⟨hv,polygonDoublingInputChart_normalized gamma b v,
    polygonDoublingInputChart_reflected gamma b v,hfull,hboundary⟩

/-- A FIXED positive-radius closed source parameter ball is admissible. -/
theorem polygonDoublingInputChart_admissible_closedBall (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
      DoublingCoordinatesAdmissible (polygonDoublingInputChart gamma b v) := by
  obtain ⟨epsilon,he,hball⟩ := Metric.mem_nhds_iff.mp
    (polygonDoublingInputChart_eventually_admissible gamma b)
  refine ⟨epsilon/2,by positivity,?_⟩
  intro v hv
  apply hball
  change dist v 0 < epsilon
  rw [dist_zero_right]
  linarith

/-- One FIXED whole source parameter ball enters the ACTUAL original M_d
carrier for ALL sufficiently small d>0, simultaneously in all parameters.
Proper moving-pole membership is proved via compact source geometry. -/
theorem polygonDoublingInputChart_eventually_map_ball (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v := by
  obtain ⟨r,hr,hdata⟩ := polygonDoublingInputChart_admissible_closedBall gamma b
  let K := polygonDoublingInputChart gamma b '' Metric.closedBall (0 : DoublingInputVariations gamma b) r
  have hK : IsCompact K := (isCompact_closedBall (0 : DoublingInputVariations gamma b) r).image
    (polygonDoublingInputChart_continuous gamma b)
  have ha : ∀ y ∈ K, DoublingCoordinatesAdmissible y := by
    rintro y ⟨v,hv,rfl⟩
    apply hdata v
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  refine ⟨r,hr,?_⟩
  filter_upwards [admissibleCriticalDoublingCoordinates_eventually hK ha] with d hd
  intro v hv
  apply hd
  exact ⟨v,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv,rfl⟩

end SteklovLean.Realization.Finite


