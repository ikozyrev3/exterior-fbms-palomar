module

public import SteklovLean.Realization.Finite.BoundarySourceForceRate
public import SteklovLean.Realization.Finite.CriticalBackgroundForce
public import SteklovLean.Realization.Finite.FullForceErrorDecomposition
public import SteklovLean.Realization.Finite.FullHeightResidualRate
public import SteklovLean.Realization.Finite.InteriorForceEvaluationCharts

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Original positive compact waist data give a PROVED uniform inverse bound. -/
theorem positiveCompactWaists_inverse_bound {L : Set ℝ} (hL : IsCompact L)
    (hpos : ∀ w ∈ L, 0 < w) :
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ L, |w⁻¹| ≤ B := by
  have hc : ContinuousOn (fun w : ℝ => |w⁻¹|) L := by
    intro w hw
    exact (continuousAt_inv₀ (hpos w hw).ne').abs.continuousWithinAt
  obtain ⟨B,hB⟩ := hL.bddAbove_image hc
  refine ⟨max B 0+1,by positivity,?_⟩
  intro w hw
  exact (hB (mem_image_of_mem _ hw)).trans (by linarith [le_max_left B 0])

/-- Exact shift of the original boundary angular evaluation derivative. -/
theorem boundaryCylinderPolePullback_angular_deriv_shift (c : ℝ)
    (v : AddCircle (2*Real.pi)) (t theta : ℝ) :
    deriv (fun phi : ℝ => boundaryCylinderPolePullback c v t (theta+phi)) 0 =
      deriv (boundaryCylinderPolePullback c v t) theta := by
  have he := congrFun (iteratedDeriv_comp_const_add 1 (boundaryCylinderPolePullback c v t) theta) 0
  simpa only [iteratedDeriv_one,add_zero] using he

variable {I J : Type*} [Fintype I] [Fintype J]
local instance localInstance_4823aac1_1 : DecidableEq I := Classical.decEq I

/-- BOTH COMPLETE original normalized full-force errors have the precise
source rate, with every component and own-waist normalization proved. -/
theorem criticalFullForceResiduals_compact_source_rate
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y))
    {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    {L : Set ℝ} (hL : IsCompact L) (hpos : ∀ w ∈ L, 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      (∀ i, |doublingOffset y i| ≤ M) →
      (∀ i, |doublingFullWeight y i| ≤ W) → (∀ j, |doublingBoundaryWeight y j| ≤ W) →
      |doublingBackground y| ≤ W → (∀ i, doublingFullWeight y i ∈ L) → ∀ i : I,
      |finiteDoublingFullRadialForce d (criticalFiniteDoublingData d y hdom) i-
        (limitingDoublingFullForce y i).re| ≤ C*d*Real.log (1/d) ∧
      |finiteDoublingFullAngularForce d (criticalFiniteDoublingData d y hdom) i+
        (limitingDoublingFullForce y i).im| ≤ C*d*Real.log (1/d) := by
  obtain ⟨B,hB,hinv⟩ := positiveCompactWaists_inverse_bound hL hpos
  obtain ⟨F,hF,hbackground⟩ := upsilon_critical_normalized_derivative_uniform_source_rate hM
  obtain ⟨P,hP,hboundary⟩ := criticalBoundarySourceForce_finite_sum_linear_rate (J := J) hM hW
  obtain ⟨N,hN,hinterior⟩ := criticalInteriorForce_finite_sum_source_rate hK hsep hW
  obtain ⟨S,hS,hself⟩ := criticalSelfForceCorrection_allOrders_source_rate 0
    (isCompact_Icc : IsCompact (Icc (-M) M))
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  let C := (W*F+P+N)*B+S
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [hbackground,hboundary,hinterior,hself,hgeometry M hM,hlog,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hbg hbd hint hselfd hgeom hLd hdpos hdhalf
  intro y hy hdom hoff hfw hbw hback hweights i
  have hd : d ∈ Ioo (0 : ℝ) (1/2) := ⟨hdpos,hdhalf⟩
  have hd0 : 0 < d := hd.1
  have hL : 0 ≤ Real.log (1/d) := by linarith only [hLd]
  have hfar := (hgeom (doublingOffset y i) (hoff i)).1
  have hwpos := hpos _ (hweights i)
  let A := criticalFiniteDoublingData d y hdom
  let t := realizationCriticalHeight d+doublingOffset y i
  let q := fun k => doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)
  let theta := fun j => Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))
  let a := doublingBackground y*(deriv (upsilon (realizationCriticalParameter d)) t/d+1)
  let b := ∑ j, doublingBoundaryWeight y j*deriv (fun s : ℝ =>
    boundaryCylinderPolePullback (realizationCriticalParameter d) (A.boundaryAngle j) s (theta j+0)) t
  let b' := ∑ j, doublingBoundaryWeight y j*deriv (fun phi : ℝ =>
    boundaryCylinderPolePullback (realizationCriticalParameter d) (A.boundaryAngle j) t (theta j+phi)) 0
  let c := ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
    (deriv (fun s : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
      (A.fullPole k) (A.fullPole i).1.2 (s,0)) t-(q k).re)
  let c' := ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
    (deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
      (A.fullPole k) (A.fullPole i).1.2 (t,phi)) 0+(q k).im)
  let e := interiorPoleRadialSelfForce (realizationCriticalParameter d) t-radialW t/2
  have ha : |a| ≤ W*F*d*Real.log (1/d) := by
    have hh := hbg (doublingOffset y i) (hoff i)
    have ht := congrFun (iteratedDeriv_comp_const_add 1 (upsilon (realizationCriticalParameter d))
      (realizationCriticalHeight d)) (doublingOffset y i)
    simp only [iteratedDeriv_one] at ht
    rw [ht] at hh
    dsimp [a,t]
    rw [abs_mul]
    exact (mul_le_mul hback hh (abs_nonneg _) hW).trans_eq (by ring)
  have hbd' := hbd (doublingOffset y i) (hoff i) A.boundaryAngle theta (doublingBoundaryWeight y) hbw
  have hb : |b| ≤ P*d := by simpa only [b,add_zero] using hbd'.1
  have hb' : |b'| ≤ P*d := by
    dsimp only [b']
    simp_rw [boundaryCylinderPolePullback_angular_deriv_shift]
    exact hbd'.2
  have hc : |c| ≤ N*d*Real.log (1/d) := (hint y hy hdom hfw i).1
  have hc' : |c'| ≤ N*d*Real.log (1/d) := (hint y hy hdom hfw i).2
  have he : |e| ≤ S*d*Real.log (1/d) := by
    exact hselfd (doublingOffset y i) (abs_le.mp (hoff i))
  have hi : |(doublingFullWeight y i)⁻¹| ≤ B := hinv _ (hweights i)
  have hrad : finiteDoublingFullRadialForce d A i-(limitingDoublingFullForce y i).re =
      (a+b+c)/doublingFullWeight y i+e :=
    criticalFullRadialForce_error_decomposition hd y hdom (hsep y hy) i hfar hwpos.ne'
  have hang : finiteDoublingFullAngularForce d A i+(limitingDoublingFullForce y i).im =
      (b'+c')/doublingFullWeight y i :=
    criticalFullAngularForce_error_decomposition hd y hdom (hsep y hy) i hfar.le
  have hscale : 0 ≤ d*Real.log (1/d) := by positivity
  have hp : P*d ≤ P*d*Real.log (1/d) := by nlinarith [mul_nonneg hP.le hd.1.le]
  have hnum : |a+b+c| ≤ (W*F+P+N)*d*Real.log (1/d) := by
    have ht1 := abs_add_le (a+b) c
    have ht2 := abs_add_le a b
    nlinarith only [ht1,ht2,ha,hb,hc,hp]
  have hnum' : |b'+c'| ≤ (P+N)*d*Real.log (1/d) := by
    have ht := abs_add_le b' c'
    nlinarith only [ht,hb',hc',hp]
  have hdiv : |(a+b+c)/doublingFullWeight y i| ≤ ((W*F+P+N)*d*Real.log (1/d))*B := by
    rw [div_eq_mul_inv,abs_mul]
    exact mul_le_mul hnum hi (abs_nonneg _) (by positivity)
  have hdiv' : |(b'+c')/doublingFullWeight y i| ≤ ((P+N)*d*Real.log (1/d))*B := by
    rw [div_eq_mul_inv,abs_mul]
    exact mul_le_mul hnum' hi (abs_nonneg _) (by positivity)
  rw [hrad,hang]
  dsimp [C]
  constructor
  · have ht := abs_add_le ((a+b+c)/doublingFullWeight y i) e
    nlinarith only [ht,hdiv,he]
  · have hrest : 0 ≤ (W*F*B+S)*d*Real.log (1/d) := by positivity
    nlinarith only [hdiv',hrest]

/-- Compact ORIGINAL separated positive source data alone supply all
parameter bounds and own-waist inverse bounds for BOTH full-force families. -/
theorem criticalFullForceResiduals_compact_positive_source_rate
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y))
    (hpos : ∀ y ∈ K, ∀ i, 0 < doublingFullWeight y i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      ∀ i : I,
      |finiteDoublingFullRadialForce d (criticalFiniteDoublingData d y hdom) i-
        (limitingDoublingFullForce y i).re| ≤ C*d*Real.log (1/d) ∧
      |finiteDoublingFullAngularForce d (criticalFiniteDoublingData d y hdom) i+
        (limitingDoublingFullForce y i).im| ≤ C*d*Real.log (1/d) := by
  obtain ⟨M,hM,hoff⟩ := finiteRealParameters_compact_bounded hK
    (fun i y => doublingOffset y i) (by intro i; unfold doublingOffset; fun_prop)
  obtain ⟨F,hF,hfull⟩ := finiteRealParameters_compact_bounded hK
    (fun i y => doublingFullWeight y i) (by intro i; unfold doublingFullWeight; fun_prop)
  obtain ⟨B,hB,hboundary⟩ := finiteRealParameters_compact_bounded hK
    (fun j y => doublingBoundaryWeight y j) (by intro j; unfold doublingBoundaryWeight; fun_prop)
  have hc : Continuous (doublingBackground (I := I) (J := J)) := by unfold doublingBackground; fun_prop
  obtain ⟨D,hD⟩ := hK.bddAbove_image hc.continuousOn.abs
  let L := ⋃ i : I, (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) '' K
  have hL : IsCompact L := isCompact_iUnion (fun i => hK.image (by unfold doublingFullWeight; fun_prop))
  have hLpos : ∀ w ∈ L, 0 < w := by
    intro w hw
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hw
    exact hpos y hy i
  have hW : 0 ≤ F+B+max D 0 := by positivity
  obtain ⟨C,hC,hbound⟩ := criticalFullForceResiduals_compact_source_rate hK hsep hM hW hL hLpos
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro y hy hdom i
  apply hd y hy hdom (hoff y hy)
  · intro k; exact (hfull y hy k).trans (by linarith [le_max_right D 0])
  · intro j; exact (hboundary y hy j).trans (by linarith [le_max_right D 0])
  · exact (hD (mem_image_of_mem _ hy)).trans (by linarith [le_max_left D 0])
  · intro k; exact mem_iUnion.mpr ⟨k,mem_image_of_mem _ hy⟩

/-- BOTH normalized full-force output families have the source rate in
STANDARD product/Pi norm on one fixed original constrained-input ball.
Original moving-carrier membership is concluded for every ball point. -/
theorem polygonDoublingFullForce_fixed_ball_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          ‖((criticalDoublingResidualMap d z).2.2.1-
              (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.2.1,
            (criticalDoublingResidualMap d z).2.2.2.1-
              (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).2.2.2.1)‖ ≤
                C*d*Real.log (1/d) := by
  obtain ⟨r,hr,hball⟩ := polygonDoublingInputChart_admissible_closedBall gamma b
  let K := polygonDoublingInputChart gamma b '' Metric.closedBall (0 : DoublingInputVariations gamma b) r
  have hK : IsCompact K := (isCompact_closedBall (0 : DoublingInputVariations gamma b) r).image
    (polygonDoublingInputChart_continuous gamma b)
  have hdata : ∀ y ∈ K, DoublingCoordinatesAdmissible y := by
    rintro y ⟨v,hv,rfl⟩
    apply hball v
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  obtain ⟨C,hC,hbound⟩ := criticalFullForceResiduals_compact_positive_source_rate hK
    (fun y hy => (hdata y hy).2.2.2.1) (fun y hy => (hdata y hy).1.1)
  refine ⟨r,C,hr,hC,?_⟩
  filter_upwards [hbound,admissibleCriticalDoublingCoordinates_eventually hK hdata,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hcarrier hdpos hd1
  intro v hv
  have hvK : polygonDoublingInputChart gamma b v ∈ K :=
    ⟨v,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv,rfl⟩
  obtain ⟨z,hz⟩ := hcarrier _ hvK
  refine ⟨z,hz,?_⟩
  have hzK : z.1 ∈ K := by rw [hz]; exact hvK
  have hd0 : 0 < d := hdpos
  have hL : 0 ≤ Real.log (1/d) := Real.log_nonneg ((le_div_iff₀ hd0).mpr (by linarith))
  have hs : 0 ≤ C*d*Real.log (1/d) := by positivity
  have hforce (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) (i : ZMod gamma) :
      @limitingDoublingFullForce (ZMod gamma) (ZMod b) inferInstance (Classical.decEq _) y i =
      @limitingDoublingFullForce (ZMod gamma) (ZMod b) inferInstance (ZMod.decidableEq gamma) y i :=
    congrArg (fun dec : DecidableEq (ZMod gamma) =>
      @limitingDoublingFullForce (ZMod gamma) (ZMod b) inferInstance dec y i) (Subsingleton.elim _ _)
  rw [← hz,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro i
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    have hh := (hd z.1 hzK z.2.2.2 i.1).1
    rw [hforce] at hh
    exact hh
  · apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro i
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    change |finiteDoublingFullAngularForce d (criticalFiniteDoublingData d z.1 z.2.2.2) i.1-
      -(limitingDoublingFullForce z.1 i.1).im| ≤ _
    rw [sub_neg_eq_add]
    have hh := (hd z.1 hzK z.2.2.2 i.1).2
    rw [hforce] at hh
    exact hh

end SteklovLean.Realization.Finite


