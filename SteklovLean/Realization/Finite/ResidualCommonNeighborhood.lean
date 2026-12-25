module

public import SteklovLean.Realization.Finite.ResidualJointNorm

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The complete native boundary height has simultaneous genuine smoothness
and every-order rate on ONE neighborhood, before orders and compact carriers. -/
theorem doublingCompleteBoundaryHeight_open_smooth_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U, ∀ j,
        ContDiffAt ℝ ∞ (doublingCompleteBoundaryHeightError d j) x) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j, ‖iteratedFDeriv ℝ n (doublingCompleteBoundaryHeightError d j) x‖ ≤ C*d := by
  obtain ⟨Q,hQ,hyQ,hdata,hrate⟩ := doublingCompleteBoundaryHeight_open_allOrders_rate y0 hpos hinj
  obtain ⟨V,hV,hyV,hvs,_⟩ := doublingBoundaryWeightedHeight_open_allOrders_rate y0 hinj
  obtain ⟨W,hW,hyW,hws,_⟩ := doublingInteriorBoundaryHeightError_open_allOrders_rate y0
  let U := (Q ∩ V) ∩ W
  refine ⟨U,(hQ.inter hV).inter hW,⟨⟨hyQ,hyV⟩,hyW⟩,?_,?_⟩
  · filter_upwards [hdata,hvs,hws,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hd hv hw hdpos hdhalf
    intro x hx j
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    have hweight : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    have hcs : ContDiffAt ℝ ∞ (doublingBoundarySelfHeightError d j) x := by
      have he : doublingBoundarySelfHeightError d j =
          (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j*
            (d*(realizationCriticalParameter d/(2*criticality (realizationCriticalParameter d))+
              boundaryArticleRegularDiagonal (realizationCriticalParameter d))-realizationCriticalParameter 0/2)) := by
        funext y
        exact congrArg (fun z : ℝ => doublingBoundaryWeight y j*(d*z-realizationCriticalParameter 0/2))
          (boundaryCylinderPoleRegularPart_self_eq hc.1 hc.2 _)
      rw [he]
      exact hweight.mul contDiffAt_const
    have hp := (hd x hx.1.1).1 j
    have hquot : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        2*realizationCriticalParameter d/doublingBoundaryWeight y j) x :=
      contDiffAt_const.div hweight hp.ne'
    have hcl : ContDiffAt ℝ ∞ (doublingBoundaryMatchingLog d j) x :=
      (contDiffAt_const.mul hweight).mul
        (hquot.log (div_ne_zero (mul_ne_zero (by norm_num) hc.1.ne') hp.ne'))
    exact ((((hv j).contDiffAt (hV.mem_nhds hx.1.2)).add
      ((hw j).contDiffAt (hW.mem_nhds hx.2))).add hcs).sub hcl
  · intro K hK hKU n
    exact hrate K hK (fun x hx => (hKU hx).1.1) n

/-- The complete native boundary force has simultaneous genuine smoothness
and every-order rate on ONE original neighborhood. -/
theorem doublingCompleteBoundaryForce_open_smooth_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U, ∀ j,
        ContDiffAt ℝ ∞ (doublingCompleteBoundaryForceError d j) x) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j, ‖iteratedFDeriv ℝ n (doublingCompleteBoundaryForceError d j) x‖ ≤ C*d := by
  obtain ⟨Q,hQ,hyQ,hdata,hrate⟩ := doublingCompleteBoundaryForce_open_allOrders_rate y0 hpos hinj
  obtain ⟨V,hV,hyV,hvs,_⟩ := doublingInteriorBoundaryWeightedForce_open_allOrders_rate y0 hpos
  let U := Q ∩ V
  refine ⟨U,hQ.inter hV,⟨hyQ,hyV⟩,?_,?_⟩
  · filter_upwards [hdata,hvs,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hd hv hdpos hdhalf
    intro x hx j
    have hxgood := hd x hx.1
    exact (doublingBoundaryWeightedForce_contDiffAt ⟨hdpos,hdhalf⟩ x hxgood.1 hxgood.2.1 j).add
      ((hv j).contDiffAt (hV.mem_nhds hx.2))
  · intro K hK hKU n
    exact hrate K hK (fun x hx => (hKU hx).1) n

/-- The FULL independent native error vector has EVERY joint Frechet norm
O(d log(1/d)) on compact subsets of ONE original open neighborhood chosen
BEFORE compact carriers and orders. All five component premises are now
instantiated by their proved native geometric estimates and smoothness. -/
theorem doublingCompleteResidualError_open_allOrders_rate {gamma b : ℕ} [NeZero gamma] [NeZero b]
    (y0 : FiniteDoublingCoordinates (ZMod gamma) (ZMod b))
    (hpos : ∀ i, 0 < doublingFullWeight y0 i) (hbpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (doublingComplexPoint y0))
    (hbinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates (ZMod gamma) (ZMod b)), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U,
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) ∧
        ContDiffAt ℝ ∞ (doublingCompleteResidualError gamma b d) x) ∧
      ∀ K : Set (FiniteDoublingCoordinates (ZMod gamma) (ZMod b)), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingCompleteResidualError gamma b d) x‖ ≤ C*(d*Real.log (1/d)) := by
  obtain ⟨H,hH,hyH,hgoodH,hsH,hrH⟩ := doublingCompleteFullHeight_open_allOrders_rate y0 hpos hinj
  obtain ⟨R,hR,hyR,hgoodR,hsR,hrR⟩ := doublingCompleteFullForceError_open_allOrders_rate true y0 hpos hinj
  obtain ⟨A,hA,hyA,hgoodA,hsA,hrA⟩ := doublingCompleteFullForceError_open_allOrders_rate false y0 hpos hinj
  obtain ⟨B,hB,hyB,hsB,hrB⟩ := doublingCompleteBoundaryHeight_open_smooth_rate y0 hbpos hbinj
  obtain ⟨F,hF,hyF,hsF,hrF⟩ := doublingCompleteBoundaryForce_open_smooth_rate y0 hbpos hbinj
  let U := ((H ∩ R) ∩ (A ∩ B)) ∩ F
  have hU : IsOpen U := ((hH.inter hR).inter (hA.inter hB)).inter hF
  refine ⟨U,hU,⟨⟨⟨hyH,hyR⟩,hyA,hyB⟩,hyF⟩,?_,?_⟩
  · filter_upwards [hsH,hsR,hsA,hsB,hsF] with d hh hr ha hb hf
    intro x hx
    exact ⟨(hh x hx.1.1.1).1,doublingCompleteResidualError_contDiffAt d x
      (hh x hx.1.1.1).2 (hb x hx.1.2.2) (hr x hx.1.1.2).2 (ha x hx.1.2.1).2 (hf x hx.2)⟩
  · intro K hK hKU n
    obtain ⟨Ch,hCh,hh⟩ := hrH K hK (fun x hx => (hKU hx).1.1.1) n
    obtain ⟨Cr,hCr,hr⟩ := hrR K hK (fun x hx => (hKU hx).1.1.2) n
    obtain ⟨Ca,hCa,ha⟩ := hrA K hK (fun x hx => (hKU hx).1.2.1) n
    obtain ⟨Cb,hCb,hb⟩ := hrB K hK (fun x hx => (hKU hx).1.2.2) n
    obtain ⟨Cf,hCf,hf⟩ := hrF K hK (fun x hx => (hKU hx).2) n
    let C := Ch+Cr+Ca+Cb+Cf
    have hC : 0 < C := by dsimp [C]; positivity
    have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
      filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
      rw [one_div,Real.log_inv]; linarith
    refine ⟨C,hC,?_⟩
    filter_upwards [hh,hr,ha,hb,hf,hsH,hsR,hsA,hsB,hsF,hlog,
      realizationCriticalErrorScale_eventually_nonneg,self_mem_nhdsWithin]
      with d hhd hrd had hbd hfd hhsm hrsm hasm hbsm hfsm hld hscale hdpos
    intro x hx
    have hsmall (a : ℝ) (hac : a ≤ C) : a*(d*Real.log (1/d)) ≤ C*(d*Real.log (1/d)) :=
      mul_le_mul_of_nonneg_right hac hscale
    have hlinear (a : ℝ) (hap : 0 ≤ a) (hac : a ≤ C) : a*d ≤ C*(d*Real.log (1/d)) := by
      have he := mul_le_mul_of_nonneg_left hld (mul_nonneg hap (show 0 ≤ d from le_of_lt hdpos))
      exact (show a*d ≤ a*(d*Real.log (1/d)) by simpa only [mul_one,mul_assoc] using he).trans (hsmall a hac)
    apply doublingCompleteResidualError_iteratedFDeriv_norm_le d n x
      (hhsm x (hKU hx).1.1.1).2 (hbsm x (hKU hx).1.2.2)
      (hrsm x (hKU hx).1.1.2).2 (hasm x (hKU hx).1.2.1).2 (hfsm x (hKU hx).2)
      (mul_nonneg hC.le hscale)
    · intro i
      exact (hhd x hx i).trans (by
        have he := hsmall Ch (by dsimp [C]; linarith)
        simpa only [mul_assoc] using he)
    · intro j
      exact (hbd x hx j).trans (hlinear Cb hCb.le (by dsimp [C]; linarith))
    · intro i
      exact (hrd x hx i).trans (hsmall Cr (by dsimp [C]; linarith))
    · intro i
      exact (had x hx i).trans (hsmall Ca (by dsimp [C]; linarith))
    · intro j
      exact (hfd x hx j).trans (hlinear Cf hCf.le (by dsimp [C]; linarith))

/-- ONE fixed closed ball of the ORIGINAL constrained input chart supports
the actual moving native residual, exact error-vector equality, genuine
joint smoothness and EVERY joint operator source rate. The radius is
chosen before orders; all carriers are conclusions, not rate assumptions. -/
theorem polygonDoublingResidual_fixed_ball_allOrders_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          doublingCompleteResidualError gamma b d (polygonDoublingInputChart gamma b v) =
            criticalDoublingResidualMap d z-
              limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)) ∧
        ContDiffAt ℝ ∞ (fun w => doublingCompleteResidualError gamma b d
          (polygonDoublingInputChart gamma b w)) v) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
          ‖iteratedFDeriv ℝ n (fun w => doublingCompleteResidualError gamma b d
            (polygonDoublingInputChart gamma b w)) v‖ ≤ C*(d*Real.log (1/d)) := by
  have hpoly := regularPolygonDoublingCoordinates_admissible gamma b
  obtain ⟨U,hU,hyU,hsmooth,hrate⟩ := doublingCompleteResidualError_open_allOrders_rate
    (regularPolygonDoublingCoordinates gamma b) hpoly.1.1 hpoly.1.2 hpoly.2.2.2.1 hpoly.2.2.2.2
  have hchart0 : polygonDoublingInputChart gamma b (0 : DoublingInputVariations gamma b) ∈ U := by
    rw [polygonDoublingInputChart_zero]; exact hyU
  have hnear := (polygonDoublingInputChart_continuous gamma b).continuousAt.eventually (hU.mem_nhds hchart0)
  obtain ⟨epsilon,hepsilon,hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨r0,hr0,hcarrier⟩ := polygonDoublingInputChart_eventually_map_ball gamma b
  let r := min (epsilon/2) r0
  have hr : 0 < r := lt_min (by positivity) hr0
  let K := polygonDoublingInputChart gamma b '' Metric.closedBall (0 : DoublingInputVariations gamma b) r
  have hK : IsCompact K := (isCompact_closedBall (0 : DoublingInputVariations gamma b) r).image
    (polygonDoublingInputChart_continuous gamma b)
  have hmem (v : DoublingInputVariations gamma b) (hv : ‖v‖ ≤ r) : polygonDoublingInputChart gamma b v ∈ K :=
    mem_image_of_mem _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hv)
  have hKU : K ⊆ U := by
    rintro x ⟨v,hv,rfl⟩
    apply hball
    change dist v 0 < epsilon
    rw [dist_zero_right]
    have hv' : ‖v‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
    have he := min_le_left (epsilon/2) r0
    dsimp [r] at hv'
    linarith
  let L : DoublingInputVariations gamma b →L[ℝ] FiniteDoublingCoordinates (ZMod gamma) (ZMod b) :=
    LinearMap.toContinuousLinearMap (doublingInputEmbedding gamma b)
  let a := regularPolygonDoublingCoordinates gamma b
  have heq (v : DoublingInputVariations gamma b) : polygonDoublingInputChart gamma b v = a+L v :=
    polygonDoublingInputChart_eq_add gamma b v
  have hchart : ContDiff ℝ ∞ (polygonDoublingInputChart gamma b) := by
    have hh : polygonDoublingInputChart gamma b = (fun v => a+L v) := funext heq
    rw [hh]
    exact contDiff_const.add L.contDiff
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [hcarrier,hsmooth] with d hd hs
    intro v hv
    obtain ⟨z,hz⟩ := hd v (hv.trans (min_le_right _ _))
    have hm := hKU (hmem v hv)
    have hf := hs (polygonDoublingInputChart gamma b v) hm
    refine ⟨⟨z,hz,?_⟩,hf.2.comp v hchart.contDiffAt⟩
    have hfar : ∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset z.1 i := by
      simpa only [hz] using hf.1
    have hh := doublingCompleteResidualError_eq_native z hfar
    simpa only [hz] using hh
  · intro n
    obtain ⟨C,hC,hbound⟩ := hrate K hK hKU n
    refine ⟨C*(‖L‖^n+1),by positivity,?_⟩
    filter_upwards [hbound,hsmooth,realizationCriticalErrorScale_eventually_nonneg] with d hd hs hscale
    intro v hv
    have hf : ContDiffAt ℝ ∞ (doublingCompleteResidualError gamma b d) (a+L v) := by
      rw [← heq]
      exact (hs _ (hKU (hmem v hv))).2
    have hp := affineLinearPullback_iteratedFDeriv_norm_bound_at L a n v hf
    have hm := mul_le_mul_of_nonneg_right (hd _ (hmem v hv)) (pow_nonneg (norm_nonneg L) n)
    rw [← heq] at hp
    have hh := hp.trans hm
    have hfun : (fun w => doublingCompleteResidualError gamma b d (polygonDoublingInputChart gamma b w)) =
        (fun w => doublingCompleteResidualError gamma b d (a+L w)) := by
      funext w; rw [heq]
    rw [hfun]
    have hnonneg := mul_nonneg hC.le hscale
    nlinarith only [hh,hnonneg]


end SteklovLean.Realization.Finite


