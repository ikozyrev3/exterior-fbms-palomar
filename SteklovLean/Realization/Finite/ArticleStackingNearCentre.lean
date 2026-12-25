module

public import SteklovLean.Realization.Finite.ArticleSheetNearCentre

@[expose] public section

/-! Points of a retained sheet of the stacking near a bridge centre. The frame of a half
bridge is a small rotation of the frame of the boundary point, so the horizontal radius in
the moved frame is still comparable to the distance to the moved centre. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The centre of a half bridge of the stacking. -/
def stackPoint (θ : Real.Angle) (b p : ℝ) : ExteriorAmbient := stackFrame θ b p sphereChartXAxis

/-- The horizontal radius in the vertical chart of a half bridge of the stacking. -/
def stackRadius (θ : Real.Angle) (b p : ℝ) (X : ExteriorAmbient) : ℝ :=
  flatRadius (chartPlane ((stackFrame θ b p).symm X))

theorem recentering_near_identity :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ b p η : ℝ, |b| ≤ η → |p| ≤ η → η < r → ∀ X : ExteriorAmbient,
      ‖X‖ ≤ 2 → ‖articleHalfRecenteringQTranspose b p X-X‖ ≤ K*η := by
  let f : (ℝ × ℝ) × ExteriorAmbient → ExteriorAmbient := fun z =>
    articleHalfRecenteringQTranspose z.1.1 z.1.2 z.2
  have hf : ContDiff ℝ 1 f := articleHalfRecenteringQTranspose_joint_contDiff.of_le (by simp)
  let S : Set ((ℝ × ℝ) × ExteriorAmbient) := closedBall 0 1 ×ˢ closedBall 0 2
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hv : Convex ℝ S := (convex_closedBall _ _).prod (convex_closedBall _ _)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨|C|+1,1,by positivity,one_pos,?_⟩
  intro b p η hb hp hη X hX
  have n1 : ‖((b,p) : ℝ × ℝ)‖ ≤ η := max_le hb hp
  have hη0 : 0 ≤ η := (abs_nonneg b).trans hb
  have m1 : (((b,p) : ℝ × ℝ),X) ∈ S :=
    ⟨by rw [mem_closedBall_zero_iff]; linarith,by rw [mem_closedBall_zero_iff]; exact hX⟩
  have m0 : (((0,0) : ℝ × ℝ),X) ∈ S :=
    ⟨by simp,by rw [mem_closedBall_zero_iff]; exact hX⟩
  have h := hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hf.differentiable one_ne_zero).differentiableAt) hC m0 m1
  have e0 : f (((0,0) : ℝ × ℝ),X) = X := articleHalfRecenteringQTranspose_zero_parameters X
  have e1 : ‖(((b,p) : ℝ × ℝ),X)-(((0,0) : ℝ × ℝ),X)‖ = ‖((b,p) : ℝ × ℝ)‖ := by
    rw [Prod.mk_sub_mk,sub_self,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    congr 1
    simp
  rw [e0,e1] at h
  refine h.trans ?_
  have := le_abs_self C
  have := norm_nonneg ((b,p) : ℝ × ℝ)
  nlinarith [mul_le_mul (by linarith : C ≤ |C|+1) n1 (norm_nonneg _) (by positivity)]

/-- The moved frame differs from the frame of the boundary point by the small rotation. -/
theorem stackFrame_symm (θ : Real.Angle) (b p : ℝ) (X : ExteriorAmbient) :
    (stackFrame θ b p).symm X =
      articleHalfRecenteringQTranspose b p ((halfFrame (4/5) θ).symm X) := by
  unfold stackFrame halfFrame
  rw [Real.Angle.coe_toReal]
  rfl

/-- The comparison near one centre, for a sheet point `X` over `q`. -/
theorem stack_radius_comparison {K r : ℝ}
    (H : ∀ b p η : ℝ, |b| ≤ η → |p| ≤ η → η < r → ∀ X : ExteriorAmbient,
      ‖X‖ ≤ 2 → ‖articleHalfRecenteringQTranspose b p X-X‖ ≤ K*η)
    {θ : Real.Angle} {b p η ρ : ℝ} (hb : |b| ≤ η) (hp : |p| ≤ η) (hη : η < r)
    (hK : K*η ≤ ρ/32) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/8192) :
    ‖stackPoint θ b p-annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ)‖ ≤ ρ/32 ∧
    ∀ (q : stackCylinder) (X : ExteriorAmbient),
      ρ ≤ centreDistance (boundaryCylinderPoint (4/5) θ) q →
      ‖X-annulusCylinderPosition (4/5) q‖ ≤ ρ/16 → ‖X-stackPoint θ b p‖ ≤ 1/8192 →
      0 < ‖X-stackPoint θ b p‖ ∧ ‖X-stackPoint θ b p‖/2 ≤ stackRadius θ b p X ∧
        stackRadius θ b p X ≤ 2*‖X-stackPoint θ b p‖ ∧ ContDiffAt ℝ ∞ (stackRadius θ b p) X ∧
        centreDistance (boundaryCylinderPoint (4/5) θ) q ≤ 1/4096 := by
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hc1 : (4/5:ℝ) < 1 := by norm_num
  let P := annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ)
  let L := (halfFrame (4/5) θ).symm
  let T := (stackFrame θ b p).symm
  let Z := stackPoint θ b p
  have ax : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
  have tilt (X : ExteriorAmbient) (hX : ‖X‖ ≤ 2) : ‖T X-L X‖ ≤ ρ/32 := by
    change ‖(stackFrame θ b p).symm X-_‖ ≤ _
    rw [stackFrame_symm]
    exact (H b p η hb hp hη (L X) (by rw [L.norm_map]; exact hX)).trans hK
  have eZ : T Z = sphereChartXAxis := (stackFrame θ b p).symm_apply_apply _
  have nZ : ‖Z‖ = 1 := by rw [← T.norm_map,eZ,ax]
  have hZP : ‖Z-P‖ ≤ ρ/32 := by
    rw [← (halfFrame_height hc hc1 θ Z).2]
    have h := tilt Z (by linarith)
    rw [eZ,norm_sub_rev] at h
    exact h
  refine ⟨hZP,?_⟩
  intro q X hq hs hX
  let D := centreDistance (boundaryCylinderPoint (4/5) θ) q
  change ρ ≤ D at hq
  change ‖X-Z‖ ≤ _ at hX
  have hD : 0 < D := hρ.trans_le hq
  have eD : ‖annulusCylinderPosition (4/5) q-P‖ = D := by
    rw [← dist_eq_norm,dist_comm]
    rfl
  have t1 := norm_sub_le_norm_sub_add_norm_sub X Z P
  have t2 := norm_sub_le_norm_sub_add_norm_sub (annulusCylinderPosition (4/5) q) X P
  rw [eD,norm_sub_rev _ X] at t2
  have hD1 : D ≤ 1/4096 := by linarith
  have low : 7/8*D ≤ ‖X-Z‖ := by linarith
  have nX : ‖X‖ ≤ 2 := by
    have := norm_le_norm_sub_add X Z
    linarith
  let W := T X
  obtain ⟨e1,_⟩ := halfFrame_height hc hc1 θ X
  have hN : ‖articleAnnulusCylinderNormal (4/5) (boundaryCylinderPoint (4/5) θ)‖ = 1 := by
    have := articleAnnulusCylinderNormal_unit (4/5) (boundaryCylinderPoint (4/5) θ)
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal (4/5) (boundaryCylinderPoint (4/5) θ))]
  have quad : |(L X).ofLp 2| ≤ 3/16*D := by
    change |((halfFrame (4/5) θ).symm X).ofLp 2| ≤ _
    rw [e1]
    have q1 := chord_normal_quadratic hc hc1 stack_neck (boundaryCylinderPoint (4/5) θ) q
      (hD1.trans (by norm_num))
    have q2 := abs_real_inner_le_norm (X-annulusCylinderPosition (4/5) q)
      (articleAnnulusCylinderNormal (4/5) (boundaryCylinderPoint (4/5) θ))
    rw [hN,mul_one] at q2
    have q3 : X-annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ) =
        (X-annulusCylinderPosition (4/5) q)+(annulusCylinderPosition (4/5) q-
          annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ)) := by abel
    rw [q3,inner_add_left]
    refine (abs_add_le _ _).trans ?_
    change |_| ≤ 512*D^2 at q1
    have q4 : 512*D^2 ≤ D/8 := by nlinarith
    linarith
  have e3 : ‖W-sphereChartXAxis‖ = ‖X-Z‖ := by rw [← T.norm_map (X-Z),map_sub,eZ]
  have w2 : |W.ofLp 2| ≤ ‖W-sphereChartXAxis‖/2 := by
    have h1 : |(W-L X).ofLp 2| ≤ ‖W-L X‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W-L X) (2 : Fin 3)
    have h2 := tilt X nX
    change ‖W-L X‖ ≤ _ at h2
    have h3 : W.ofLp 2 = (L X).ofLp 2+(W-L X).ofLp 2 := by simp
    rw [h3,e3]
    refine (abs_add_le _ _).trans ?_
    linarith
  obtain ⟨c1,c2,c3⟩ := half_radius_comparison (by rw [e3]; linarith) w2
  rw [e3] at c1 c2
  have pos : 0 < ‖X-Z‖ := lt_of_lt_of_le (by positivity) low
  refine ⟨pos,c1,c2,?_,hD1⟩
  have c4 : ContDiffAt ℝ ∞ flatRadius (chartPlane W) :=
    flatRadius_contDiffAt (lt_of_lt_of_le (by positivity) c1)
  have c5 : ContDiffAt ℝ ∞ (fun Y => (stackFrame θ b p).symm Y) X :=
    (stackFrame θ b p).symm.toContinuousLinearEquiv.contDiff.contDiffAt
  exact ContDiffAt.comp X (g := flatRadius) c4 (ContDiffAt.comp X (g := chartPlane) c3 c5)

/-- All near-centre facts for the physical stacking. -/
theorem stack_nearCentres (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < M+2 → ∀ j,
        ‖stackPoint (a i j) (o i j) (p i j)-
          annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) (a i j))‖ ≤ ρ/32 ∧
        ∀ k ∈ Finset.Icc 1 (M+2), (i = k-1 ∨ i = k) → ∀ x ∈ stackBase a (M+2) ρ k,
          let X := outerSheet (4/5) (u k) x
          let Z := stackPoint (a i j) (o i j) (p i j)
          let R := stackRadius (a i j) (o i j) (p i j)
          ‖X-Z‖ ≤ 1/8192 → 0 < ‖X-Z‖ ∧ ‖X-Z‖/2 ≤ R X ∧ R X ≤ 2*‖X-Z‖ ∧ ContDiffAt ℝ ∞ R X ∧
            centreDistance (boundaryCylinderPoint (4/5) (a i j)) x ≤ 1/4096 := by
  obtain ⟨K,r,hK,hr,near⟩ := recentering_near_identity
  obtain ⟨ε,κ,hε,hκ,shift⟩ := outer_sheet_shift
  let κ₁ := 1/(32*K)
  have hκ₁ : 0 < κ₁ := by unfold κ₁; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stackFactor_small N M hκ₁,stack_middle_slope N M hd hκ₁,
    stackFactor_small N M (show 0 < κ/16 by positivity),stackFactor_small N M one_pos,
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    h.eventually_lt_const (by positivity : 0 < d/3),h.eventually_lt_const (Real.exp_pos (-12)),
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/8192),hrt.eventually_lt_const hε,
    hrt.eventually_lt_const (show 0 < r/κ₁ by positivity)]
    with τ f1 slope f2 f3 ht ht1 hτd h12 hρ1 hρε hρr
  change 0 < τ at ht
  intro w q z hq hq1 hs sep data α a u o p ρ i hi j
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hlog : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr h12,neg_le_abs (Real.log τ)]
  have ho : |o i j| ≤ κ₁*ρ :=
    (stack_middle_bound hq hq1 ht ht1 hs sep (by linarith) data i hi j).1.trans f1
  have hp : |p i j| ≤ κ₁*ρ := (slope w q z hq hq1 hs sep data i hi j).2
  have hη : κ₁*ρ < r := by
    have := (lt_div_iff₀ hκ₁).mp hρr
    change ρ*κ₁ < r at this
    linarith
  have hKη : K*(κ₁*ρ) ≤ ρ/32 := by
    apply le_of_eq
    unfold κ₁
    field_simp
  obtain ⟨c1,c2⟩ := stack_radius_comparison near (θ := a i j) ho hp hη hKη pos hρ1.le
  refine ⟨c1,?_⟩
  intro k hk hik x hx X Z R hX
  let J : stackMarks (M+2) (stackingHeightSourceCount N) k := ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩
  refine c2 x X (hx J) ?_ hX
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  have hN := stackSize_pos N M
  have mem : x ∈ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
    have hh := stackBase_retained a ht ht1 hlog hx
    have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
      (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    exact ⟨fun hi j => le.trans (hh.1 hi j),fun hi j => le.trans (hh.2 hi j)⟩
  have rel : |u k x| ≤ stackFactor N M τ*‖annulusCylinderPosition (4/5) x‖ :=
    (stack_relative ht ht1.le (by positivity) bm k (ba k hk) x mem).2
  have n0 := norm_nonneg (annulusCylinderPosition (4/5) x)
  have ax : ‖Z‖ = 1 := by
    change ‖stackFrame (a i j) (o i j) (p i j) sphereChartXAxis‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    simp [sphereChartXAxis]
  have low : ‖annulusCylinderPosition (4/5) x‖ ≤ 4 := by
    by_contra! hlt
    have h1 : |u k x| ≤ 1/8192*‖annulusCylinderPosition (4/5) x‖ :=
      rel.trans (mul_le_mul_of_nonneg_right (f3.trans (by linarith)) n0)
    have h2 := outer_flat (u k) x (by linarith)
    have h3 := norm_le_norm_sub_add (annulusCylinderPosition (4/5) x) X
    have h4 := norm_le_norm_sub_add X Z
    rw [norm_sub_rev _ X] at h3
    change ‖X-_‖ = _ at h2
    linarith
  have fin := shift (by norm_num : (0:ℝ) < 4/5) (by norm_num) (show 0 < ρ/4 by positivity)
    (by linarith) (u k) x (by
      refine rel.trans ?_
      have h1 : 0 ≤ κ/16*ρ := by positivity
      calc _ ≤ κ/16*ρ*‖annulusCylinderPosition (4/5) x‖ := mul_le_mul_of_nonneg_right f2 n0
        _ ≤ κ/16*ρ*4 := mul_le_mul_of_nonneg_left low h1
        _ = _ := by ring)
  exact fin.trans_eq (by ring)

end SteklovLean.Realization.Finite.BridgeScale
