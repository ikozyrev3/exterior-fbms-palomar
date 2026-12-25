module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import SteklovLean.Realization.Finite.ArticleStackingEdgeSeparation
public import SteklovLean.Realization.Finite.ArticleStackingSphereSlice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The bridge patches of the stacking meet the cut sheets exactly in their two
outer arcs. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

private abbrev Plane := ℝ × ℝ

/-- A patch point in the chart of its mark: it is close to the mark, its chart
coordinates are recovered by the cut frame, and it is either strictly inside the
cut radius or on one of the outer graphs. -/
def patchPoint (D : StackHalfBridge) (ρ H : ℝ) (θ : Real.Angle) (b p : ℝ) (X : ExteriorAmbient) :
    Prop :=
  ‖X - boundaryCentre θ‖ ≤ 15*ρ ∧ |stackCutHeight θ b p X| ≤ H ∧
    0 ≤ (stackCollarCoord θ b p X).1 ∧
    (stackCollarCoord θ b p X).1^2 + (stackCollarCoord θ b p X).2^2 ≤ (4*ρ)^2 ∧
    ((stackCollarCoord θ b p X).1^2 + (stackCollarCoord θ b p X).2^2 = (4*ρ)^2 →
      ∃ sign : ℝ, |sign| = 1 ∧ X = stackFrame θ b p (sphereChart
        (articlePregluingVerticalGraphPoint (D.outer sign) (stackCollarCoord θ b p X))))

theorem patchPoint_of_heights :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {D : StackHalfBridge} {ρ H b p : ℝ}, 0 < ρ → ρ ≤ 1/40 → H ≤ ρ →
      |b| ≤ κ*ρ → |p| ≤ κ*ρ → D.patchHeights ρ H → ∀ (θ : Real.Angle),
      ∀ X ∈ D.patch ρ θ b p, patchPoint D ρ H θ b p X := by
  obtain ⟨κ,hκ,axis⟩ := stackFrame_axis_centre
  refine ⟨κ,hκ,?_⟩
  intro D ρ H b p hρ hρ1 hH hb hp h θ X hX
  obtain ⟨Z,hZ,rfl⟩ := hX
  obtain ⟨Y,rfl,y0,yr,y2,ye⟩ := h Z hZ
  have hn : ‖Y‖ ≤ 5*ρ := by
    have h1 := sphereChart_norm_sq_coords Y
    have h2 : Y.ofLp 2 ^ 2 ≤ ρ^2 := sq_le_sq' (by linarith [(abs_le.mp y2).1])
      ((abs_le.mp y2).2.trans hH)
    exact le_of_sq_le_sq (by nlinarith) (by positivity)
  have hY : ‖Y‖ < 1 := by linarith
  have hinv : sphereChartInverse (stackCutFrame θ b p (stackFrame θ b p (sphereChart Y))) = Y := by
    rw [stackCutFrame_frame,sphereChartInverse_leftInverse _ hY]
  have e0 : (stackCollarCoord θ b p (stackFrame θ b p (sphereChart Y))).1 = Y.ofLp 0 :=
    congrArg (fun W : ExteriorAmbient => W.ofLp 0) hinv
  have e1 : (stackCollarCoord θ b p (stackFrame θ b p (sphereChart Y))).2 = Y.ofLp 1 :=
    congrArg (fun W : ExteriorAmbient => W.ofLp 1) hinv
  have e2 : stackCutHeight θ b p (stackFrame θ b p (sphereChart Y)) = Y.ofLp 2 :=
    congrArg (fun W : ExteriorAmbient => W.ofLp 2) hinv
  refine ⟨?_,by rw [e2]; exact y2,by rw [e0]; exact y0,by rw [e0,e1]; exact yr,fun e => ?_⟩
  · have h2 := sphereChart_distance_xAxis_le_two_norm (Y := Y) (by linarith)
    have h3 : ‖stackFrame θ b p (sphereChart Y) - stackFrame θ b p sphereChartXAxis‖ ≤ 10*ρ := by
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      linarith
    linarith [norm_sub_le_norm_sub_add_norm_sub (stackFrame θ b p (sphereChart Y))
      (stackFrame θ b p sphereChartXAxis) (boundaryCentre θ),axis hρ (by linarith) hb hp θ]
  · rw [e0,e1] at e
    obtain ⟨sign,hs,ho⟩ := ye e
    refine ⟨sign,hs,?_⟩
    congr 2
    have ec : stackCollarCoord θ b p (stackFrame θ b p (sphereChart Y)) =
        (Y.ofLp 0,Y.ofLp 1) := Prod.ext e0 e1
    rw [ec]
    ext i
    fin_cases i
    · simp [articlePregluingVerticalGraphPoint]
    · simp [articlePregluingVerticalGraphPoint]
    · simp [articlePregluingVerticalGraphPoint,ho]

/-- The outer arcs of a patch, placed in the ambient space. -/
def StackHalfBridge.arc (D : StackHalfBridge) (ρ : ℝ) (θ : Real.Angle) (b p sign : ℝ)
    (φ : coreAngles) : ExteriorAmbient := stackFrame θ b p (outerArc ρ (D.outer sign) φ)

/-- The patch as a rectangle map. -/
def StackHalfBridge.map (D : StackHalfBridge) (ρ : ℝ) (θ : Real.Angle) (b p : ℝ) : RectMap :=
  fun t => stackFrame θ b p (D.rectangle ρ t)

theorem StackHalfBridge.map_range (D : StackHalfBridge) (ρ : ℝ) (θ : Real.Angle) (b p : ℝ) :
    range (D.map ρ θ b p) = D.patch ρ θ b p := range_comp _ _

theorem StackHalfBridge.map_embedding (D : StackHalfBridge) {ρ : ℝ} (θ : Real.Angle) (b p : ℝ)
    (h : D.valid ρ) : IsClosedEmbedding (D.map ρ θ b p) :=
  (stackFrame θ b p).toHomeomorph.isClosedEmbedding.comp h.2.2.2

theorem StackHalfBridge.map_ends (D : StackHalfBridge) {ρ : ℝ} (hρ : 0 < ρ) (θ : Real.Angle)
    (b p : ℝ) : startEdge (D.map ρ θ b p) = D.arc ρ θ b p (-1) ∧
      endEdge (D.map ρ θ b p) = D.arc ρ θ b p 1 := by
  obtain ⟨h0,h1⟩ := extendedRectangle_ends D.B D.gap D.outer D.χ D.a D.k D.c hρ
  constructor <;> funext φ
  · exact congrArg (stackFrame θ b p) (congrFun h0 φ)
  · exact congrArg (stackFrame θ b p) (congrFun h1 φ)

/-- A patch point at the cut radius lies on one of the outer arcs. -/
theorem patchPoint.on_arc {D : StackHalfBridge} {ρ H b p : ℝ} {θ : Real.Angle}
    {X : ExteriorAmbient} (hρ : 0 < ρ) (h : patchPoint D ρ H θ b p X)
    (hr : (4*ρ)^2 ≤ (stackCollarCoord θ b p X).1^2 + (stackCollarCoord θ b p X).2^2) :
    X ∈ range (D.arc ρ θ b p 1) ∪ range (D.arc ρ θ b p (-1)) := by
  obtain ⟨_,_,y0,yr,ye⟩ := h
  have e := le_antisymm yr hr
  obtain ⟨sign,hs,hX⟩ := ye e
  have hy : stackCollarCoord θ b p X ∈ collarArc ρ := by
    refine ⟨y0,?_⟩
    change Real.sqrt _ = 4*ρ
    rw [e,Real.sqrt_sq (by positivity)]
  rw [← collarRay_range hρ] at hy
  obtain ⟨φ,hφ⟩ := hy
  have : D.arc ρ θ b p sign φ = X := by
    rw [hX]
    change stackFrame θ b p (sphereChart (articlePregluingVerticalGraphPoint (D.outer sign)
      (collarRay ρ φ))) = _
    rw [hφ]
  rcases (abs_eq zero_le_one).mp hs with rfl|rfl
  · exact Or.inl ⟨φ,this⟩
  · exact Or.inr ⟨φ,this⟩

/-- A sheet point close to a mark comes from a base point close to that mark. -/
theorem stack_point_near_mark (n : ℕ → ℕ) (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackBase a (m+2) ρ k, ∀ θ : Real.Angle,
        ‖outerSheet (4/5) (u k) x - boundaryCentre θ‖ ≤ 15*ρ →
        centreDistance (boundaryCylinderPoint (4/5) θ) x ≤ 31/2*ρ ∧ |u k x| ≤ κ*ρ := by
  obtain ⟨κ₁,C,hκ₁,hC,shift⟩ := stack_relative_shift
  let η := min (κ/4) (min κ₁ (1/(8*C)))
  have hη : 0 < η := by unfold η; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stackFactor_small n m hη,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-12)),
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/40)]
    with τ small ht ht1 hlog hρ1
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u ρ k hk x hx θ hθ
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/40 at hρ1
  have et := stacking_exp_neg_abs_log τ ht ht1
  have hl : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
  have sub := stackBase_retained a ht ht1 hl hx
  have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
    et.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have keep : x ∈ stackRetained (m+2) (stackingHeightSourceCount n) a τ k :=
    ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs et data
  have := stackSize_pos n m
  let P := annulusCylinderPosition (4/5) x
  have b0 : |u k x| ≤ η*ρ*‖P‖ :=
    (stack_relative ht ht1.le (by positivity) bm k (ba k hk) _ keep).2.trans
      (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have e1 : η*ρ ≤ κ₁ := by
    have : η ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
    calc η*ρ ≤ η*1 := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ ≤ κ₁ := by linarith
  have sh := shift (u k) x (b0.trans (mul_le_mul_of_nonneg_right e1 (norm_nonneg _)))
  change ‖outerSheet (4/5) (u k) x - P‖ ≤ _ at sh
  have e2 : C*η ≤ 1/8 := by
    have : η ≤ 1/(8*C) := (min_le_right _ _).trans (min_le_right _ _)
    calc C*η ≤ C*(1/(8*C)) := mul_le_mul_of_nonneg_left this hC.le
      _ = 1/8 := by field_simp
  have e3 : C*|u k x| ≤ 1/8*(ρ*‖P‖) := by
    calc C*|u k x| ≤ C*(η*ρ*‖P‖) := mul_le_mul_of_nonneg_left b0 hC.le
      _ = C*η*(ρ*‖P‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (by positivity)
  have hc : ‖boundaryCentre θ‖ = 1 := stack_centre_unit θ
  have hP : ‖P‖ ≤ 2 := by
    have h1 := norm_sub_norm_le P (outerSheet (4/5) (u k) x)
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (outerSheet (4/5) (u k) x) (boundaryCentre θ)
    have h3 : ρ*‖P‖ ≤ 1/40*‖P‖ := mul_le_mul_of_nonneg_right hρ1.le (norm_nonneg _)
    linarith
  have h4 : ρ*‖P‖ ≤ ρ*2 := mul_le_mul_of_nonneg_left hP pos.le
  constructor
  · change dist (boundaryCentre θ) P ≤ _
    rw [dist_comm,dist_eq_norm]
    have h5 := norm_sub_le_norm_sub_add_norm_sub P (outerSheet (4/5) (u k) x) (boundaryCentre θ)
    rw [norm_sub_rev P (outerSheet (4/5) (u k) x)] at h5
    linarith
  · have : η ≤ κ/4 := min_le_left _ _
    calc |u k x| ≤ η*(ρ*‖P‖) := b0.trans_eq (by ring)
      _ ≤ κ/4*(ρ*2) := mul_le_mul this h4 (by positivity) (by positivity)
      _ ≤ κ*ρ := by nlinarith [mul_pos hκ pos]

/-- Consecutive reference heights are separated by more than any multiple of
`τ`, and the half gaps are small against `√τ`. -/
theorem stack_gaps_large (n : ℕ → ℕ) (m : ℕ) {q C T e : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hT : 0 < T) (he : 0 < e) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput n m), ‖z.2.2‖ < C →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      ∀ r : Fin (m+1), T*τ < stackingHalfGapHeight α (r.val+1) ∧
        stackingHalfGapHeight α (r.val+1) + T*τ ≤ e*Real.sqrt τ := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  have hlogt : Tendsto (fun t => Real.log t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have hqm : 0 < q^m := by positivity
  filter_upwards [self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(C+1+T/q^m)),
    (hlogt.abs).eventually_lt_const (show |(0:ℝ)| < e/2 by rw [abs_zero]; positivity),
    hrt.eventually_lt_const (by positivity : 0 < e/(2*(C+T)))] with τ ht hlog hl hρ
  change 0 < τ at ht
  intro v z hz data α r
  let s := |Real.log τ|
  let ρ := Real.sqrt τ
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have e1 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have quot : 0 < T/q^m := by positivity
  have hs : C+1+T/q^m ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
  obtain ⟨h1,h2⟩ := stack_half_height hq ht hz data r
  constructor
  · refine lt_of_lt_of_le ?_ h1
    have a1 := (div_lt_iff₀ hqm).mp (show T/q^m < s-C by linarith)
    have a2 : q^m ≤ q^r.val := pow_le_pow_of_le_one hq.le hq1 (by omega)
    calc T*τ < (s-C)*q^m*τ := mul_lt_mul_of_pos_right a1 ht
      _ = τ*q^m*(s-C) := by ring
      _ ≤ τ*q^r.val*(s-C) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left a2 ht.le) (by linarith)
  · have a1 : stackingHalfGapHeight α (r.val+1) ≤ τ*(s+C) := by
      refine h2.trans ?_
      have a2 : q^r.val ≤ 1 := pow_le_one₀ hq.le hq1
      have a3 : 0 ≤ τ*(s+C) := by positivity
      change τ*q^r.val*(s+C) ≤ _
      linarith [mul_le_mul_of_nonneg_left a2 a3]
    have a2 : s*ρ < e/2 := by
      have : |Real.log τ * Real.sqrt τ| = s*ρ := by rw [abs_mul,abs_of_pos pos]
      rwa [this] at hl
    have a3 : (C+T)*ρ < e/2 := by
      have := (lt_div_iff₀ (by positivity)).mp hρ
      change ρ*(2*(C+T)) < e at this
      linarith
    calc _ ≤ τ*(s+C) + T*τ := by linarith
      _ = (s*ρ + (C+T)*ρ)*ρ := by rw [← e1]; ring
      _ ≤ e*ρ := mul_le_mul_of_nonneg_right (by linarith) pos.le

/-- A bridge patch misses all non-adjacent cut sheets. -/
theorem stack_patches_miss (N : ℕ → ℕ) (M : ℕ) {q C d A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < M+2 → ∀ j, ∀ D : StackHalfBridge,
        D.patchHeights ρ (stackingHalfGapHeight α i + A*τ) →
        (∀ X ∈ D.patch ρ (a i j) (o i j) (p i j),
          patchPoint D ρ (stackingHalfGapHeight α i + A*τ) (a i j) (o i j) (p i j) X) ∧
        ∀ k ∈ Finset.Icc 1 (M+2), k ≠ i → k ≠ i+1 →
          Disjoint (D.patch ρ (a i j) (o i j) (p i j))
            (outerSheet (4/5) (u k) '' stackBase a (M+2) ρ k) := by
  obtain ⟨κ,hκ,points⟩ := patchPoint_of_heights
  obtain ⟨ε₃,C₃,hε₃,hC₃,second⟩ := stackCutHeight_second
  let κ' := min 1 κ
  have hκ' : 0 < κ' := by unfold κ'; positivity
  have E := rimError_nonneg N M d
  have E' : 0 ≤ markError N M d := by unfold markError; positivity
  let T₀ := A + markError N M d + C₃*384^2 + 2*rimError N M d + 1
  have hT₀ : 0 < T₀ := by unfold T₀; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stackFactor_small N M hκ',stack_middle_slope N M hd hκ',
    stack_point_near_mark N M one_pos,stack_collar_bounds N M (C := C) hq hq1 hd,
    stack_background_variation N M,stack_gaps_large N M (T := T₀) (e := 1) hq hq1 hC hT₀ one_pos,
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(10*C+13)),
    h.eventually_lt_const (by positivity : 0 < d/3),
    hr.eventually_lt_const (by positivity : 0 < ε₃/384),
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/40)]
    with τ small slope near' collar back gaps ht ht1 hlog hτd hρ3 hρ1
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ i hi j D heights
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hsq : ρ^2 = τ := Real.sq_sqrt ht.le
  let s := |Real.log τ|
  have hs : 10*C+13 ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
  have hzs : ‖z.2.2‖ < s := by linarith
  have κ1 : κ'*ρ ≤ ρ := mul_le_of_le_one_left pos.le (min_le_left _ _)
  have κ2 : κ'*ρ ≤ κ*ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le
  have ho : |o i j| ≤ κ'*ρ :=
    (stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data i hi j).1.trans small
  have hp : |p i j| ≤ κ'*ρ := (slope w q z hq hq1 hzs sep data i hi j).2
  have gap := gaps w z hz data
  have hH : stackingHalfGapHeight α i + A*τ ≤ ρ := by
    obtain ⟨r,rfl⟩ : ∃ r, i = r+1 := ⟨i-1,by omega⟩
    have h1 := (gap ⟨r,by omega⟩).2
    change stackingHalfGapHeight α (r+1) + T₀*τ ≤ 1*ρ at h1
    have h3 : A ≤ T₀ := by
      have : 0 ≤ C₃*384^2 := by positivity
      unfold T₀
      linarith
    have h2 : A*τ ≤ T₀*τ := mul_le_mul_of_nonneg_right h3 ht.le
    linarith
  have pts := points pos hρ1.le hH (ho.trans κ2) (hp.trans κ2) heights (a i j)
  refine ⟨pts,fun k hk hki hki' => ?_⟩
  rw [disjoint_left]
  rintro X hX ⟨x,hx,rfl⟩
  obtain ⟨hn,hh,_⟩ := pts _ hX
  obtain ⟨hcd,hux⟩ := near' w q z hq hq1 hzs data k hk x hx (a i j) hn
  change centreDistance _ _ ≤ 31/2*ρ at hcd
  have hlift : ‖collarLift (a i j) x‖ ≤ 384*ρ := by
    linarith [collarLift_le_distance stack_neck (a i j) x]
  have hx1 : (x.1 : ℝ) - Real.artanh (4/5) ≤ 384*ρ := by
    have h2 := (norm_fst_le (collarLift (a i j) x)).trans hlift
    change |(x.1 : ℝ) - Real.artanh (4/5)| ≤ _ at h2
    exact (le_abs_self _).trans h2
  have sec := second (a i j) (o i j) (p i j) (384*ρ) x (u k)
    (by change ρ < ε₃/384 at hρ3; linarith) (by linarith) (by linarith) hlift
    (by rw [one_mul] at hux; change |u k x| ≤ ρ at hux; linarith)
  rw [show C₃*(384*ρ)^2 = C₃*384^2*τ by rw [mul_pow,hsq]; ring] at sec
  have mean' := abs_le.mp
    (stack_mark_levels hq hq1 ht hd hz (by change 10*C < s; linarith) sep data i hi j).1
  change _ ≤ o i j - (α i + α (i+1))/2 ∧ o i j - (α i + α (i+1))/2 ≤ _ at mean'
  have sec' := abs_le.mp sec
  have y2' := abs_le.mp hh
  have hhalf : stackingHalfGapHeight α i = (α (i+1) - α i)/2 := rfl
  have hn0 (r : Fin (M+1)) : 0 ≤ stackingHalfGapHeight α (r.val+1) :=
    (by positivity : 0 ≤ T₀*τ).trans (gap r).1.le
  obtain ⟨rl,ru⟩ := collar w z hz sep data k hk x hx τ (back w q z hq hq1 hzs data k hk x hx1)
  obtain ⟨k1,k2⟩ := Finset.mem_Icc.mp hk
  have eT : T₀*τ = A*τ + markError N M d*τ + C₃*384^2*τ + 2*rimError N M d*τ + τ := by
    unfold T₀
    ring
  rcases lt_or_gt_of_ne hki with hlt|hgt
  · have H := ru (by omega)
    have mono := stack_levels_mono (n := N) hn0 (by omega : 1 ≤ k+1) (by omega : k+1 ≤ i) (by omega)
    have h1 := (gap ⟨k-1,by omega⟩).1
    change _ < stackingHalfGapHeight α (k-1+1) at h1
    rw [Nat.sub_add_cancel k1] at h1
    change u k x ≤ α (k+1) - stackingHalfGapHeight α k + _ + τ at H
    linarith
  · have H := rl (by omega)
    have mono := stack_levels_mono (n := N) hn0 (by omega : 1 ≤ i+1) (by omega : i+1 ≤ k-1)
      (by omega)
    have h1 := (gap ⟨k-2,by omega⟩).1
    change _ < stackingHalfGapHeight α (k-2+1) at h1
    rw [show k-2+1 = k-1 by omega] at h1
    change α (k-1) + stackingHalfGapHeight α (k-1) - _ - τ ≤ u k x at H
    linarith

/-- The outer arc over a sheet graph lies on the cut sheet. -/
theorem stackSheetGraph.arc_mem {ell k : ℕ} {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {o s : (i : ℕ) → Fin (n i) → ℝ} {ρ : ℝ} {f : stackCylinder → ℝ} (J : stackMarks ell n k)
    {g : Plane → stackCylinder} {D : StackHalfBridge} {sign : ℝ} (hρ : 0 < ρ)
    (G : stackSheetGraph (a J.1.val.val J.2) (o J.1.val.val J.2) (s J.1.val.val J.2) ρ f
      (stackBase a ell ρ k) g (D.outer sign))
    (sep : ∀ l, l ≠ J → 31*ρ ≤ centreDistance (stackCentre a l) (stackCentre a J)) :
    range (D.arc ρ (a J.1.val.val J.2) (o J.1.val.val J.2) (s J.1.val.val J.2) sign) ⊆
      outerSheet (4/5) f '' stackCut a o s ell ρ k f := by
  rintro _ ⟨φ,rfl⟩
  have hy := collarRay_mem hρ φ
  have hr : (4*ρ)^2 ≤ (collarRay ρ φ).1^2 + (collarRay ρ φ).2^2 := by
    refine le_of_eq ?_
    simp only [collarRay,ray]
    linear_combination -(4*ρ)^2 * Real.cos_sq_add_sin_sq φ.val
  exact ⟨g (collarRay ρ φ),G.cut_mem hρ sep hy hr,(G.graph _ hy).symm⟩

theorem StackHalfBridge.arc_subset (D : StackHalfBridge) {ρ : ℝ} (hρ : 0 < ρ) (θ : Real.Angle)
    (b p : ℝ) : range (D.arc ρ θ b p (-1)) ⊆ D.patch ρ θ b p ∧
      range (D.arc ρ θ b p 1) ⊆ D.patch ρ θ b p := by
  obtain ⟨h0,h1⟩ := D.map_ends hρ θ b p
  rw [← h0,← h1,← D.map_range]
  exact ⟨range_subset_iff.mpr fun _ => mem_range_self _,
    range_subset_iff.mpr fun _ => mem_range_self _⟩

/-- A bridge patch meets its two neighbouring cut sheets exactly in its outer
arcs. -/
theorem stack_patch_sheets (N : ℕ → ℕ) (M : ℕ) {q C d A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p (M+2) ρ k (u k)
      (∀ k ∈ Finset.Icc 1 (M+2), ∀ l ∈ Finset.Icc 1 (M+2), k ≠ l →
        Disjoint (sheet k) (sheet l)) ∧
      ∀ i, 0 < i ∧ i < M+2 → ∀ j, ∀ (D : StackHalfBridge) (g₁ g₂ : Plane → stackCylinder),
        D.patchHeights ρ (stackingHalfGapHeight α i + A*τ) →
        stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
          (D.outer (-1)) →
        stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
          (D.outer 1) →
        D.patch ρ (a i j) (o i j) (p i j) ∩ sheet i =
          range (D.arc ρ (a i j) (o i j) (p i j) (-1)) ∧
        D.patch ρ (a i j) (o i j) (p i j) ∩ sheet (i+1) =
          range (D.arc ρ (a i j) (o i j) (p i j) 1) ∧
        ∀ k ∈ Finset.Icc 1 (M+2), k ≠ i → k ≠ i+1 →
          Disjoint (D.patch ρ (a i j) (o i j) (p i j)) (sheet k) := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_patches_miss N M hq hq1 hC hd hA,
    stackCut_geometry (E := Empty) (C := C) N M hq hq1 hd,
    stack_point_near_mark N M one_pos,stackFactor_small N M one_pos,self_mem_nhdsWithin,
    h.eventually_lt_const one_pos,h.eventually_lt_const (by positivity : 0 < d/3),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C),
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/40),
    hr.eventually_lt_const (by positivity : 0 < d/200)]
    with τ miss geom near' small ht ht1 hτd hlog hρ1 hρd
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ sheet
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/40 at hρ1
  change ρ < d/200 at hρd
  have hzs : ‖z.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have disj : ∀ k ∈ Finset.Icc 1 (M+2), ∀ l ∈ Finset.Icc 1 (M+2), k ≠ l →
      Disjoint (sheet k) (sheet l) := by
    intro k hk l hl hkl
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by have := Finset.mem_Icc.mp hk; omega⟩
    obtain ⟨l,rfl⟩ : ∃ l', l = l'+1 := ⟨l-1,by have := Finset.mem_Icc.mp hl; omega⟩
    have hk' : k < M+2 := by have := Finset.mem_Icc.mp hk; omega
    have hl' : l < M+2 := by have := Finset.mem_Icc.mp hl; omega
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have := (geom w z hz sep data o p).2.1.injective
      (a₁ := ⟨⟨l,hl'⟩,⟨y,hy⟩⟩) (a₂ := ⟨⟨k,hk'⟩,⟨x,hx⟩⟩) e
    have h2 := congrArg (fun v => v.1.val) this
    change l = k at h2
    omega
  refine ⟨disj,?_⟩
  intro i hi j D g₁ g₂ heights G₁ G₂
  obtain ⟨pts,away'⟩ := miss w z hz sep data i hi j D heights
  have mk1 : i ∈ Finset.Icc 1 (M+2) := Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩
  have mk2 : i+1 ∈ Finset.Icc 1 (M+2) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let J₁ : stackMarks (M+2) (stackingHeightSourceCount N) i := ⟨⟨⟨i,hi.2⟩,hi.1,Or.inr rfl⟩,j⟩
  let J₂ : stackMarks (M+2) (stackingHeightSourceCount N) (i+1) :=
    ⟨⟨⟨i,hi.2⟩,hi.1,Or.inl rfl⟩,j⟩
  have msep {k : ℕ} (J : stackMarks (M+2) (stackingHeightSourceCount N) k) (l) (hl : l ≠ J) :
      31*ρ ≤ centreDistance (stackCentre a l) (stackCentre a J) := by
    have := stack_marks_separated sep l J hl
    change 4/15*d ≤ centreDistance (stackCentre a l) (stackCentre a J) at this
    linarith
  have s₁ := G₁.arc_mem (o := o) (s := p) J₁ pos (msep J₁)
  have s₂ := G₂.arc_mem (o := o) (s := p) J₂ pos (msep J₂)
  have ho : |o i j| ≤ 1 := by
    have := (stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data i hi j).1.trans
      small
    change |o i j| ≤ 1*ρ at this
    linarith
  -- a common point satisfies the cut condition of the mark
  have arcs {k : ℕ} (hk : k ∈ Finset.Icc 1 (M+2))
      (J : stackMarks (M+2) (stackingHeightSourceCount N) k)
      (hJ : a J.1.val.val J.2 = a i j ∧ o J.1.val.val J.2 = o i j ∧ p J.1.val.val J.2 = p i j)
      {X : ExteriorAmbient} (hX : X ∈ D.patch ρ (a i j) (o i j) (p i j)) (hs : X ∈ sheet k) :
      X ∈ range (D.arc ρ (a i j) (o i j) (p i j) 1) ∪
        range (D.arc ρ (a i j) (o i j) (p i j) (-1)) := by
    obtain ⟨x,hx,rfl⟩ := hs
    have hp := pts _ hX
    have hcd := (near' w q z hq hq1 hzs data k hk x hx.1 (a i j) hp.1).1
    refine hp.on_arc pos ?_
    have ne := stackCutFrame_regular (a i j) (p i j) ho _
      (hp.1.trans (by linarith : 15*ρ ≤ 1))
    refine (stackCutFrame_test (a i j) (o i j) (p i j) ρ _ ne).mp ?_
    rcases mem_iInter.mp hx.2 J with hf|ht'
    · change 16*ρ ≤ centreDistance (boundaryCylinderPoint (4/5) (a J.1.val.val J.2)) x at hf
      rw [hJ.1] at hf
      change _ ≤ 31/2*ρ at hcd
      linarith
    · change halfCutTest ρ (stackCutFrame (a J.1.val.val J.2) (o J.1.val.val J.2)
        (p J.1.val.val J.2) _) at ht'
      rwa [hJ.1,hJ.2.1,hJ.2.2] at ht'
  obtain ⟨p₁,p₂⟩ := D.arc_subset pos (a i j) (o i j) (p i j)
  have d12 := disjoint_left.mp (disj i mk1 (i+1) mk2 (by omega))
  refine ⟨Subset.antisymm ?_ (subset_inter p₁ s₁),Subset.antisymm ?_ (subset_inter p₂ s₂),?_⟩
  · rintro X ⟨hX,hs⟩
    exact (arcs mk1 J₁ ⟨rfl,rfl,rfl⟩ hX hs).resolve_left fun h' => d12 hs (s₂ h')
  · rintro X ⟨hX,hs⟩
    exact (arcs mk2 J₂ ⟨rfl,rfl,rfl⟩ hX hs).resolve_right fun h' => d12 (s₁ h') hs
  · intro k hk h1 h2
    exact (away' k hk h1 h2).mono_right (image_mono fun _ hx => hx.1)

end SteklovLean.Realization.Finite.BridgeScale
