module

public import SteklovLean.Realization.Finite.ArticleBridgeEdgeHeight
public import SteklovLean.Realization.Finite.ArticleStackingRimHeights
public import SteklovLean.Realization.Finite.ArticleStackingVerticalSecond

@[expose] public section

/-! The edges of a half bridge miss the rims of all non-adjacent sheets. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField


/-- Reference heights increase with the sheet. -/
theorem stack_levels_mono {n : ℕ → ℕ} {m : ℕ} {α : ℕ → ℝ}
    (h : ∀ r : Fin (m+1), 0 ≤ stackingHalfGapHeight α (r.val+1)) {x y : ℕ} (hx : 1 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ m+2) : α x ≤ α y := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y hxy ih =>
    have h1 := ih (by omega)
    obtain ⟨r,rfl⟩ : ∃ r, y = r+1 := ⟨y-1,by omega⟩
    have h2 := h ⟨r,by omega⟩
    change 0 ≤ (α (r+1+1) - α (r+1))/2 at h2
    linarith

theorem stack_edges_miss (N : ℕ → ℕ) (M : ℕ) {q C d A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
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
      ∀ i, 0 < i ∧ i < M+2 → ∀ j, ∀ D : StackHalfBridge, D.valid ρ →
        D.edgeHeights ρ (stackingHalfGapHeight α i + A*τ) →
        ∀ side, ∀ k ∈ Finset.Icc 1 (M+2), k ≠ i → k ≠ i+1 →
          Disjoint (range (D.edge ρ (a i j) (o i j) (p i j) side))
            (stackBoundaryCurve (u k) '' retainedAngles (stackCut a o p (M+2) ρ k (u k))) := by
  obtain ⟨κ₁,hκ₁,loc⟩ := rectangleSide_local
  obtain ⟨δ₂,κ₂,hδ₂,hκ₂,shift⟩ := outer_sheet_shift
  obtain ⟨ε₃,C₃,hε₃,hC₃,second⟩ := stackCutHeight_second
  let κ := min 1 (min κ₁ κ₂)
  have hκ : 0 < κ := by unfold κ; positivity
  have E := rimError_nonneg N M d
  have E' : 0 ≤ markError N M d := by unfold markError; positivity
  let T₀ := A + markError N M d + C₃*384^2 + 2*rimError N M d
  have hT₀ : 0 < T₀ := by unfold T₀; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  have hlogt : Tendsto (fun t => Real.log t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have hqM : 0 < q^M := by positivity
  filter_upwards [stackFactor_small N M hκ,stack_middle_slope N M hd hκ,
    stackBoundaryCurve_sphere N M,stack_rim_bounds N M (C := C) hq hq1 hd,self_mem_nhdsWithin,
    h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(10*C+12+1+T₀/q^M)),
    h.eventually_lt_const (by positivity : 0 < d/3),
    h.eventually_lt_const (by positivity : 0 < 1/(8*(C+A))),
    hr.eventually_lt_const (by positivity : 0 < ε₃/384),hr.eventually_lt_const hδ₂,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/40),
    (hlogt.abs).eventually_lt_const (by norm_num : |(0:ℝ)| < 1/8)]
    with τ small slope sphere rim ht ht1 hlog hτd hτC hρ3 hρ2 hρ1 hl8
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ i hi j D val heights side k hk hki hki'
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hsq : ρ^2 = τ := Real.sq_sqrt ht.le
  let s := |Real.log τ|
  have quot : 0 < T₀/q^M := by positivity
  have hs : 10*C+12+1+T₀/q^M ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
  have hzs : ‖z.2.2‖ < s := by linarith
  have et := stacking_exp_neg_abs_log τ ht ht1
  have κ1 : κ*ρ ≤ ρ := mul_le_of_le_one_left pos.le (min_le_left _ _)
  have κ2 : κ*ρ ≤ κ₁*ρ := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) pos.le
  have κ3 : κ*ρ ≤ κ₂*ρ := mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) pos.le
  have ho : |o i j| ≤ κ*ρ :=
    (stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data i hi j).1.trans small
  have hp : |p i j| ≤ κ*ρ := (slope w q z hq hq1 hzs sep data i hi j).2
  have L : localEdgeSet (a i j) (o i j) (p i j) ρ side
      (range (D.edge ρ (a i j) (o i j) (p i j) side)) := by
    obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,e,_⟩ := val
    exact loc c1 c2 c3 c4 c5 d1 d2 d3 d4 hρ1.le (ho.trans κ2) (hp.trans κ2) D.B D.gap D.outer e
      (a i j) side
  rw [disjoint_left]
  rintro X hX ⟨θ,hθ,rfl⟩
  have hbase : boundaryCylinderPoint (4/5) θ ∈ stackBase a (M+2) ρ k := hθ.1
  let x := boundaryCylinderPoint (4/5) θ
  have hnorm : ‖stackBoundaryCurve (u k) θ‖ = 1 := sphere w q z hq hq1 hzs data k hk θ hbase
  -- the rim point is close to its base point, which is therefore close to the mark
  have hux : |u k x| ≤ κ*ρ := by
    have sub := stackBase_retained a ht ht1 (by change 12 < s; linarith) hbase
    have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
      et.symm.trans_le (Real.exp_le_exp.mpr (by linarith [abs_nonneg (Real.log τ)]))
    have keep : x ∈ stackRetained (M+2) (stackingHeightSourceCount N) a τ k :=
      ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
    obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hzs et data
    have := stackSize_pos N M
    have bd := (stack_relative ht ht1.le (by positivity) bm k (ba k hk) _ keep).2
    rw [stack_centre_unit,mul_one] at bd
    exact bd.trans small
  have hsh := shift (by norm_num : (0:ℝ) < 4/5) (by norm_num) pos hρ2.le (u k) x (hux.trans κ3)
  have hcd : centreDistance (boundaryCylinderPoint (4/5) (a i j)) x ≤ 16*ρ := by
    have h1 := (L _ hX).1
    have h2 := dist_triangle (annulusCylinderPosition (4/5) x) (stackBoundaryCurve (u k) θ)
      (boundaryCentre (a i j))
    rw [dist_eq_norm (stackBoundaryCurve (u k) θ)] at h2
    have h3 : dist (annulusCylinderPosition (4/5) x) (stackBoundaryCurve (u k) θ) ≤ ρ/4 := by
      rw [dist_comm,dist_eq_norm]
      exact hsh
    change dist (boundaryCentre (a i j)) (annulusCylinderPosition (4/5) x) ≤ _
    rw [dist_comm]
    linarith
  have hlift : ‖collarLift (a i j) x‖ ≤ 384*ρ := by
    linarith [collarLift_le_distance stack_neck (a i j) x]
  have sec := second (a i j) (o i j) (p i j) (384*ρ) x (u k)
    (by change ρ < ε₃/384 at hρ3; linarith) (by linarith) (by linarith) hlift (by linarith)
  -- the chart height of the edge point
  obtain ⟨t,ht'⟩ := hX
  let Z := rectangleSide (D.rectangle ρ) side t
  have eZ : stackFrame (a i j) (o i j) (p i j) Z = stackBoundaryCurve (u k) θ := ht'
  have hZ : ‖Z‖ = 1 := by
    rw [← hnorm,← eZ,LinearIsometryEquiv.norm_map]
  obtain ⟨Y,eY,y0,y1,y2⟩ := heights Z ⟨_,rfl⟩ hZ
  have half (r : Fin (M+1)) := stack_half_height hq ht hz data r
  have hpos (r : Fin (M+1)) : τ*(q^M*(s-C)) ≤ stackingHalfGapHeight α (r.val+1) := by
    refine le_trans ?_ (half r).1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith)) ht.le
    exact pow_le_pow_of_le_one hq.le hq1 (by omega)
  have hbig : T₀*τ < τ*(q^M*(s-C)) := by
    have h1 : T₀/q^M < s-C := by linarith
    have h2 := (div_lt_iff₀ hqM).mp h1
    linarith [mul_lt_mul_of_pos_left h2 ht]
  have hn0 (r : Fin (M+1)) : 0 ≤ stackingHalfGapHeight α (r.val+1) := by
    have : 0 < T₀*τ := by positivity
    linarith [hpos r]
  have hY : ‖Y‖ < 1 := by
    obtain ⟨r,rfl⟩ : ∃ r, i = r+1 := ⟨i-1,by omega⟩
    have h1 : stackingHalfGapHeight α (r+1) ≤ τ*(s+C) := by
      refine ((half ⟨r,by omega⟩).2).trans ?_
      have h2 : q^r ≤ 1 := pow_le_one₀ hq.le hq1
      have h3 : 0 ≤ τ*(s+C) := by positivity
      change τ*q^r*(s+C) ≤ _
      linarith [mul_le_mul_of_nonneg_left h2 h3]
    have h2 : τ*s ≤ 1/8 := by
      have e : τ*s = |Real.log τ * Real.sqrt τ| * ρ := by
        have e1 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
        rw [abs_mul,abs_of_pos pos,mul_assoc]
        change τ*s = s*(Real.sqrt τ*Real.sqrt τ)
        rw [e1,mul_comm]
      rw [e]
      have h3 : |Real.log τ * Real.sqrt τ| ≤ 1/8 := hl8.le
      have h4 : ρ ≤ 1 := by
        change ρ < 1/40 at hρ1
        linarith
      calc _ ≤ 1/8*1 := mul_le_mul h3 h4 pos.le (by norm_num)
        _ = 1/8 := by norm_num
    have h3 : τ*(8*(C+A)) < 1 := (lt_div_iff₀ (by positivity)).mp hτC
    have h4 : |Y.ofLp 2| ≤ 1/4 := by linarith
    have h5 : |Y.ofLp 1| ≤ 1/10 := by
      change ρ < 1/40 at hρ1
      linarith
    have b1 := sq_le_sq' (abs_le.mp h4).1 (abs_le.mp h4).2
    have b2 := sq_le_sq' (abs_le.mp h5).1 (abs_le.mp h5).2
    have : ‖Y‖^2 < 1^2 := by
      rw [sphereChart_norm_sq_coords,y0]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have eh : stackCutHeight (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) x) = Y.ofLp 2 := by
    change stackCutHeight _ _ _ (stackBoundaryCurve (u k) θ) = _
    unfold stackCutHeight
    rw [← eZ,stackCutFrame_frame,← eY,sphereChartInverse_leftInverse _ hY]
  rw [eh,show C₃*(384*ρ)^2 = C₃*384^2*τ by rw [mul_pow,hsq]; ring] at sec
  have mean := (stack_mark_levels hq hq1 ht hd hz (by change 10*C < s; linarith) sep data i hi j).1
  have mean' := abs_le.mp mean
  change _ ≤ o i j - (α i + α (i+1))/2 ∧ o i j - (α i + α (i+1))/2 ≤ _ at mean'
  have sec' := abs_le.mp sec
  have y2' := abs_le.mp y2
  have hhalf : stackingHalfGapHeight α i = (α (i+1) - α i)/2 := rfl
  obtain ⟨rl,ru⟩ := rim w z hz sep data k hk θ hbase
  obtain ⟨k1,k2⟩ := Finset.mem_Icc.mp hk
  have eT : T₀*τ = A*τ + markError N M d*τ + C₃*384^2*τ + 2*rimError N M d*τ := by
    unfold T₀
    ring
  rcases lt_or_gt_of_ne hki with hlt|hgt
  · have H := ru (by omega)
    have mono := stack_levels_mono (n := N) hn0 (by omega : 1 ≤ k+1) (by omega : k+1 ≤ i) (by omega)
    have h1 := hpos ⟨k-1,by omega⟩
    change _ ≤ stackingHalfGapHeight α (k-1+1) at h1
    rw [Nat.sub_add_cancel k1] at h1
    change u k x ≤ α (k+1) - stackingHalfGapHeight α k + _ at H
    linarith
  · have H := rl (by omega)
    have mono := stack_levels_mono (n := N) hn0 (by omega : 1 ≤ i+1) (by omega : i+1 ≤ k-1)
      (by omega)
    have h1 := hpos ⟨k-2,by omega⟩
    change _ ≤ stackingHalfGapHeight α (k-2+1) at h1
    rw [show k-2+1 = k-1 by omega] at h1
    change α (k-1) + stackingHalfGapHeight α (k-1) - _ ≤ u k x at H
    linarith

end SteklovLean.Realization.Finite.BridgeScale
