module

public import SteklovLean.Realization.Finite.ArticleBridgeEdgeHeight
public import SteklovLean.Realization.Finite.ArticleHalfPlacedScale
public import SteklovLean.Realization.Finite.ArticleStackingCorners
public import SteklovLean.Realization.Finite.ArticleStackingRimHeights
public import SteklovLean.Realization.Finite.ArticleStackingVerticalSecond
public import SteklovLean.Realization.Finite.InitialStackMiddle

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Valid half bridges at every half centre of the physical stacking. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

private abbrev Plane := ℝ × ℝ

/-- The native forces of an exact solution are bounded by the prescribed ones;
the balancing force at the first bridge costs a fixed ratio of waists. -/
theorem stack_force_bound (n : ℕ → ℕ) (m : ℕ) {q : ℝ} (hq : 0 < q) (b : ℝ) :
    ∃ F : ℝ, 0 < F ∧ ∀ (τ s : ℝ) (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (p : StackingNormalizedHeightInput n m) (f : StackingFinitePhases n m), 0 < τ → ‖f‖ ≤ b →
      stackingPhysicalExactEquations n m v q τ s p f →
      (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
        τ*q^m/2 ≤ stackingPhysicalWaist n m v q τ p (i.val+1) j ∧
        stackingPhysicalWaist n m v q τ p (i.val+1) j ≤ 2*τ) →
      ∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
        |stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q τ p) (stackingPhysicalRadialGrowth (m+2)
            (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v p) s) (i.val+1) j| ≤ F := by
  let S := (Finset.univ.erase (stackingFirstNativeBridge n m))
  let k := (S.card : ℝ)
  refine ⟨|b| + 16/(q^m)^2*(k*|b|) + 1,by positivity,?_⟩
  intro τ s v p f ht hf ex hw i j
  have coord (i : Fin (m+1)) (j : Fin (n i.val+1)) : |f.val i j| ≤ |b| :=
    ((norm_le_pi_norm (f.val i) j).trans (norm_le_pi_norm f.val i)).trans (hf.trans (le_abs_self b))
  have h2 : 0 ≤ 16/(q^m)^2*(k*|b|) := by positivity
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := h
    have e := ex.2.2
    change |stackingForce _ _ _ _ _ 1 0| ≤ _
    rw [e,abs_mul,abs_neg]
    let w := stackingPhysicalWaist n m v q τ p
    have h0 : τ*q^m/2 ≤ w 1 0 := (hw 0 0).1
    have hl : 0 < τ*q^m/2 := by positivity
    have hinv : |((w 1 0)^2)⁻¹| ≤ ((τ*q^m/2)^2)⁻¹ := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hl.le h0 2)
    have hsum : |∑ e ∈ S, (w e.1.val e.2)^2 * stackingNativePrescribedForce n m f e| ≤
        k*((2*τ)^2*|b|) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      rw [show k*((2*τ)^2*|b|) = ∑ _e ∈ S, (2*τ)^2*|b| by simp [k]]
      refine Finset.sum_le_sum fun e _ => ?_
      rcases e with ⟨⟨r,hr⟩,j⟩
      obtain ⟨r1,r2⟩ := Finset.mem_Ico.mp hr
      obtain ⟨r,rfl⟩ : ∃ r', r = r'+1 := ⟨r-1,by omega⟩
      have H := hw ⟨r,by omega⟩ j
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (hl.le.trans H.1) H.2 2) (coord _ _) (abs_nonneg _)
        (by positivity)
    apply (mul_le_mul hinv hsum (abs_nonneg _) (by positivity)).trans
    have : ((τ*q^m/2)^2)⁻¹*(k*((2*τ)^2*|b|)) = 16/(q^m)^2*(k*|b|) := by
      field_simp
      ring
    rw [this]
    linarith [abs_nonneg b]
  · have e := ex.2.1 i j h
    rw [e]
    linarith [coord i j]

theorem angle_dist_le_collarLift (θ : Real.Angle) (x : stackCylinder) :
    dist θ (show Real.Angle from x.2) ≤ ‖collarLift θ x‖ := by
  let t := Real.Angle.toReal ((show Real.Angle from x.2) - θ)
  have h1 : |t| ≤ ‖collarLift θ x‖ := norm_snd_le (collarLift θ x)
  rw [dist_comm,dist_eq_norm,← Real.Angle.coe_toReal ((show Real.Angle from x.2) - θ)]
  have h2 : ‖(t : Real.Angle)‖ ≤ ‖t‖ := QuotientAddGroup.norm_mk_le_norm
  exact h2.trans h1

/-- Heights of a sheet graph in the cut frame. -/
theorem stackSheetGraph.height_second :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {θ : Real.Angle} {b p ρ : ℝ} {f : stackCylinder → ℝ}
      {S : Set stackCylinder} {g : Plane → stackCylinder} {h : Plane → ℝ}, 0 < ρ → ρ < r →
      |b| ≤ ρ → |p| ≤ ρ → stackSheetGraph θ b p ρ f S g h →
      ∀ y ∈ halfAnnulus ρ, |f (g y)| ≤ ρ → |h y - (f (g y) - b)| ≤ C*ρ^2 := by
  obtain ⟨ε,C,hε,hC,H⟩ := stackCutHeight_second
  refine ⟨min (ε/400) (1/20),C*360^2,by positivity,by positivity,?_⟩
  intro θ b p ρ f S g h hρ hr hb hp G y hy hf
  have h1 := hr.trans_le (min_le_left _ _)
  have h2 := hr.trans_le (min_le_right _ _)
  have hl : ‖collarLift θ (g y)‖ ≤ 360*ρ := by
    have := collarLift_le_distance stack_neck θ (g y)
    linarith [(G.base y hy).2]
  have e := H θ b p (360*ρ) (g y) f (by linarith) (by linarith) (by linarith) hl (by linarith)
  let Y := articlePregluingVerticalGraphPoint h y
  have hY : ‖Y‖ < 1 := by
    have hn := (halfAnnulus_norm hy).2
    have hh := G.height_le y hy
    have a1 : |y.1| ≤ 4*ρ := (norm_fst_le y).trans hn
    have a2 : |y.2| ≤ 4*ρ := (norm_snd_le y).trans hn
    have hsq : ‖Y‖^2 = y.1^2 + y.2^2 + (h y)^2 := by
      rw [sphereChart_norm_sq_coords]
      simp [Y,articlePregluingVerticalGraphPoint]
    have b1 := sq_le_sq' (abs_le.mp a1).1 (abs_le.mp a1).2
    have b2 := sq_le_sq' (abs_le.mp a2).1 (abs_le.mp a2).2
    have b3 := sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
    have : ‖Y‖^2 < 1^2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one this
  have eh : stackCutHeight θ b p (outerSheet (4/5) f (g y)) = h y := by
    rw [← G.graph y hy]
    unfold stackCutHeight
    rw [stackCutFrame_frame,sphereChartInverse_leftInverse _ hY]
    simp [Y,articlePregluingVerticalGraphPoint]
  rw [eh] at e
  exact e.trans_eq (by ring)

/-- What the inner matching annulus needs from a half bridge: a middle graph with small curvature
defect, comparable waist and slope, and a smooth half gap with the known expansion. -/
def halfInnerData (A r τ a c β : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) : Prop :=
  (∃ k t : ℝ, ∀ e : ℝ, 0 < e → e < 1 →
    BridgeTail.MiddleGraph true e A r k t (A*(τ*|Real.log τ|)^2) (Function.uncurry B)) ∧
  0 < a ∧ τ ≤ A*a ∧ a ≤ A*τ ∧ |c| ≤ A*a ∧ halfGapEstimate A τ a c β v ∧
  ContDiffOn ℝ ∞ v (BridgeTail.ringP true (Real.sqrt τ))

/-- Valid half bridges with their middle graph, half gap, corners and edge
heights. The base points of the middle graph are smaller than any prescribed `κ`. -/
theorem stack_half_bridges (N : ℕ → ℕ) (M : ℕ) {q C d b : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hC : 0 < C) (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ (W : Plane → Plane) (δ : ℝ), marksInverse W δ ∧ ∀ κ : ℝ, 0 < κ →
    ∃ r A : ℝ, 0 < r ∧ 0 < A ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M)
      (f : StackingFinitePhases N M) (χ : ℝ → ℝ), ‖f‖ ≤ b → z.1 = 1/|Real.log τ| → ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      stackingPhysicalExactEquations N M w q τ |Real.log τ| z f →
      ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) → tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) →
      0 < forceMass χ →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < M+2 → ∀ j,
      ∃ (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Plane → Plane)
        (B : ℝ → ℝ → ℝ) (outer : ℝ → Plane → ℝ),
        let D := halfBridgeOf χ (s i j) (stackGapSlope (M+2) a s α i j) B
          (stackGap W (M+2) a s α i j) outer
        (middleLifts a i (M+2) (show AddCircle (2*Real.pi) from a i j) ψ ∧
          ∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) ∧
        (∀ y ∈ ball (0:Plane) r, (‖X y‖ < δ ∧ ‖X y‖ < κ) ∧
          middleSurface W (((o i j,p i j),((α i + α (i+1))/2,(middleWeight s i (M+2),ψ))),X y) =
            (y,Function.uncurry B y)) ∧
        (Function.uncurry B 0 = 0 ∧ halfInnerData A r τ (s i j) (stackGapSlope (M+2) a s α i j) β B
          (stackGap W (M+2) a s α i j)) ∧
        fderiv ℝ (Function.uncurry B) 0 = 0 ∧ D.valid ρ ∧
        D.edgeHeights ρ (stackingHalfGapHeight α i + A*τ) ∧
        (∀ side,
          D.corner ρ (a i j) (o i j) (p i j) side (-1) ∈
            stackBoundaryCurve (u i) '' retainedAngles (stackCut a o p (M+2) ρ i (u i)) ∧
          D.corner ρ (a i j) (o i j) (p i j) side 1 ∈
            stackBoundaryCurve (u (i+1)) ''
              retainedAngles (stackCut a o p (M+2) ρ (i+1) (u (i+1)))) ∧
        D.patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧
        ((∀ y ∈ halfAnnulus ρ, outer (-1) y < outer 1 y) ∧ D.hasNormal ρ ∧ ∃ sc, D.hasScale ρ sc) ∧
        ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            (outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            (outer 1) := by
  obtain ⟨W,δ,E,hW,hE,gap⟩ := stack_half_gap N M hq hq1 hC hd hβ hβ1
  refine ⟨W,δ,hW,fun κ hκ => ?_⟩
  obtain ⟨K,r,hK,hr,mid⟩ := InitialError.stacking_middle_graph hW N M hd hκ
  obtain ⟨F,hF,force⟩ := stack_force_bound N M hq b
  obtain ⟨rg,hrg,gapreg⟩ := stack_gap_lift hW hd
  let L := E + K + 2*F + 2/q^M + 2
  have hqM : 0 < 2/q^M := by positivity
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨C₁,hC₁,edges⟩ := eventually_patchHeights hL
  obtain ⟨r₂,C₂,hr₂,hC₂,second⟩ := stackSheetGraph.height_second
  have hE2 : 0 ≤ markError N M d := by
    have := rimError_nonneg N M d
    unfold markError
    positivity
  let A := C₁ + C₂ + 2*markError N M d + 4*C + 1 + L
  refine ⟨r,A,hr,by unfold A; positivity,?_⟩
  have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h0.sqrt
  filter_upwards [gap,mid,eventually_halfBridge_valid hL,
    stack_adjacent_corners N M (C := C) hq hq1.le hd,self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(10*C+1)),edges,
    h0.eventually_lt_const one_pos,h0.eventually_lt_const (by positivity : 0 < d/3),
    hrt.eventually_lt_const hr₂,hrt.eventually_lt_const (by positivity : 0 < d/800),
    hrt.eventually_lt_const one_pos,
    stackFactor_small N M one_pos,stack_middle_slope N M hd one_pos,
    stack_collar_height N M one_pos,stack_background_variation N M,
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    eventually_halfBridge_normal hL,eventually_halfBridge_scale hL,stack_sheet_edgeRegular N M,
    hrt.eventually_lt_const (by positivity : 0 < r/5),
    hrt.eventually_lt_const (by positivity : 0 < rg/5),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-13)]
    with τ G Q V O ht hlog edge ht1 hτd hρr hρd hρ1 small slope height back hρ4 nor sca ereg
      hρr' hρg hlog13
  change 0 < τ at ht
  intro w z f χ hf hz1 hz sep data ex hc he hs hn hm α a s u o p ρ i hi j
  have hlog'' : 10*C+1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hlog' : C ≤ |Real.log τ| := by linarith
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hsq : ρ^2 = τ := Real.sq_sqrt ht.le
  obtain ⟨ψ,X,B,lifts,cB,B0,dB,graph,sB,hol,bB,k,t,mg⟩ :=
    Q w q z hq hq1.le (hz.trans_le hlog') sep data i hi j
  obtain ⟨outer,ho,hlt,⟨g₁,g₂,S₁,S₂⟩,corners⟩ := O w z hz sep data i hi j
  have G' := G w z hz1 hz sep ex.1
  have hforce := force τ _ w z f ht hf ex (fun i j => ⟨(G' i j).2.1,(G' i j).2.2.1⟩)
  obtain ⟨mean,near⟩ := stack_mark_collar_levels hq hq1.le ht hd hz (by linarith : 10*C < |Real.log τ|)
    sep data i hi j
  have ho1 : |o i j| ≤ ρ := by
    have := (stack_middle_bound hq hq1.le ht ht1 (hz.trans_le hlog') sep (by linarith : 3*τ ≤ d)
      data i hi j).1.trans small
    rwa [one_mul] at this
  have hp1 : |p i j| ≤ ρ := by
    have := (slope w q z hq hq1.le (hz.trans_le hlog') sep data i hi j).2
    rwa [one_mul] at this
  have LA : L ≤ A := by unfold A; linarith
  have KA : K ≤ A := le_trans (by unfold L; linarith) LA
  let H := stackingHalfGapHeight α i + A*τ
  have hhalf : stackingHalfGapHeight α i = (α (i+1) - α i)/2 := rfl
  -- the outer graphs along the straight edge
  have level {k : ℕ} (hk : k ∈ Finset.Icc 1 (M+2)) (hik : i = k-1 ∨ i = k)
      {g : Plane → stackCylinder} {h : Plane → ℝ}
      (S : stackSheetGraph (a i j) (o i j) (p i j) ρ (u k) (stackBase a (M+2) ρ k) g h)
      {y : Plane} (hy : y ∈ halfAnnulus ρ) :
      |h y - (u k (g y) - o i j)| ≤ C₂*τ ∧
        α i - markError N M d*τ - τ ≤ u i (g y) ∧
        u (i+1) (g y) ≤ α (i+1) + markError N M d*τ + τ := by
    have hb := S.base y hy
    have hu := height w q z hq hq1.le (hz.trans_le hlog') data k hk (g y) hb.1 (a i j)
      (by change _ ≤ 16*ρ; linarith [hb.2])
    rw [one_mul] at hu
    refine ⟨by rw [← hsq]; exact second pos hρr ho1 hp1 S y hy hu,?_⟩
    have h1 := collarLift_le_distance stack_neck (a i j) (g y)
    have hdist : dist (a i j) (show Real.Angle from (g y).2) ≤ d/2 := by
      have := angle_dist_le_collarLift (a i j) (g y)
      linarith [hb.2]
    have hh : ((g y).1 : ℝ) - Real.artanh (4/5) ≤ 384*ρ := by
      have h2 := (norm_fst_le (collarLift (a i j) (g y))).trans h1
      change |((g y).1 : ℝ) - Real.artanh (4/5)| ≤ _ at h2
      linarith [le_abs_self (((g y).1 : ℝ) - Real.artanh (4/5)),hb.2]
    have var := back w q z hq hq1.le (hz.trans_le hlog') data
    exact near (g y) hdist (ρ/4) (by positivity) (by linarith)
      (stackBase_away pos hρ1.le hb.1 hik) τ
      (var i (Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩) _ hh)
      (var (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) _ hh)
  have k1 : i ∈ Finset.Icc 1 (M+2) := Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩
  have k2 : i+1 ∈ Finset.Icc 1 (M+2) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hAτ : (C₂ + 2*markError N M d + 1)*τ ≤ A*τ :=
    mul_le_mul_of_nonneg_right (by unfold A; linarith) ht.le
  have outH (sign : ℝ) (hsg : |sign| = 1) (y : Plane) (hy : y ∈ halfAnnulus ρ) :
      |outer sign y| ≤ H := by
    obtain ⟨l1,l2,_⟩ := level k1 (Or.inr rfl) S₁ hy
    obtain ⟨m1,_,m2⟩ := level k2 (Or.inl rfl) S₂ hy
    have hord := hlt y hy
    have mean' := abs_le.mp mean
    change _ ≤ o i j - _ ∧ o i j - _ ≤ _ at mean'
    have l1' := abs_le.mp l1
    have m1' := abs_le.mp m1
    have lo : -H ≤ outer (-1) y := by
      unfold H
      linarith
    have hi' : outer 1 y ≤ H := by
      unfold H
      linarith
    rcases (abs_eq zero_le_one).mp hsg with rfl|rfl
    · exact abs_le.mpr ⟨by linarith,hi'⟩
    · exact abs_le.mpr ⟨lo,by linarith⟩
  obtain ⟨i,rfl⟩ : ∃ i', i = i'+1 := ⟨i-1,by omega⟩
  obtain ⟨ha,hal,hau,hv⟩ := G' ⟨i,by omega⟩ j
  have hfo := hforce ⟨i,by omega⟩ j
  change 0 < s (i+1) j at ha
  change τ*q^M/2 ≤ s (i+1) j at hal
  change s (i+1) j ≤ 2*τ at hau
  obtain ⟨hB,hBn⟩ := hol β hβ hβ1
  have w1 : τ ≤ L*s (i+1) j := by
    have h1 : τ ≤ 2/q^M*s (i+1) j := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) ha.le)
  have w2 : s (i+1) j ≤ L*τ :=
    hau.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) ht.le)
  have w3 : |stackGapSlope (M+2) a s α (i+1) j| ≤ L*s (i+1) j := by
    unfold stackGapSlope
    rw [abs_div,abs_mul,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ) < 4/5)]
    have h1 := mul_le_mul_of_nonneg_left hfo ha.le
    have h2 : 2*F*s (i+1) j ≤ L*s (i+1) j :=
      mul_le_mul_of_nonneg_right (by unfold L; linarith) ha.le
    have h3 : 0 ≤ F*s (i+1) j := by positivity
    rw [div_le_iff₀ (by norm_num)]
    refine h1.trans ?_
    linarith
  have w4 := hBn.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith : K ≤ L)
    (sq_nonneg (articleInitialErrorMatchingRadius τ)))
  have w5 : halfGapEstimate L τ (s (i+1) j) (stackGapSlope (M+2) a s α (i+1) j) β
      (stackGap W (M+2) a s α (i+1) j) := by
    intro r hr
    obtain ⟨h1,h2⟩ := hv r hr
    refine ⟨h1,h2.trans ?_⟩
    have hEL : E ≤ L := by unfold L; linarith
    gcongr
  obtain ⟨val,rng⟩ := V χ hc he hs hn hm (s (i+1) j) _ β B _ outer ha w1 w2 w3 hB w4 dB cB
    (fun x _ _ hx => (bB x hx).1) w5 ho hlt
  have gsm : ContDiffOn ℝ ∞ (stackGap W (M+2) a s α (i+1) j) (BridgeTail.ringP true ρ) := by
    intro x hx
    have x0 : 0 < x.re := hx.2.2 rfl
    have nx : ‖((x.re,x.im) : Plane)‖ ≤ ‖x‖ := by
      rw [Prod.norm_def]
      exact max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
    change ρ < rg/5 at hρg
    obtain ⟨G,hG,eG⟩ := gapreg N M w z s α sep (i+1) hi j (x.re,x.im) x0.le
      (fun h => x0.ne' (congrArg Prod.fst h)) (by linarith [hx.2.1])
    have cc : ContDiffAt ℝ ∞ (fun z : ℂ => (z.re,z.im)) x :=
      Complex.equivRealProdCLM.contDiff.contDiffAt
    refine ((ContDiffAt.comp (g := G) (f := fun z : ℂ => (z.re,z.im)) x hG cc).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [cc.continuousAt.eventually eG,
      Complex.continuous_re.continuousAt.eventually_const_lt x0] with z h h0
    exact h h0.le
  suffices H' : (halfBridgeOf χ (s (i+1) j) (stackGapSlope (M+2) a s α (i+1) j) B
      (stackGap W (M+2) a s α (i+1) j) outer).patchHeights ρ H from
    ⟨ψ,X,B,outer,lifts,graph,⟨B0,⟨k,t,fun e he he1 => InitialError.middleGraph_weaken KA
      (mul_le_mul_of_nonneg_right KA (sq_nonneg _)) (mg e he he1)⟩,ha,
      w1.trans (mul_le_mul_of_nonneg_right LA ha.le),w2.trans (mul_le_mul_of_nonneg_right LA ht.le),
      w3.trans (mul_le_mul_of_nonneg_right LA ha.le),
      fun r hr => ⟨(w5 r hr).1,(w5 r hr).2.trans (by gcongr)⟩,gsm⟩,dB,val,H'.edge pos (by change ρ < 1/4 at hρ4; linarith),
      corners _ rfl,H',⟨hlt,?_⟩,g₁,g₂,S₁,S₂⟩
  · have collar_norm {x : Plane} (hx : x ∈ halfCollar ρ) : x ≠ 0 ∧ ‖x‖ < 5*ρ := by
      have h1 := hx.2
      unfold articlePregluingRadiusSq at h1
      refine ⟨fun e => ?_,?_⟩
      · rw [e] at h1
        have h2 := h1.1
        simp only [Prod.fst_zero,Prod.snd_zero] at h2
        nlinarith
      · rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
        exact max_lt (abs_lt_of_sq_lt_sq (by nlinarith [h1.2,sq_nonneg x.2]) (by positivity))
          (abs_lt_of_sq_lt_sq (by nlinarith [h1.2,sq_nonneg x.1]) (by positivity))
    have er {k : ℕ} (hk : k ∈ Finset.Icc 1 (M+2)) {g : Plane → stackCylinder} {h : Plane → ℝ}
        (S : stackSheetGraph (a (i+1) j) (o (i+1) j) (p (i+1) j) ρ (u k) (stackBase a (M+2) ρ k) g h) :
        edgeRegular ρ h :=
      ereg w q z hq hq1.le (hz.trans_le hlog') data k hk _ _ _ g h S
    have hS : smoothMiddle τ B := smoothMiddle.of_norm ht fun x hx => by
      refine sB x ?_
      rw [mem_ball,dist_zero_right]
      change ρ < r/5 at hρr'
      change ‖x‖ ≤ 4*ρ at hx
      linarith
    suffices Q : (∀ x ∈ halfCollar ρ, ContDiffAt ℝ 6 (Function.uncurry B) x) ∧
        collarRegular ρ (gapPlane (stackGap W (M+2) a s α (i+1) j)) ∧
        ∀ e : ℝ, |e| = 1 → edgeRegular ρ (outer e) from
      ⟨nor χ hc he hs hn hm (s (i+1) j) _ β B _ outer ha w1 w2 w3 hB w4 dB cB
        (fun x _ _ hx => (bB x hx).1) w5 ho hlt Q.1 Q.2.1 Q.2.2,
       sca χ hc he hs hn hm (s (i+1) j) _ β B _ outer ha w1 w2 w3 hB w4 dB cB
        (fun x _ _ hx => (bB x hx).1) w5 ho hlt Q.1 hS Q.2.1 Q.2.2⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx
      refine (sB x ?_).of_le (by simp)
      rw [mem_ball,dist_zero_right]
      change ρ < r/5 at hρr'
      linarith [(collar_norm hx).2]
    · refine halfExtends.collar fun x hx => ?_
      change ρ < rg/5 at hρg
      exact (gapreg N M w z s α sep (i+1) hi j x hx.1 (collar_norm hx).1
        (by linarith [(collar_norm hx).2])).imp fun G h => ⟨h.1.of_le (by simp),h.2⟩
    · intro e he'
      rcases (abs_eq zero_le_one).mp he' with rfl | rfl
      · exact er k2 S₂
      · exact er k1 S₁
  refine edge χ hc he hs hn hm (s (i+1) j) _ β H B _ outer ha w1 w2 w3 hB w4 dB
    (fun x hx => (bB x hx).2.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) ht.le))
    w5 outH ?_ rng
  -- half the logarithmic gap of the waist is at most the half gap height
  let T := |Real.log τ|
  have hT : 0 < T := by linarith
  have hw : s (i+1) j ≤ τ*q^i*(1+2*C/T) := by
    have h1 := stackingPhysicalWaist_relative_error_large_s N M w q τ T C hq.ne' ht.ne' hT hlog'
      z hz1 hz.le ⟨i,by omega⟩ j
    have h2 := (abs_le.mp h1).2
    change s (i+1) j/(τ*q^i) - 1 ≤ _ at h2
    have h3 : s (i+1) j/(τ*q^i) ≤ 1+2*C/T := by linarith
    have := (div_le_iff₀ (by positivity)).mp h3
    linarith
  have hhh := (stack_half_height hq ht hz data ⟨i,by omega⟩).1
  change τ*q^i*(T-C) ≤ stackingHalfGapHeight α (i+1) at hhh
  have h1 : s (i+1) j*(T/2) ≤ τ*q^i*(T/2+C) := by
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq ?_
    field_simp
  have h2 : τ*q^i*(T/2+C) ≤ τ*q^i*(T-C) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change 10*C+1 ≤ T at hlog''
    linarith
  have h3 : C₁*τ ≤ A*τ := mul_le_mul_of_nonneg_right (by unfold A; linarith) ht.le
  change s (i+1) j*(T/2) + C₁*τ ≤ stackingHalfGapHeight α (i+1) + A*τ
  linarith

end SteklovLean.Realization.Finite.BridgeScale
