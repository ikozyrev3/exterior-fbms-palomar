module

public import SteklovLean.Realization.Analytic.RecentredCut
public import SteklovLean.Realization.Analytic.StackingEdge

@[expose] public section

/-! **prop:operator, the cuts of the stacking.** The plateau cuts `|x| = (5/2) √τ` of the half bridges of the stacking, in their recentred frames, are identified with the round
cuts of the base by diffeomorphisms of the collar whose relative scaled size is `C √τ |log τ|`. The logarithm comes from the displacement of the frames. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeCurvature
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Pl" => ℝ × ℝ

/-- The slope of the middle graph at a mark is `O(τ)`. -/
theorem stack_slope_bound (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ), 0 < τ → τ < 1 → ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ z) α
      ∀ i, 0 < i ∧ i < m + 2 → ∀ j, |stackMiddleSlope a u i j| ≤ C * τ := by
  obtain ⟨K, hK, bound⟩ := stack_kernel_deriv_bound (by positivity : 0 < d / 3)
  have hN := stackSize_pos n m
  refine ⟨stackSize n m * Real.exp 1 * K / (4 / 5), by positivity, ?_⟩
  intro τ ht ht1 v q z hq hq1 hs sep data α a u i hi j
  obtain ⟨mass, _⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  obtain ⟨hm, hp⟩ := stack_mark_away sep (by linarith : 3 * (d / 3) ≤ d) i hi j
  obtain ⟨r, br, dr⟩ := stack_interface_slope (by positivity) (by positivity) hK bound mass (a i j) hm
  obtain ⟨s, bs, ds⟩ := stack_interface_slope (by positivity) (by positivity) hK bound mass (a i j) hp
  have der : HasDerivAt (stackMiddleTrace a u i j) ((r - s) / 2) 0 := by
    have H := (((hasDerivAt_const (0 : ℝ) ((α i + α (i + 1)) * upsilon (4 / 5) (Real.artanh (4 / 5)))).add dr).sub ds).div_const 2
    rw [zero_add] at H
    apply H.congr_of_eventuallyEq
    filter_upwards with t
    simp only [stackMiddleTrace, u, stackingSheetField, Nat.add_sub_cancel, Pi.sub_apply, Pi.add_apply, boundaryCylinderPoint]
    ring
  unfold stackMiddleSlope
  rw [der.deriv, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith [abs_sub r s]

/-- The height of the middle graph at a mark is `O(τ |log τ|)`. -/
theorem stackFactor_log (n : ℕ → ℕ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, stackFactor n m τ ≤ C * (τ * |Real.log τ|) := by
  have hN := stackSize_pos n m
  let e := 1 / |2 * criticality (4 / 5)| + modeConstant
  have he : 0 ≤ e := add_nonneg (by positivity) modeConstant_nonneg
  refine ⟨88 * ((m + 2 : ℕ) : ℝ) + 2 * (stackSize n m * Real.exp 1) * (e + 1), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, root_log_small one_pos] with τ ht h
  have ht : 0 < τ := ht
  have h1 : stackPoleBound τ ≤ (e + 1) * |Real.log τ| := by
    unfold stackPoleBound; have := mul_le_mul_of_nonneg_left h.2.2 he; simp only [e] at this ⊢; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (stackSize n m * (τ * Real.exp 1)) by positivity)
  unfold stackFactor
  linarith

/-- Both plateau cuts of a half bridge of the stacking with middle graph `B` and half gap `v`, in the frame of the mark `θ` recentred by `(o, p)`, are identified with the round cut of the
base with relative scaled size `C √τ |log τ|`; the point of the plateau over `R e` lies on the auxiliary normal through the point of the critical catenoid with coordinate `Φ(R e)`. -/
def StackCuts (χ : ℝ → ℝ) (C τ : ℝ) (θ : Real.Angle) (o p : ℝ) (B : Pl → ℝ) (v : ℂ → ℝ) : Prop :=
  let R := 5 / 2 * Real.sqrt τ
  ∀ sign : ℝ, |sign| = 1 → ∃ P : ℂ × ℝ → ℂ,
    let h := fun e => pull B (R • dir e) + sign * v (R • dir e)
    CutIdentified true χ R (C * (Real.sqrt τ * |Real.log τ|)) P h ∧
    ∀ e ∈ side true, ‖e‖ = 1 → ∃ t : ℝ, |t| ≤ C * Real.sqrt τ ∧
      stackFrame θ o p (sphereChart (articlePregluingVerticalGraphPoint (articlePregluingPlateauGraph sign B (gapPlane v)) ((R • e).re, (R • e).im))) =
        endpoint (halfPhase (4 / 5) θ.toReal (collarMap χ R (cutShift P R h) (R • e)), t)

/-- **The cuts of the stacking.** For every half bridge of the stacking whose middle graph has small base points, on both sides and with constants independent of the forces and
the phases. The point of the plateau over `R e`, placed in space by the frame of the bridge, lies on the auxiliary normal through the point of the critical catenoid with marked conformal
coordinate `Φ(R e)`. -/
theorem stacking_cuts {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ)
    {d : ℝ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A r₀ : ℝ, 0 < r₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M),
      0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M + 2 → ∀ (j) (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : ℝ → ℝ → ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) →
        (∀ y ∈ ball (0 : Pl) r₀, ‖X y‖ < κ ∧ middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, uncurry B y)) →
        let v := stackGap W (M + 2) a s α i j
        halfInnerData A r₀ τ (s i j) (stackGapSlope (M + 2) a s α i j) β B v → StackCuts χ C τ (a i j) (stackMiddle a u i j) (stackMiddleSlope a u i j) (uncurry B) v := by
  have d3 : 0 < min d 3 := lt_min hd (by norm_num)
  have mids (i : Fin (M + 2)) := middle_graph_neumann (J := middlePoles (stackingHeightSourceCount N) i.val) hW d3 (show 2 * Real.pi - min d 3 < 2 * Real.pi by linarith)
  choose ε hε mids using mids
  let κ := Finset.univ.inf' Finset.univ_nonempty ε
  have hκ : 0 < κ := (Finset.lt_inf'_iff _).mpr fun i _ => hε i
  have κε (i : Fin (M + 2)) : κ ≤ ε i := Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨κ, hκ, fun A r₀ hr₀ => ?_⟩
  obtain ⟨rg, hrg, gapN⟩ := stackGap_neumann hW hd
  let L := max 1 (max A (28 * A))
  have L1 : 1 ≤ L := le_max_left _ _
  have L2 : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have L3 : 28 * A ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m₁, hm₁, pc⟩ := plateau_circle true (α := β) L1 hr₀
  let Kc : Set Pl := {(4 / 5 : ℝ)} ×ˢ Icc (-Real.pi) Real.pi
  obtain ⟨ρ₀, C, P₀, hρ₀, hC, cut⟩ := recentred_cut_uniform hχ hs h1 (K := Kc) (isCompact_singleton.prod isCompact_Icc) (by
    rintro ⟨c, θ⟩ ⟨hc, -⟩; obtain rfl : c = 4 / 5 := hc; constructor <;> norm_num)
  obtain ⟨S₁, hS₁, slope⟩ := stack_slope_bound N M hd
  obtain ⟨S₂, hS₂, fac⟩ := stackFactor_log N M
  let S := S₁ + S₂
  have hS : 0 ≤ S := add_nonneg hS₁ hS₂
  obtain ⟨Km, rm, hKm, -, small⟩ := stack_middle_graph_small hW N M hd hκ
  refine ⟨C * (4 + S), by positivity, ?_⟩
  have pos5 : 0 < min (min (rg / 4) (r₀ / 4)) (min (min (ρ₀ / (S + 1)) (κ / (Km + 1))) (min (d / 3) (1 / 2))) := by positivity
  filter_upwards [pc, fac, small, cut_sizes hm₁ hρ₀, root_log_small pos5, self_mem_nhdsWithin] with τ pc fac small sz rl ht
  have ht : 0 < τ := ht
  intro w q z hq hq1 hz sep data α a s u i hi j ψ X B hψ gr v inner
  delta StackCuts
  intro R sign hsg
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨r1, r2, r3⟩ := rl
  simp only [le_min_iff] at r1 r2
  obtain ⟨⟨r11, r12⟩, ⟨r13, r14⟩, r15, r16⟩ := r1
  obtain ⟨-, ⟨r23, r24⟩, -, r26⟩ := r2
  have tl : τ * |Real.log τ| = Real.sqrt τ * (Real.sqrt τ * |Real.log τ|) := by rw [← mul_assoc, sq]
  have t1 : τ < 1 := by nlinarith
  have τd : 3 * τ ≤ d := by nlinarith
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sz
  -- the displacement of the frame
  let o := stackMiddle a u i j
  let p := stackMiddleSlope a u i j
  have ho : |o| ≤ S₂ * (τ * |Real.log τ|) := (stack_middle_bound hq hq1 ht t1 hz sep τd data i hi j).1.trans fac
  have hp : |p| ≤ S₁ * (τ * |Real.log τ|) := (slope τ ht t1 w q z hq hq1 hz sep data i hi j).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le r3) hS₁)
  have T0 : 0 ≤ τ * |Real.log τ| := by positivity
  have hq0 : ‖((o, p) : Pl)‖ ≤ S * (τ * |Real.log τ|) := by
    refine max_le (ho.trans (mul_le_mul_of_nonneg_right (by simp only [S]; linarith) T0)) (hp.trans (mul_le_mul_of_nonneg_right (by simp only [S]; linarith) T0))
  have hqR : ‖((o, p) : Pl)‖ ≤ ρ₀ * R := by
    rw [le_div_iff₀ (by positivity)] at r23
    refine hq0.trans ?_
    rw [tl]
    have a1 : S * (Real.sqrt τ * |Real.log τ|) ≤ ρ₀ := by
      have : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
      linarith
    calc S * (Real.sqrt τ * (Real.sqrt τ * |Real.log τ|)) = S * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by ring
      _ ≤ ρ₀ * R := mul_le_mul a1 (by simp only [R]; linarith) hρ.le hρ₀.le
  -- the heights
  obtain ⟨⟨k, η, mid⟩, i1, i2, i3, i4, igap, -⟩ := inner
  have mid := mid β hβ hβ1
  have A0 : 0 ≤ A := by by_contra h; nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) i1]
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht A0 i1 hβ hβ1 igap
  have jets := pc _ 0 _ sign k η _ (uncurry B) v i1 (i3.trans (mul_le_mul_of_nonneg_right L2 ht.le))
    (by rw [abs_zero, zero_add]; exact i4.trans (mul_le_mul_of_nonneg_right L2 i1.le)) hsg (middleGraph_mono L2 mid) mQ (nQ.trans (mul_le_mul_of_nonneg_right L3 (by positivity)))
  -- the edge condition
  have sB (y : Pl) (hy : y ∈ ball (0 : Pl) r₀) : ContDiffAt ℝ ∞ (uncurry B) y := mid.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨b1, b2, b3, b4⟩, -⟩, -⟩ := small w q z hq hq1 hz sep data i hi j
  have kl : Km * (τ * |Real.log τ|) < κ := by
    rw [le_div_iff₀ (by positivity)] at r24
    have e1 : τ * |Real.log τ| ≤ 1 / 2 * (Real.sqrt τ * |Real.log τ|) := by rw [tl]; exact mul_le_mul_of_nonneg_right r16 (by positivity)
    have e2 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
    nlinarith
  have wn : ‖middleWeight s i (M + 2)‖ < κ := ((pi_norm_le_iff_of_nonneg (by positivity)).mpr b4).trans_lt kl
  let I : Fin (M + 2) := ⟨i, hi.2⟩
  have nB : ∀ t : ℝ, |t| < r₀ → fderiv ℝ (uncurry B) (0, t) (1, 0) = 0 :=
    mids I o p ((α i + α (i + 1)) / 2) (middleWeight s i (M + 2)) ψ (b1.trans_le (κε I)) (b2.trans_le (κε I)) ((b3.trans_lt kl).trans_le (κε I)) (wn.trans_le (κε I)) hψ
      (uncurry B) X r₀ (fun y hy => ⟨(gr y hy).1.trans_le (κε I), (gr y hy).2⟩) sB
  have nn (y : ℝ) (hy : |y| = R) : edgeNeumann (fun x => uncurry B x + sign * gapPlane v x) y := by
    have y1 : |y| < r₀ := by rw [hy]; simp only [R]; linarith
    have y2 : |y| < rg := by rw [hy]; simp only [R]; linarith
    have y0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hy; exact s1.ne hy
    have e1 : edgeNeumann (uncurry B) y := ⟨_, (sB (0, y) (by rw [mem_ball_zero_iff]; simpa [Prod.norm_def] using y1)).of_le (by simp), EventuallyEq.rfl, nB y y1⟩
    exact e1.add ((edgeNeumann.const sign).mul (gapN N M w z s α sep i hi j y y0 y2))
  let h : ℂ → ℝ := fun e => pull (uncurry B) (R • dir e) + sign * v (R • dir e)
  have nh (e : ℂ) (n1 : ‖e‖ = 1) (h0 : e.re = 0) : fderivWithin ℝ h (unitRing true) e 1 = 0 := by
    have e2 : R • e = ⟨0, R * e.im⟩ := Complex.ext (by rw [Complex.smul_re, h0, smul_zero]) (by rw [Complex.smul_im, smul_eq_mul])
    have ni : |e.im| = 1 := by
      have h := Complex.sq_norm e
      rw [n1, Complex.normSq_apply, h0] at h
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; linarith)
    obtain ⟨g1, g2⟩ := edge_transfer (nn (R * e.im) (by rw [abs_mul, ni, mul_one]; exact abs_of_pos s1))
    rw [← e2] at g1 g2
    exact ray_neumann n1 h0 g1 s1.le g2
  obtain ⟨c1, c2⟩ := cut (4 / 5) (a i j) ⟨rfl, (Real.Angle.neg_pi_lt_toReal (a i j)).le, Real.Angle.toReal_le_pi (a i j)⟩ (o, p) R _ h s1 s2 s3 s4 s5 hqR jets nh
  refine ⟨fun y => P₀ (4 / 5, Real.Angle.toReal (a i j)) (recentre (o, p) y), ?_, fun e he n1 => ?_⟩
  · obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c1
    refine ⟨d1, d2, d3, d4, d5, fun j hj w hw => (d6 j hj w hw).trans ?_, d7⟩
    have x1 : ‖((o, p) : Pl)‖ / R ≤ S * (Real.sqrt τ * |Real.log τ|) := by
      rw [div_le_iff₀ s1]
      refine hq0.trans ?_
      rw [tl]
      have : 0 ≤ S * (Real.sqrt τ * |Real.log τ|) * Real.sqrt τ := by positivity
      linarith
    have x2 : Real.sqrt τ ≤ Real.sqrt τ * |Real.log τ| := le_mul_of_one_le_right hρ.le r3
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have x3 := add_le_add s6 x1
    refine le_trans x3 ?_
    linarith
  · obtain ⟨t, t2, t3⟩ := c2 e he n1
    refine ⟨t, t2.trans ?_, ?_⟩
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      have x1 : ‖((o, p) : Pl)‖ ≤ S * Real.sqrt τ := by
        refine hq0.trans (mul_le_mul_of_nonneg_left ?_ hS)
        rw [tl]
        refine mul_le_of_le_one_right hρ.le ?_
        linarith
      simp only [R]; linarith
    · have de : dir e = e := by rw [dir, n1, inv_one, one_smul]
      have hh : h e = articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) ((R • e).re, (R • e).im) := by simp only [h, de]; rfl
      have pt : articlePregluingVerticalGraphPoint (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) ((R • e).re, (R • e).im) = chartVec (R • e, h e) := split_point (chartSplit_vec _) hh.symm
      rw [pt, stackFrame_recentre]
      exact t3


end Steklov.Realization.Analytic.Collar
