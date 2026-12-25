module

public import SteklovLean.Realization.Finite.BridgeCoreJet
public import SteklovLean.Realization.Nonlinear.HalfNeckEdge

@[expose] public section

/-! **lem:nonlinear, first assertion: the half necks are charts of the surface**, for all small scales. `half_neck_charts`: over the closed strip `|σ| ≤ S`, `|φ| ≤ π/2` the half neck runs in the half bridge, extends to a `C²` map near every point,
its derivative is bounded below by half the local scale `a cosh σ`, and at the edges the derivative in `φ` is a nonzero multiple of the position vector. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- **The derivative of a chart close to a catenoid**, also at the boundary of the patch where the closeness is known. -/
theorem immersion_bound {a C : ℝ} (ha : 0 < a) {x : ℝ × ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hx : x ∈ closure D) {Y E : ℝ × ℝ → ExteriorAmbient} (hE : ContDiffAt ℝ 2 E x) (eq : ∀ᶠ y in 𝓝 x, y ∈ D → Y y = E y) (c0 : ExteriorAmbient)
    (bd : C3Bound D (C * (a * Real.cosh x.1)) (fun y => (a * Real.cosh x.1)⁻¹ • (Y y - (c0 + a • cat y.1 y.2)))) (small : C * (a * Real.cosh x.1) ≤ 1 / 2) (v : ℝ × ℝ) :
    a * Real.cosh x.1 / 2 * ‖v‖ ≤ ‖fderiv ℝ E x v‖ ∧ ‖fderiv ℝ E x v‖ ≤ 3 * (a * Real.cosh x.1) * ‖v‖ := by
  set r := a * Real.cosh x.1 with hr
  have r0 : 0 < r := mul_pos ha (Real.cosh_pos _)
  let W : ℝ × ℝ → ExteriorAmbient := fun y => cat y.1 y.2
  have sW : ContDiff ℝ ∞ W := cat_smooth
  haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have cont : ContinuousAt (fun y => ‖fderiv ℝ E y - a • fderiv ℝ W y‖) x :=
    (((hE.fderiv_right (m := 0) (by norm_num)).continuousAt).sub ((sW.continuous_fderiv (by simp)).continuousAt.const_smul a)).norm
  have key : ‖fderiv ℝ E x - a • fderiv ℝ W x‖ ≤ r / 2 := by
    refine le_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := D))) ?_
    filter_upwards [(eventually_eventually_nhds.mpr eq).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyD
    have ger : E =ᶠ[𝓝 y] fun z => (c0 + a • W z) + r • (r⁻¹ • (Y z - (c0 + a • W z))) := by
      filter_upwards [hy, hD.mem_nhds hyD] with z h1 h2
      rw [← h1 h2, smul_smul, mul_inv_cancel₀ r0.ne', one_smul]; abel
    have dh : DifferentiableAt ℝ (fun z => r⁻¹ • (Y z - (c0 + a • W z))) y := (bd.smooth.contDiffAt (hD.mem_nhds hyD)).differentiableAt (by norm_num)
    have dW : DifferentiableAt ℝ W y := sW.contDiffAt.differentiableAt (by simp)
    have nb := bd.bound 1 (by norm_num) y hyD
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at nb
    have H := ((dW.hasFDerivAt.const_smul a).const_add c0).add (dh.hasFDerivAt.const_smul r)
    have H' : fderiv ℝ E y = a • fderiv ℝ W y + r • fderiv ℝ (fun z => r⁻¹ • (Y z - (c0 + a • W z))) y := ger.fderiv_eq.trans H.fderiv
    rw [H', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r0.le]
    calc r * _ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left (nb.trans small) r0.le
      _ = _ := by ring
  have e1 := (fderiv ℝ E x - a • fderiv ℝ W x).le_opNorm v
  have e2 : ‖(fderiv ℝ E x - a • fderiv ℝ W x) v‖ ≤ r / 2 * ‖v‖ := e1.trans (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  obtain ⟨b1, b2⟩ := SteklovLean.Realization.Finite.InitialError.cat_fderiv_bounds x v
  have e3 : fderiv ℝ E x v = a • fderiv ℝ W x v + (fderiv ℝ E x - a • fderiv ℝ W x) v := by
    change _ = _ + (fderiv ℝ E x v - a • fderiv ℝ W x v); abel
  have e4 : ‖a • fderiv ℝ W x v‖ = a * ‖fderiv ℝ W x v‖ := by rw [norm_smul, Real.norm_of_nonneg ha.le]
  have b1' := mul_le_mul_of_nonneg_left b1 ha.le
  have b2' := mul_le_mul_of_nonneg_left b2 ha.le
  have n0 := mul_nonneg r0.le (norm_nonneg v)
  constructor
  · have := norm_sub_norm_le (a • fderiv ℝ W x v) (-((fderiv ℝ E x - a • fderiv ℝ W x) v))
    rw [sub_neg_eq_add, ← e3, norm_neg, e4] at this
    have h : a * (Real.cosh x.1 * ‖v‖) = r * ‖v‖ := by rw [hr]; ring
    change a * (Real.cosh x.1 * ‖v‖) ≤ a * ‖fderiv ℝ W x v‖ at b1'
    linarith
  · have := norm_add_le (a • fderiv ℝ W x v) ((fderiv ℝ E x - a • fderiv ℝ W x) v)
    rw [← e3, e4] at this
    have h : a * (2 * Real.cosh x.1 * ‖v‖) = 2 * (r * ‖v‖) := by rw [hr]; ring
    change a * ‖fderiv ℝ W x v‖ ≤ a * (2 * Real.cosh x.1 * ‖v‖) at b2'
    linarith

/-- **The half necks are charts of the surface.** -/
theorem half_neck_charts {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (D : StackHalfBridge) (s η S : ℝ) (B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ), D.χ = χ → D.valid (Real.sqrt t) → heightsRegular D (Real.sqrt t) →
      (∀ y, |y| < 4 * Real.sqrt t → DifferentiableAt ℝ (Function.uncurry D.B) (0, y) ∧ fderiv ℝ (Function.uncurry D.B) (0, y) (1, 0) = 0) →
      (∀ d y : ℝ, |d| = 1 → D.a * (Real.cosh 1 + 1) < |y| → |y| < 4 * Real.sqrt t → edgeNeumann (D.collar (Real.sqrt t) d) y) →
      D.a ≤ K * t → |(0 : ℝ)| + |D.c| ≤ K * D.a → EqOn (Function.uncurry D.B) B' (closedBall 0 (4 * Real.sqrt t)) → MiddleGraph true α K r₀ D.k s η B' →
      MemScaledHolder (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail D.a ‖x‖ + sphericalTail true D.a x + ((0 : ℝ) * x.re + D.c * x.im))) →
      scaledHolderNorm (matchingRing true (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail D.a ‖x‖ + sphericalTail true D.a x + ((0 : ℝ) * x.re + D.c * x.im))) ≤ K * (D.a * |Real.log t| ^ 2 * t) →
      (∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail true χ (Real.sqrt t) D.a D.k (0 : ℝ) D.c sign B' F → IsBridgeTail true χ (Real.sqrt t / 2) D.a D.k (0 : ℝ) D.c sign B' F →
        ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (true = true → 0 < x.re) →
          D.collar (Real.sqrt t) sign (x.re, x.im) = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x) →
      0 < S → D.a * Real.cosh S = 5 / 2 * Real.sqrt t →
      let Y := neckPiece true χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) (fun sign z => D.collar (Real.sqrt t) sign (z.re, z.im))
      ∀ x : ℝ × ℝ, |x.1| ≤ S → |x.2| ≤ Real.pi / 2 → Y x ∈ range (D.rectangle (Real.sqrt t)) ∧
        ∃ E : ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ 2 E x ∧ Y =ᶠ[𝓝[halfStrip] x] E ∧
          (∀ w, D.a * Real.cosh x.1 / 2 * ‖w‖ ≤ ‖fderiv ℝ E x w‖ ∧ ‖fderiv ℝ E x w‖ ≤ 3 * (D.a * Real.cosh x.1) * ‖w‖) ∧
          (x.2 = Real.pi / 2 ∨ x.2 = -(Real.pi / 2) → ∃ l : ℝ, l ≠ 0 ∧ HasDerivAt (fun s => E (x.1, s)) (l • E x) x.2) := by
  have K0 : 0 < K := by linarith
  obtain ⟨C₁, hC₁, close⟩ := neck_piece_close hc he hs hn hm hψ h0 h1 hM hK hr₀ true ha ha1
  obtain ⟨ε₂, C₂, hε₂, hC₂, core⟩ := forced_neck hc he hs hm true ha ha1 K0 hr₀ K0
  obtain ⟨ε₃, C₃, hε₃, hC₃, ends⟩ := neck_end hc he hs hm hψ h0 h1 hM true (α := α) K0 hr₀ K0
  filter_upwards [close, neck_ring_size hc he hs hm hψ h0 h1 hM true (α := α) hK hr₀, self_mem_nhdsWithin,
    sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < min (min (ε₂ / 3) (ε₃ / 3)) (min (1 / 4) (1 / (5 * (C₁ + 1)))) by positivity))] with t close size ht small
  intro D s η S B' v hχ hv reg nB nC hat hbc eB mid mQ nQ hI hS hcut Y x hx1 hx2
  subst hχ
  change 0 < t at ht
  obtain ⟨s12, s34⟩ := lt_min_iff.mp small
  obtain ⟨s1, s2⟩ := lt_min_iff.mp s12
  obtain ⟨s3, s4⟩ := lt_min_iff.mp s34
  rw [lt_div_iff₀ (by positivity)] at s4
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hp : 0 < D.a := hv.2.1.1
  obtain ⟨S4, a16, ring⟩ := size D.a 0 D.c D.k s η S B' hp hat hbc mid hS hcut
  have x24 : |x.2| ≤ 4 := hx2.trans (by linarith [Real.pi_le_four])
  have sc : D.a * Real.cosh x.1 ≤ 5 / 2 * Real.sqrt t := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; exact hx1)) hp.le
  -- near the point only the values of the middle graph in the ball enter
  have foot : ∀ᶠ y : ℝ × ℝ in 𝓝 x, D.a * Real.cosh y.1 < 4 * Real.sqrt t :=
    (show Continuous fun y : ℝ × ℝ => D.a * Real.cosh y.1 by fun_prop).continuousAt.eventually_lt_const (by linarith)
  have pre (y : ℝ × ℝ) (hy : D.a * Real.cosh y.1 < 4 * Real.sqrt t) : preBridge true D.χ D.a D.k 0 D.c (Function.uncurry D.B) y = preBridge true D.χ D.a D.k 0 D.c B' y :=
    congrArg (· + forceVector D.χ D.a 0 D.c y.1 y.2) (rawPoint_congr' true (k := D.k) y (eB (mem_closedBall_zero_iff.mpr ((InitialError.foot_norm hp y).trans hy.le))))
  have bri (y : ℝ × ℝ) (hy : D.a * Real.cosh y.1 < 4 * Real.sqrt t) : forcedBridge true D.χ D.a D.k 0 D.c (Function.uncurry D.B) y = forcedBridge true D.χ D.a D.k 0 D.c B' y :=
    congrArg sphereChart (pre y hy)
  have cr : ContDiffAt ℝ 2 (coreChart D) x := by
    obtain ⟨m, n⟩ := core B' D.k s η D.a 0 D.c mid hp hbc x x24 (by linarith)
    have r0 : 0 < D.a * Real.cosh x.1 := mul_pos hp (Real.cosh_pos _)
    have sm := (C3Bound.of_scaled isOpen_ball m n).smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have sW : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => cat y.1 y.2) x := cat_smooth.contDiffAt.of_le (by simp)
    have := (sm.const_smul (D.a * Real.cosh x.1)).add (contDiffAt_const (c := bridgeCentre true) |>.add (sW.const_smul D.a))
    refine (this.of_le (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [foot] with y hy
    change forcedBridge true D.χ D.a D.k 0 D.c (Function.uncurry D.B) y = _
    rw [bri y hy]
    simp only [smul_smul]
    rw [mul_inv_cancel₀ r0.ne', one_smul]
    exact (sub_add_cancel _ _).symm
  have sh (q : S - 1 ≤ |x.1|) : ShiftFacts D.χ ψ S D.a D.k D.c (Real.sqrt t) (Function.uncurry D.B) x := by
    obtain ⟨bE, pE⟩ := ends B' D.k s η D.a 0 D.c S mid hp hbc x (by linarith) x24 (by linarith)
    have cE := (bE.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
    -- the bounds of the radius extend to the inner end of the range by continuity
    have rg : Real.sqrt t / 2 ≤ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ∧ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ≤ 3 * Real.sqrt t := by
      rcases q.lt_or_eq with q | q
      · exact ring x hx1 x24 q
      let d : ℝ := SignType.sign x.1
      have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; linarith
      have dx : d * x.1 = |x.1| := by
        rcases lt_or_gt_of_ne x0 with h | h
        · simp [d, sign_neg h, abs_of_neg h]
        · simp [d, sign_pos h, abs_of_pos h]
      have dd : |d| = 1 := by
        rcases lt_or_gt_of_ne x0 with h | h
        · simp [d, sign_neg h]
        · simp [d, sign_pos h]
      have d2 : d * d = 1 := by rw [← abs_mul_abs_self, dd, one_mul]
      let γ : ℝ → ℝ × ℝ := fun e => (x.1 + e * d, x.2)
      have γ0 : γ 0 = x := by simp [γ]
      have cγ : Continuous γ := by unfold γ; fun_prop
      have cN : ContinuousAt (fun y => ‖ringC D.a (y + endShift true D.χ ψ S D.a D.k 0 D.c y)‖) x := by
        have c1 : Continuous fun y : ℝ × ℝ => ‖ringC D.a y‖ := by
          have : (fun y : ℝ × ℝ => ‖ringC D.a y‖) = fun y => D.a * Real.cosh y.1 := funext fun y => norm_ringC hp y
          rw [this]; fun_prop
        exact c1.continuousAt.comp (f := fun y => y + endShift true D.χ ψ S D.a D.k 0 D.c y) (continuousAt_id.add cE.continuousAt)
      have lim : Tendsto (fun e => ‖ringC D.a (γ e + endShift true D.χ ψ S D.a D.k 0 D.c (γ e))‖) (𝓝[>] 0) (𝓝 ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖) := by
        have : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
          have := cγ.continuousAt.tendsto (x := (0 : ℝ))
          rw [γ0] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact cN.tendsto.comp this
      have ev : ∀ᶠ e in 𝓝[>] (0 : ℝ), Real.sqrt t / 2 ≤ ‖ringC D.a (γ e + endShift true D.χ ψ S D.a D.k 0 D.c (γ e))‖ ∧ ‖ringC D.a (γ e + endShift true D.χ ψ S D.a D.k 0 D.c (γ e))‖ ≤ 3 * Real.sqrt t := by
        filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with e e0 e1
        change 0 < e at e0
        have ab : |(γ e).1| = |x.1| + e := by
          have : (γ e).1 = d * (|x.1| + e) := by change x.1 + e * d = _; rw [← dx]; linear_combination (-x.1) * d2
          rw [this, abs_mul, dd, one_mul, abs_of_nonneg (by positivity)]
        exact ring (γ e) (by rw [ab]; linarith) x24 (by rw [ab]; linarith)
      exact ⟨ge_of_tendsto lim (ev.mono fun _ h => h.1), le_of_tendsto lim (ev.mono fun _ h => h.2)⟩
    refine ⟨cE, (pE x (mem_ball_self one_pos)).1 rfl rfl, ?_, rg.1, rg.2⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos), foot] with y hy hf X hX q'
    rw [pre y hf] at hX
    rw [bri y hf]
    exact (pE y hy).2.1 X hX q'
  refine ⟨half_neck_mem hv hR S4 hcut a16 ψ hx2 fun q => ring x hx1 x24 q, ?_⟩
  obtain ⟨E, sE, eE, edge⟩ := half_neck_extension hv hR (by linarith) S4 hcut a16 reg nB nC ψ hx1 hx2 cr sh
  refine ⟨E, sE, eE, ?_, edge⟩
  -- the derivative
  obtain ⟨F, tail, bd⟩ := close D.a 0 D.c D.k s η S B' v hp hat hbc mid mQ nQ hS hcut
  let U : Set (ℝ × ℝ) := ball x 1 ∩ {y | |y.1| < S + 1 / 8 ∧ |y.2| < Real.pi / 2}
  have oU : IsOpen U := isOpen_ball.inter ((isOpen_lt (f := fun y : ℝ × ℝ => |y.1|) (by fun_prop) continuous_const).inter (isOpen_lt (f := fun y : ℝ × ℝ => |y.2|) (by fun_prop) continuous_const))
  obtain ⟨b1, b2⟩ := bd x U x24 oU inter_subset_left fun y hy => ⟨hy.2.1, fun _ => hy.2.2⟩
  have xU : x ∈ closure U := by
    let γ : ℝ → ℝ × ℝ := fun e => (x.1, (1 - e) * x.2)
    have cγ : Continuous γ := by unfold γ; fun_prop
    have γ0 : γ 0 = x := by simp [γ]
    have lim : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
      have := cγ.continuousAt.tendsto (x := (0 : ℝ))
      rw [γ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto lim ?_
    filter_upwards [lim.eventually (isOpen_ball.mem_nhds (mem_ball_self one_pos)), self_mem_nhdsWithin, (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with e e1 e0 e2
    change 0 < e at e0
    refine ⟨e1, by change |x.1| < _; linarith, ?_⟩
    change |(1 - e) * x.2| < _
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - e)]
    nlinarith [Real.pi_pos, abs_nonneg x.2]
  refine immersion_bound hp oU xU sE ?_ (bridgeCentre true) b1 ?_
  · filter_upwards [eventually_nhdsWithin_iff.mp eE] with y h1 h2
    rw [← h1 h2.2.2.le]
    exact (neckPiece_actual_eq (I := fun sign z => D.collar (Real.sqrt t) sign (z.re, z.im)) (ψ := ψ) hp hS (by linarith) hcut ht eB tail hI (fun _ => h2.2.2) (b2 y h2)).symm
  · calc C₁ * (D.a * Real.cosh x.1) ≤ C₁ * (5 / 2 * Real.sqrt t) := mul_le_mul_of_nonneg_left sc hC₁
      _ ≤ 1 / 2 := by nlinarith


end Steklov.Realization.Nonlinear
