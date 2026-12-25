module

public import SteklovLean.Realization.Finite.PatchFreeBoundary
public import SteklovLean.Realization.Nonlinear.HalfNeckSurface

@[expose] public section

/-! **lem:nonlinear, first assertion: the half necks at the edges.** Near every point of the closed half neck the chart extends to a `C²` map of the plane, and at the edges `φ = ±π/2` its derivative in `φ` is a nonzero multiple of the
position vector. So the condition `∂_φ u = 0` of the height spaces is the Neumann condition of lem:auxgraph(2). -/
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

/-- **The direction of the Neumann condition.** If the derivative along `w` is a nonzero multiple of the position vector, then every direction that is sent to `-E p` is a multiple of `w`; a derivative that vanishes on `w` vanishes there. -/
theorem neumann_direction {E' : ℝ × ℝ →L[ℝ] ExteriorAmbient} (inj : Function.Injective E') {X : ExteriorAmbient} {w ν : ℝ × ℝ} {l : ℝ} (hl : l ≠ 0) (h : E' w = l • X) (hν : E' ν = -X) {u' : ℝ × ℝ →L[ℝ] ℝ} (hu : u' w = 0) : u' ν = 0 := by
  have : ν = (-l⁻¹) • w := inj (by rw [hν, map_smul, h, smul_smul, neg_mul, inv_mul_cancel₀ hl, neg_smul, one_smul])
  rw [this, map_smul, hu, smul_zero]

/-- On the side `d` the bridge is the graph of the collar. -/
theorem bridge_on_collar {D : StackHalfBridge} {ρ d : ℝ} (hv : D.valid ρ) (hd : |d| = 1) {w : ℝ × ℝ} (hw : |w.2| ≤ Real.pi / 2) (h1 : 0 ≤ d * w.1)
    (hr : D.a * (Real.cosh 1 + 1) ≤ forcedFactor D.χ D.a D.k D.c w.1 w.2) (hr' : forcedFactor D.χ D.a D.k D.c w.1 w.2 ≤ ρ) :
    preBridge true D.χ D.a D.k 0 D.c (Function.uncurry D.B) w 2 = (fun z : ℂ => D.collar ρ d (z.re, z.im)) (horizontal (preBridge true D.χ D.a D.k 0 D.c (Function.uncurry D.B) w)) := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _, _⟩ := hv
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  set r := forcedFactor D.χ D.a D.k D.c w.1 w.2 with hrr
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨_, _, u⟩ := tailParam_spec c1 c2 c3 c4 c5 d1 d2 d3 hr hd hw
  have e := u w.1 h1 rfl
  have q : ((horizontal (preBridge true D.χ D.a D.k 0 D.c (Function.uncurry D.B) w)).re, (horizontal (preBridge true D.χ D.a D.k 0 D.c (Function.uncurry D.B) w)).im) = ray w.2 r := by
    rw [horizontal_bridge]; rfl
  change _ = D.collar ρ d _
  rw [q, collar_tail hρ (by rw [flatRadius_ray r0.le]; exact hr')]
  unfold tailHeight
  simp only [ray_square, Real.sqrt_sq r0.le, ray_half_angle r0 hw, ← e]
  rfl

/-- The rectification at one point near the cut: smooth, with vanishing normal derivative at the edges, and the bridge is the shifted graph. -/
structure ShiftFacts (χ ψ : ℝ → ℝ) (S a k c ρ : ℝ) (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 (endShift true χ ψ S a k 0 c) x
  edge : x.2 = Real.pi / 2 ∨ x.2 = -(Real.pi / 2) → HasDerivAt (fun s => (endShift true χ ψ S a k 0 c (x.1, s)).1) 0 x.2
  graph : ∀ᶠ v in 𝓝 x, ∀ X : ℂ → ℝ, preBridge true χ a k 0 c B v 2 = X (horizontal (preBridge true χ a k 0 c B v)) → |v.1| ≤ S - 1 →
    ringSurface true a X (v + endShift true χ ψ S a k 0 c v) = forcedBridge true χ a k 0 c B v
  low : ρ / 2 ≤ ‖ringC a (x + endShift true χ ψ S a k 0 c x)‖
  high : ‖ringC a (x + endShift true χ ψ S a k 0 c x)‖ ≤ 3 * ρ

/-- **The half neck near a point of the closed strip.** -/
theorem half_neck_extension {D : StackHalfBridge} {ρ S : ℝ} (hv : D.valid ρ) (hρ : 0 < ρ) (hρ1 : 4 * ρ < 1) (hS : 4 ≤ S) (hcut : D.a * Real.cosh S = 5 / 2 * ρ) (ha : D.a * 16 ≤ ρ) (reg : heightsRegular D ρ)
    (nB : ∀ y, |y| < 4 * ρ → DifferentiableAt ℝ (Function.uncurry D.B) (0, y) ∧ fderiv ℝ (Function.uncurry D.B) (0, y) (1, 0) = 0)
    (nC : ∀ d y : ℝ, |d| = 1 → D.a * (Real.cosh 1 + 1) < |y| → |y| < 4 * ρ → edgeNeumann (D.collar ρ d) y) (ψ : ℝ → ℝ) {x : ℝ × ℝ} (h1 : |x.1| ≤ S) (h2 : |x.2| ≤ Real.pi / 2)
    (core : ContDiffAt ℝ 2 (coreChart D) x) (shift : S - 1 ≤ |x.1| → ShiftFacts D.χ ψ S D.a D.k D.c ρ (Function.uncurry D.B) x) :
    ∃ E : ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ 2 E x ∧
      neckPiece true D.χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) (fun sign z => D.collar ρ sign (z.re, z.im)) =ᶠ[𝓝[halfStrip] x] E ∧
      (x.2 = Real.pi / 2 ∨ x.2 = -(Real.pi / 2) → ∃ l : ℝ, l ≠ 0 ∧ HasDerivAt (fun s => E (x.1, s)) (l • E x) x.2) := by
  have hv' := hv
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _, _⟩ := hv'
  have fac (v : ℝ × ℝ) (hv2 : |v.2| ≤ Real.pi / 2) := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 v.1 hv2)
  have cosEdge (h : x.2 = Real.pi / 2 ∨ x.2 = -(Real.pi / 2)) : Real.cos x.2 = 0 ∧ Real.sin x.2 ≠ 0 ∧ |Real.sin x.2| = 1 := by rcases h with h | h <;> rw [h] <;> simp
  have small (v : ℝ × ℝ) (q : |v.1| ≤ S - 1) : D.a * Real.cosh v.1 + D.a / 2 < ρ := by
    have := mul_le_mul_of_nonneg_left (cosh_before_cut hS q) d1.le
    nlinarith
  rcases lt_or_ge |x.1| (S - 1) with q | q
  · refine ⟨coreChart D, core, ?_, fun h => ?_⟩
    · have : ∀ᶠ v : ℝ × ℝ in 𝓝 x, |v.1| < S - 1 := (show Continuous fun v : ℝ × ℝ => |v.1| by fun_prop).continuousAt.eventually_lt_const q
      refine (this.mono fun v hv => ?_).filter_mono nhdsWithin_le_nhds
      simp only [neckPiece, ite_eq_left hv.le]
      rfl
    · obtain ⟨cφ, sφ, s1⟩ := cosEdge h
      have ch : 1 ≤ Real.cosh x.1 := Real.one_le_cosh _
      have sm := small x q.le
      have f0 : forcedFactor D.χ D.a D.k D.c x.1 x.2 ≠ 0 := by
        have := (fac x h2).1
        have : D.a ≤ D.a * Real.cosh x.1 := le_mul_of_one_le_right d1.le ch
        intro h; linarith
      have in' : |D.a * Real.cosh x.1 * Real.sin x.2| < 4 * ρ := by
        rw [abs_mul, s1, mul_one, abs_of_pos (mul_pos d1 (Real.cosh_pos _))]; linarith
      have der := forced_angular_local D.χ D.a D.k D.c D.B x.1 x.2 (h.imp id fun h => by rw [h]; ring) (nB _ in').1 (nB _ in').2
      let Y := forcedHalf D.χ D.a D.k D.c D.B x.1 x.2
      have Y0 : Y.ofLp 0 = 0 := by
        change forcedHalf D.χ D.a D.k D.c D.B x.1 x.2 0 = 0
        rw [forced_first, cφ, zero_mul]
      have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom, Y0]; positivity
      have H := (sphereChart_hasFDerivAt Y den.ne').comp_hasDerivAt x.2 der
      rw [map_smul, sphereChartDerivative_boundary_axis Y Y0, smul_smul] at H
      exact ⟨_, mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr sφ) f0) (inv_ne_zero den.ne'), H⟩
  -- the collar
  have sh := shift q
  let g : ℝ × ℝ → ℝ × ℝ := endShift true D.χ ψ S D.a D.k 0 D.c
  let P : ℝ × ℝ → ℝ × ℝ := fun v => (D.a * (Real.cosh (v.1 + (g v).1) * Real.cos v.2), D.a * (Real.cosh (v.1 + (g v).1) * Real.sin v.2))
  have ringP (v : ℝ × ℝ) : ringC D.a (v + g v) = ⟨(P v).1, (P v).2⟩ := by
    have e : (v + g v).2 = v.2 := add_zero v.2
    unfold ringC
    rw [e]; rfl
  have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; linarith
  let d : ℝ := SignType.sign x.1
  have sg : |d| = 1 := by
    rcases lt_or_gt_of_ne x0 with h | h
    · simp [d, sign_neg h]
    · simp [d, sign_pos h]
  have near : ∀ᶠ v : ℝ × ℝ in 𝓝 x, ((SignType.sign v.1 : SignType) : ℝ) = d ∧ 0 ≤ d * v.1 := by
    rcases lt_or_gt_of_ne x0 with h | h
    · filter_upwards [continuous_fst.continuousAt.eventually_lt_const h] with v hv
      simp only [d, sign_neg h, sign_neg hv]; simp [le_of_lt hv]
    · filter_upwards [continuous_fst.continuousAt.eventually_const_lt h] with v hv
      simp only [d, sign_pos h, sign_pos hv]; simp [le_of_lt hv]
  have fr : flatRadius (P x) = ‖ringC D.a (x + g x)‖ := by
    rw [ringP]
    unfold flatRadius articlePregluingRadiusSq
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    change (P x).1 ^ 2 + (P x).2 ^ 2 = _
    ring
  have hP (v : ℝ × ℝ) (hv2 : |v.2| ≤ Real.pi / 2) : P v ∈ halfPlane := mul_nonneg d1.le (mul_nonneg (Real.cosh_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hv2)))
  have lo : D.a * (Real.cosh 1 + 1) < flatRadius (P x) := by
    have c1' : Real.cosh 1 ≤ 3 := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_one_lt_d9
      have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have := sh.low
    rw [fr]
    change ρ / 2 ≤ ‖ringC D.a (x + g x)‖ at this
    nlinarith
  have hi : flatRadius (P x) ≤ 3 * ρ := by rw [fr]; exact sh.high
  have cP : ContDiffAt ℝ 2 P x := by
    have s1 : ContDiffAt ℝ 2 (fun v => (g v).1) x := contDiffAt_fst.comp x sh.smooth
    have s2 : ContDiffAt ℝ 2 (fun v : ℝ × ℝ => Real.cosh (v.1 + (g v).1)) x := Real.contDiff_cosh.contDiffAt.comp x (contDiffAt_fst.add s1)
    exact (contDiffAt_const.mul (s2.mul (Real.contDiff_cos.contDiffAt.comp x contDiffAt_snd))).prodMk (contDiffAt_const.mul (s2.mul (Real.contDiff_sin.contDiffAt.comp x contDiffAt_snd)))
  obtain ⟨G, sG, eG, dG⟩ : ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 G (P x) ∧ D.collar ρ d =ᶠ[𝓝[halfPlane] (P x)] G ∧ (x.2 = Real.pi / 2 ∨ x.2 = -(Real.pi / 2) → fderiv ℝ G (P x) (1, 0) = 0) := by
    by_cases h : x.2 = Real.pi / 2 ∨ x.2 = -(Real.pi / 2)
    · have e : P x = (0, (P x).2) := Prod.ext (by change D.a * (_ * Real.cos x.2) = 0; rw [(cosEdge h).1]; ring) rfl
      have n := nC d (P x).2 sg (by rw [← flatRadius_edge, ← e]; exact lo) (by rw [← flatRadius_edge, ← e]; linarith)
      obtain ⟨G, a1, a2, a3⟩ := n
      rw [← e] at a1 a2 a3
      exact ⟨G, a1, a2, fun _ => a3⟩
    · obtain ⟨G, a1, a2⟩ := collar_extension hv sg reg (hP x h2) lo (by linarith)
      exact ⟨G, a1.of_le (by norm_num), a2, fun h' => absurd h' h⟩
  let Y := articlePregluingVerticalGraphPoint G (P x)
  have den : 0 < sphereChartDenom Y := by
    have e : Y.ofLp 0 = (P x).1 := articlePregluingVerticalGraphPoint_coord0 G (P x)
    have le : (P x).1 ≤ flatRadius (P x) := (le_abs_self _).trans (Real.abs_le_sqrt (by unfold articlePregluingRadiusSq; linarith [sq_nonneg (P x).2]))
    rw [sphereChartDenom, e]
    nlinarith [sq_nonneg ‖Y‖]
  have cGr : ContDiffAt ℝ 2 (articlePregluingVerticalGraphPoint G) (P x) := by
    refine (contDiffAt_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact contDiffAt_fst.congr_of_eventuallyEq (.of_forall fun y => articlePregluingVerticalGraphPoint_coord0 G y)
    · exact contDiffAt_snd.congr_of_eventuallyEq (.of_forall fun y => by simp [articlePregluingVerticalGraphPoint])
    · exact sG.congr_of_eventuallyEq (.of_forall fun y => by simp [articlePregluingVerticalGraphPoint])
  refine ⟨fun v => chartGraph G (P v), ?_, ?_, fun h => ?_⟩
  · exact ((sphereChart_contDiffAt_of_denom_ne Y den.ne').of_le le_top).comp x (cGr.comp x cP)
  · have t : Tendsto P (𝓝[halfStrip] x) (𝓝[halfPlane] (P x)) := tendsto_nhdsWithin_iff.mpr ⟨cP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with v hv using hP v hv⟩
    have far : ∀ᶠ v : ℝ × ℝ in 𝓝 x, 2 < |v.1| := (show Continuous fun v : ℝ × ℝ => |v.1| by fun_prop).continuousAt.eventually_const_lt (by linarith)
    filter_upwards [t.eventually eG, near.filter_mono nhdsWithin_le_nhds, sh.graph.filter_mono nhdsWithin_le_nhds, far.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v a1 a2 a3 a4 a5
    have key : ringSurface true D.a (fun z => D.collar ρ d (z.re, z.im)) (v + g v) = chartGraph G (P v) := by
      refine congrArg sphereChart (graphPoint_ext ?_ ?_ ?_).symm
      · simp [BridgeCurvature.vec, ringP]
      · simp [BridgeCurvature.vec, ringP]
      · simp only [ringP]
        rw [← a1]
        simp [BridgeCurvature.vec]
    rw [← key]
    unfold neckPiece
    split_ifs with q'
    · refine (a3 _ (bridge_on_collar hv sg a5 a2.2 ?_ ?_) q').symm
      · have ch : 7 / 2 ≤ Real.cosh v.1 := by
          have h1 : Real.cosh 2 ≤ Real.cosh v.1 := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact a4.le)
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have h3 := Real.exp_one_gt_d9
          have h4 := Real.exp_pos (-2)
          rw [Real.cosh_eq 2, h2] at h1
          nlinarith
        have c1' : Real.cosh 1 ≤ 2 := by
          rw [Real.cosh_eq]
          have h₁ := Real.exp_one_lt_d9
          have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          linarith
        have := (fac v a5).1
        nlinarith
      · have := (fac v a5).2
        linarith [small v q']
    · change ringSurface true D.a (fun z => D.collar ρ ((SignType.sign v.1 : SignType) : ℝ) (z.re, z.im)) (v + g v) = _
      rw [a2.1]
  · obtain ⟨cφ, sφ, -⟩ := cosEdge h
    have Y0 : Y.ofLp 0 = 0 := by
      refine (articlePregluingVerticalGraphPoint_coord0 G (P x)).trans ?_
      change D.a * (_ * Real.cos x.2) = 0
      rw [cφ]; ring
    obtain ⟨T, hT, cT⟩ := graphPoint_derivative (sG.differentiableAt (by norm_num))
    let r := D.a * Real.cosh (x.1 + (g x).1)
    have r0 : 0 < r := mul_pos d1 (Real.cosh_pos _)
    have dP : HasDerivAt (fun s => P (x.1, s)) (-(r * Real.sin x.2), 0) x.2 := by
      have a1 : HasDerivAt (fun s => Real.cosh (x.1 + (g (x.1, s)).1)) 0 x.2 := by simpa using ((sh.edge h).const_add x.1).cosh
      have a2 := ((a1.mul (Real.hasDerivAt_cos x.2)).const_mul D.a).prodMk ((a1.mul (Real.hasDerivAt_sin x.2)).const_mul D.a)
      refine a2.congr_deriv (Prod.ext ?_ ?_)
      · change D.a * (0 * _ + Real.cosh (x.1 + (g x).1) * -Real.sin x.2) = -(D.a * Real.cosh (x.1 + (g x).1) * Real.sin x.2); ring
      · change D.a * (0 * _ + _ * Real.cos x.2) = 0; rw [cφ]; ring
    have H : HasDerivAt (fun s => chartGraph G (P (x.1, s))) (sphereChartDerivative Y (T (-(r * Real.sin x.2), 0))) x.2 := by
      have H1 : HasFDerivAt (chartGraph G) ((sphereChartDerivative Y).comp T) (P x) := (sphereChart_hasFDerivAt Y den.ne').comp (P x) hT
      exact HasFDerivAt.comp_hasDerivAt (f := fun s => P (x.1, s)) x.2 H1 dP
    have t : T (-(r * Real.sin x.2), 0) = (-(r * Real.sin x.2)) • sphereChartXAxis := by
      obtain ⟨a, b, c⟩ := cT (-(r * Real.sin x.2), 0)
      have c' : fderiv ℝ G (P x) (-(r * Real.sin x.2), 0) = 0 := by
        rw [show ((-(r * Real.sin x.2), 0) : ℝ × ℝ) = (-(r * Real.sin x.2)) • (1, 0) by ext <;> simp, map_smul, dG h, smul_zero]
      ext i
      fin_cases i
      · exact a.trans (by simp [sphereChartXAxis])
      · exact b.trans (by simp [sphereChartXAxis])
      · exact (c.trans c').trans (by simp [sphereChartXAxis])
    rw [t, map_smul, sphereChartDerivative_boundary_axis Y Y0, smul_smul] at H
    exact ⟨_, mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero r0.ne' sφ)) (inv_ne_zero den.ne'), H⟩


end Steklov.Realization.Nonlinear
