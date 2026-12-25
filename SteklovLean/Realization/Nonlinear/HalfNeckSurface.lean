module

public import SteklovLean.Realization.Finite.StackCollarNhds
public import SteklovLean.Realization.Nonlinear.NeckActual

@[expose] public section

/-! **lem:nonlinear, first assertion: the half necks lie in the surface.** The half neck over `|σ| ≤ S`, `|φ| ≤ π/2`, is contained in the half bridge of the surface, the range of `StackHalfBridge.rectangle`: for `|σ| ≤ S - 1` it is
the core of the bridge, beyond it the graph of the collar over the point `a cosh(σ') e^{iφ}`. -/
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

/-- The core of a half bridge. -/
theorem core_mem_rectangle {D : StackHalfBridge} {ρ : ℝ} (hv : D.valid ρ) {w : ℝ × ℝ} (hw : |w.2| ≤ Real.pi / 2) (hr : forcedFactor D.χ D.a D.k D.c w.1 w.2 ≤ ρ) : coreChart D w ∈ range (D.rectangle ρ) := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  rw [(side_facts hv (d := 1) (by simp)).2.2.2.2]
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _, _⟩ := hv
  obtain ⟨p, hp⟩ := (straighten_bijective c1 c2 c3 c4 c5 d1 d2 d3 d4).2 ⟨w, hw, hr⟩
  refine .inl (.inr ⟨p, ?_⟩)
  have := congrArg (coreMap D.χ D.a D.k D.c ρ D.B) hp
  exact this

/-- The graph of the collar of a half bridge, from the waist to the radius `4ρ`. -/
theorem collar_mem_rectangle {D : StackHalfBridge} {ρ d : ℝ} (hv : D.valid ρ) (hρ : 0 < ρ) (hd : |d| = 1) {y : ℝ × ℝ} (hy : y ∈ tailPlane D.a ρ) : collarGraph D ρ d y ∈ range (D.rectangle ρ) := by
  rcases le_total (flatRadius y) ρ with h | h
  · obtain ⟨w, w1, -, w2, -, w3⟩ := collar_on_core hv hd hy h
    rw [w3]
    exact core_mem_rectangle hv w1 (by rw [w2]; exact h)
  · rw [(side_facts hv hd).2.2.2.2]
    refine .inl (.inl ?_)
    have e : flatRadius y ^ 2 = articlePregluingRadiusSq y := Real.sq_sqrt (by unfold articlePregluingRadiusSq; positivity)
    have m : y ∈ halfCollar ρ := ⟨hy.1, by rw [← e]; exact ⟨pow_le_pow_left₀ hρ.le h 2, pow_le_pow_left₀ (hρ.le.trans h) hy.2.2 2⟩⟩
    obtain ⟨r, hr, φ, rfl⟩ := ray_surjective hρ m
    let s : ℝ := (r - ρ) / (3 * ρ)
    have s0 : 0 ≤ s := div_nonneg (by linarith [hr.1]) (by positivity)
    have s1 : s ≤ 1 := by rw [div_le_one (by positivity)]; linarith [hr.2]
    have es : ρ + 3 * ρ * s = r := by simp only [s]; field_simp; ring
    have key (rev : Bool) (p : coreRectangle) (hp : (if rev then 1 - p.1.val else p.1.val) = s) (hp2 : p.2 = φ) : BridgeScale.radialPoint ρ rev p = ray φ r := by
      unfold BridgeScale.radialPoint
      rw [hp, hp2, es]
    unfold sideRect
    cases h' : decide (d = -1)
    · refine ⟨(⟨s, s0, s1⟩, φ), ?_⟩
      exact congrArg (fun z => sphereChart (articlePregluingVerticalGraphPoint (D.collar ρ d) z)) (key false (⟨s, s0, s1⟩, φ) rfl rfl)
    · refine ⟨(⟨1 - s, by linarith, by linarith⟩, φ), ?_⟩
      exact congrArg (fun z => sphereChart (articlePregluingVerticalGraphPoint (D.collar ρ d) z)) (key true (⟨1 - s, by linarith, by linarith⟩, φ) (by change 1 - (1 - s) = s; ring) rfl)

/-- The scale at the distance one from the cut. -/
theorem cosh_before_cut {S σ : ℝ} (hS : 4 ≤ S) (h : |σ| ≤ S - 1) : Real.cosh σ ≤ 37 / 100 * Real.cosh S + 1 / 10 := by
  have h1 : Real.cosh σ ≤ Real.cosh (S - 1) := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : (0 : ℝ) < S - 1)]; exact h)
  have e1 := Real.exp_one_gt_d9
  have e2 : Real.exp S = Real.exp (S - 1) * Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(S - 1)) ≤ 1 / 5 := by
    have a1 : (5 : ℝ) ≤ Real.exp (S - 1) := by
      have a2 : Real.exp 1 ^ 3 ≤ Real.exp (S - 1) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
      have a3 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) a1
  have e4 := Real.exp_pos (S - 1)
  have e5 := Real.exp_pos (-S)
  refine h1.trans ?_
  rw [Real.cosh_eq (S - 1), Real.cosh_eq S, e2]
  nlinarith

/-- **The half neck is contained in the half bridge.** The hypothesis `ring` is the size of the rectification near the cut. -/
theorem half_neck_mem {D : StackHalfBridge} {ρ S : ℝ} (hv : D.valid ρ) (hρ : 0 < ρ) (hS : 4 ≤ S) (hcut : D.a * Real.cosh S = 5 / 2 * ρ) (ha : D.a * 16 ≤ ρ) (ψ : ℝ → ℝ) {x : ℝ × ℝ} (h2 : |x.2| ≤ Real.pi / 2)
    (ring : S - 1 < |x.1| → ρ / 2 ≤ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ∧ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ≤ 3 * ρ) :
    neckPiece true D.χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) (fun sign z => D.collar ρ sign (z.re, z.im)) x ∈ range (D.rectangle ρ) := by
  have hv' := hv
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _, _⟩ := hv'
  unfold neckPiece
  split_ifs with q
  · have m : coreChart D x ∈ range (D.rectangle ρ) := by
      refine core_mem_rectangle hv h2 ?_
      have dev := (abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 h2)).2
      have := mul_le_mul_of_nonneg_left (cosh_before_cut hS q) d1.le
      nlinarith
    exact m
  · obtain ⟨r1, r2⟩ := ring (not_le.mp q)
    set z := ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x) with hz
    have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; exact q (by linarith)
    have sg : |((SignType.sign x.1 : SignType) : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne x0 with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    have fr : flatRadius (z.re, z.im) = ‖z‖ := by
      unfold flatRadius articlePregluingRadiusSq
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      change z.re ^ 2 + z.im ^ 2 = _
      ring
    have e : (x + endShift true D.χ ψ S D.a D.k 0 D.c x).2 = x.2 := add_zero x.2
    have re0 : 0 ≤ z.re := by
      change 0 ≤ D.a * (Real.cosh _ * Real.cos (x + endShift true D.χ ψ S D.a D.k 0 D.c x).2)
      rw [e]
      exact mul_nonneg d1.le (mul_nonneg (Real.cosh_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp h2)))
    have c1' : Real.cosh 1 ≤ 3 := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_one_lt_d9
      have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have m := collar_mem_rectangle hv hρ sg (y := (z.re, z.im)) ⟨re0, by rw [fr]; nlinarith, by rw [fr]; linarith⟩
    have g : ringSurface true D.a (fun w => D.collar ρ (SignType.sign x.1) (w.re, w.im)) (x + endShift true D.χ ψ S D.a D.k 0 D.c x) = collarGraph D ρ (SignType.sign x.1) (z.re, z.im) := by
      refine congrArg sphereChart (graphPoint_ext ?_ ?_ ?_).symm <;> simp [BridgeCurvature.vec, hz]
    change ringSurface true D.a (fun w => D.collar ρ (SignType.sign x.1) (w.re, w.im)) (x + endShift true D.χ ψ S D.a D.k 0 D.c x) ∈ _
    rw [g]
    exact m

/-- **The rectification near the cut**, also on the edges of the half neck. -/
theorem neck_ring_size {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) (half : Bool) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c k s η S : ℝ) (B : ℝ × ℝ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a → MiddleGraph half α K r₀ k s η B → 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t →
      4 ≤ S ∧ a * 16 ≤ Real.sqrt t ∧ ∀ x : ℝ × ℝ, |x.1| ≤ S → |x.2| ≤ 4 → S - 1 < |x.1| →
        Real.sqrt t / 2 ≤ ‖ringC a (x + endShift half χ ψ S a k b c x)‖ ∧ ‖ringC a (x + endShift half χ ψ S a k b c x)‖ ≤ 3 * Real.sqrt t := by
  have K0 : 0 < K := by linarith
  obtain ⟨ε, C, hε, hC, ends⟩ := neck_end hc he hs hm hψ h0 h1 hM half (α := α) K0 hr₀ K0
  filter_upwards [self_mem_nhdsWithin, sqrt_tendsto_zero.eventually (gt_mem_nhds (show 0 < min (min (ε / 3) (1 / (96 * (C + 1)))) (1 / (40 * K)) by positivity))] with t ht small
  intro a b c k s η S B hp hat hbc mid hS hcut
  change 0 < t at ht
  obtain ⟨s12, s3⟩ := lt_min_iff.mp small
  obtain ⟨s1, s2⟩ := lt_min_iff.mp s12
  rw [lt_div_iff₀ (by positivity)] at s2 s3
  have R2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have at' : a * 40 ≤ Real.sqrt t := by
    have : K * t * 40 ≤ Real.sqrt t := by
      calc K * t * 40 = Real.sqrt t * (Real.sqrt t * (40 * K)) := by rw [← R2]; simp only [Real.sqrt_mul_self hR.le]; ring
        _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left s3.le hR.le
        _ = _ := mul_one _
    linarith
  have cS : 100 ≤ Real.cosh S := by
    by_contra q
    have := mul_lt_mul_of_pos_left (not_le.mp q) hp
    linarith
  have S4 := (end_range hS cS 0).1
  refine ⟨S4.le, by linarith, fun x h1 h2 h3 => ?_⟩
  have sc : a * Real.cosh x.1 ≤ 5 / 2 * Real.sqrt t := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; exact h1)) hp.le
  obtain ⟨bE, -⟩ := ends B k s η a b c S mid hp hbc x (by linarith) h2 (by linarith)
  have h := bE.bound 0 (by norm_num) x (mem_ball_self one_pos)
  rw [norm_iteratedFDeriv_zero] at h
  have sz : |(endShift half χ ψ S a k b c x).1| ≤ 1 / 32 := by
    refine ((norm_fst_le _).trans h).trans ?_
    calc C * (a * Real.cosh x.1) ≤ C * (5 / 2 * Real.sqrt t) := mul_le_mul_of_nonneg_left sc hC
      _ ≤ 1 / 32 := by nlinarith
  have d := abs_le.mp (abs_abs_sub_abs_le_abs_sub (x.1 + (endShift half χ ψ S a k b c x).1) x.1)
  rw [add_sub_cancel_left] at d
  obtain ⟨-, r2, r3, -⟩ := end_range hS cS (x + endShift half χ ψ S a k b c x).1
  have r2 := mul_lt_mul_of_pos_left (r2 (by change S - 37 / 32 ≤ |x.1 + _|; linarith [d.1])) hp
  have r3 := mul_lt_mul_of_pos_left (r3 (by change |x.1 + _| ≤ S + 5 / 32; linarith [d.2])) hp
  rw [norm_ringC hp]
  constructor <;> linarith


end Steklov.Realization.Nonlinear
