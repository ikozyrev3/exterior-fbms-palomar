module

public import SteklovLean.Realization.Analytic.InterpolantForce

@[expose] public section

/-! **lem:continuity: the charts of the necks.** The chart `neckPiece` of a bridge is the forced bridge near the waist and the graph over the ring in rectified coordinates further out. Both are locally one
smooth function of the parameters, the numbers of the bridge, the length of the neck and the point, also across the circle where the definition changes. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError Jets
open SteklovLean.Realization.Finite.BridgeCurvature (vec vec_inner)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The point with the given horizontal part and height, read through the sphere chart at a boundary mark. -/
def placed (half : Bool) (p : ℝ × ℝ × ℝ) : ExteriorAmbient := if half then sphereChart (vec p.1 p.2.1 p.2.2) else vec p.1 p.2.1 p.2.2

theorem vec_contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => vec p.1 p.2.1 p.2.2 := by unfold vec; fun_prop

theorem placed_contDiffAt (half : Bool) {p : ℝ × ℝ × ℝ} (h : p.1 < 2) : ContDiffAt ℝ ∞ (placed half) p := by
  cases half
  · exact vec_contDiff.contDiffAt
  · have d : 0 < sphereChartDenom (vec p.1 p.2.1 p.2.2) := by
      have e0 : (vec p.1 p.2.1 p.2.2).ofLp 0 = p.1 := by simp [vec]
      have e1 : ‖vec p.1 p.2.1 p.2.2‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, vec_inner]
        ring
      unfold sphereChartDenom
      rw [e0, e1]
      nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2, sq_pos_of_pos (show 0 < 1 - p.1 / 2 by linarith)]
    exact ContDiffAt.comp p (g := sphereChart) (f := fun p : ℝ × ℝ × ℝ => vec p.1 p.2.1 p.2.2) (AuxGraph.sphere_smooth d) vec_contDiff.contDiffAt

theorem eq_vec (X : ExteriorAmbient) : X = vec (X 0) (X 1) (X 2) := by
  ext i
  fin_cases i <;> simp [vec]

theorem forcedBridge_eq_placed (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    forcedBridge half χ a k b c B v = placed half (neckRadius half χ a k b c v * Real.cos v.2, neckRadius half χ a k b c v * Real.sin v.2, preBridge half χ a k b c B v 2) := by
  obtain ⟨h0, h1⟩ := forced_horizontal half χ a k b c (fun u v => B (u, v)) v.1 v.2
  have e : preBridge half χ a k b c B v = vec (neckRadius half χ a k b c v * Real.cos v.2) (neckRadius half χ a k b c v * Real.sin v.2) (preBridge half χ a k b c B v 2) := by
    refine (eq_vec _).trans ?_
    congr 1
  unfold placed
  simp only
  rw [← e]
  rfl

theorem ringSurface_eq_placed (half : Bool) (a : ℝ) (X : ℂ → ℝ) (x : ℝ × ℝ) : ringSurface half a X x = placed half ((ringC a x).re, (ringC a x).im, X (ringC a x)) := rfl

section
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
include hc he hs hn hm

theorem neckRadius_deviation (half : Bool) {ρ a k b c : ℝ} (h : SmallNumbers ρ (a, k, b, c)) {v : ℝ × ℝ} (hv : half = true → |v.2| ≤ Real.pi / 2) : |neckRadius half χ a k b c v - a * Real.cosh v.1| ≤ a / 2 := by
  obtain ⟨ha, hk, hb, -⟩ := h
  simp only at ha hk hb
  unfold neckRadius
  rw [sub_right_comm]
  refine ((abs_sub _ _).trans (add_le_add (raw_radius_error half a k v.1 v.2 hv) (force_radial_shift hc he hs hn hm ha b c v.1 v.2))).trans ?_
  have h1 : a ^ 2 * (10 + |k| / 4) ≤ a * (1 / 4) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg k]) ha.le
  have h2 : 2 * a * (|b| + |c|) ≤ 2 * a * (1 / 24) := mul_le_mul_of_nonneg_left hb (by linarith)
  linarith

omit hc he hs hn hm in
/-- Over the closed ring, the bridge is the graph of the tail, also on the straight edge. -/
theorem tail_graph_closed {half : Bool} {R a k b c sign : ℝ} {B : ℝ × ℝ → ℝ} {F : ℂ → ℝ} (T : IsBridgeTail half χ R a k b c sign B F) (hR : 0 < R) {v : ℝ × ℝ}
    (h1 : R ≤ neckRadius half χ a k b c v) (h2 : neckRadius half χ a k b c v ≤ 4 * R) (hv : 0 ≤ sign * v.1) (hh : half = true → |v.2| ≤ Real.pi / 2) :
    preBridge half χ a k b c B v 2 = F ⟨neckRadius half χ a k b c v * Real.cos v.2, neckRadius half χ a k b c v * Real.sin v.2⟩ := by
  have r0 : 0 < neckRadius half χ a k b c v := hR.trans_le h1
  set x : ℂ := ⟨neckRadius half χ a k b c v * Real.cos v.2, neckRadius half χ a k b c v * Real.sin v.2⟩ with hx
  have ex : x = ((neckRadius half χ a k b c v : ℝ) : ℂ) * (Complex.cos v.2 + Complex.sin v.2 * Complex.I) := by
    apply Complex.ext <;> simp [hx, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have nx : ‖x‖ = neckRadius half χ a k b c v := by rw [ex, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le, Complex.norm_cos_add_sin_mul_I, mul_one]
  have mem : x ∈ matchingRing half R := by
    cases half
    · exact ⟨by rw [nx]; exact h1, by rw [nx]; exact h2⟩
    · refine ⟨⟨by rw [nx]; exact h1, by rw [nx]; exact h2⟩, ?_⟩
      change 0 ≤ x.re
      exact mul_nonneg r0.le (Real.cos_nonneg_of_mem_Icc (abs_le.mp (hh rfl)))
  obtain ⟨σ, e1, e2, e3, e4, e5, e6⟩ := T x mem
  have same : preBridge half χ a k b c B (v.1, x.arg) = preBridge half χ a k b c B v ∧ neckRadius half χ a k b c (v.1, x.arg) = neckRadius half χ a k b c v := by
    cases half
    · refine preBridge_angle χ a k b c B v.1 ?_
      rw [ex]
      have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle r0 (v.2 : Real.Angle)
      simpa using this
    · have : x.arg = v.2 := by
        obtain ⟨p1, p2⟩ := abs_le.mp (hh rfl)
        have hp := Real.pi_pos
        rw [ex]
        exact Complex.arg_mul_cos_add_sin_mul_I r0 ⟨by linarith, by linarith⟩
      rw [this]; exact ⟨rfl, rfl⟩
  have s : v.1 = σ := e3 v.1 hv (same.2.trans nx.symm)
  calc preBridge half χ a k b c B v 2 = preBridge half χ a k b c B (v.1, x.arg) 2 := by rw [same.1]
    _ = preBridge half χ a k b c B (σ, x.arg) 2 := by rw [s]
    _ = F x := e6

omit hc he hs hn hm in
/-- The radius one unit before the cut. -/
theorem cosh_inner {S w : ℝ} (hS : 1 < S) (h : 100 ≤ Real.cosh S) (hw : |w| ≤ S - 1) : Real.cosh w ≤ 39 / 100 * Real.cosh S := by
  have h1 : Real.cosh w ≤ Real.cosh (S - 1) := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0 < S - 1)]; exact hw)
  refine h1.trans ?_
  have h2 : Real.exp (S - 1) * Real.exp 1 = Real.exp S := by rw [← Real.exp_add]; congr 1; ring
  have h4 := mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le (Real.exp_pos (S - 1)).le
  have h5 : Real.exp (-(S - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h6 := Real.exp_pos (-S)
  rw [Real.cosh_eq (S - 1)]
  rw [Real.cosh_eq S] at h ⊢
  linarith

omit hc he hs hn hm in
/-- The displacement of `σ` between the bridge and the ring is small. -/
theorem arcosh_close {p r L : ℝ} (hp : 0 ≤ p) (hL : 1 ≤ L) (h1 : 20 * L ≤ Real.cosh p) (h2 : |r - Real.cosh p| ≤ 1 / 2) : |Real.arcosh r - p| ≤ 1 / (37 * L) := by
  obtain ⟨l, u⟩ := abs_le.mp h2
  have r1 : 1 ≤ r := by linarith
  set q := Real.arcosh r
  have q0 : 0 ≤ q := Real.arcosh_nonneg r1
  have cq : Real.cosh q = r := Real.cosh_arcosh r1
  have key {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (hs : 20 * L - 1 / 2 ≤ Real.cosh s) (hd : Real.cosh t - Real.cosh s ≤ 1 / 2) : t - s ≤ 1 / (37 * L) := by
    have a1 : Real.sinh s * (t - s) ≤ Real.cosh t - Real.cosh s := by
      have e : Real.cosh t = Real.cosh s * Real.cosh (t - s) + Real.sinh s * Real.sinh (t - s) := by rw [← Real.cosh_add]; congr 1; ring
      have b1 := Real.one_le_cosh (t - s)
      have b2 : t - s ≤ Real.sinh (t - s) := Real.self_le_sinh_iff.mpr (by linarith)
      have b3 : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr s0
      rw [e]
      nlinarith [Real.cosh_pos s, mul_le_mul_of_nonneg_left b2 b3, mul_le_mul_of_nonneg_left b1 (Real.cosh_pos s).le]
    have a2 : 37 / 2 * L ≤ Real.sinh s := by
      have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have := Real.cosh_sub_sinh s
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right a2 (sub_nonneg.mpr st)]
  rcases le_total p q with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact key hp h (by linarith) (by rw [cq]; linarith)
  · rw [abs_of_nonpos (by linarith), neg_sub]
    exact key q0 h (by rw [cq]; linarith) (by rw [cq]; linarith)

/-- The conditions on the numbers of a bridge and the length of its neck, `L` a bound for the cutoff `1 - ψ`. -/
structure GoodNeck (half : Bool) (ρ L : ℝ) (n : ℝ × ℝ × ℝ × ℝ) (S : ℝ) : Prop where
  small : SmallNumbers ρ n
  tiny : n.1 ≤ ρ / (40 * L)
  cut : n.1 * Real.cosh S = 5 / 2 * ρ
  pos : 0 < S

omit hc he hs hn hm in
theorem GoodNeck.cosh_ge {half : Bool} {ρ L : ℝ} {n : ℝ × ℝ × ℝ × ℝ} {S : ℝ} (h : GoodNeck half ρ L n S) (hL : 1 ≤ L) : 100 * L ≤ Real.cosh S := by
  have ha := h.small.1
  have h1 := (le_div_iff₀ (by positivity)).mp h.tiny
  have h2 := h.cut
  have : n.1 * (100 * L) ≤ n.1 * Real.cosh S := by rw [h2]; linarith
  exact le_of_mul_le_mul_left this ha

/-- The rectified coordinate `σ'` on the side `sg`. -/
def rectified (half : Bool) (χ ψ : ℝ → ℝ) (sg : ℝ) (n : ℝ × ℝ × ℝ × ℝ) (S : ℝ) (v : ℝ × ℝ) : ℝ :=
  v.1 + (1 - ψ (sg * v.1 - S)) * (sg * Real.arcosh (neckRadius half χ n.1 n.2.1 n.2.2.1 n.2.2.2 v / n.1) - v.1)

theorem rectified_range (half : Bool) {ψ : ℝ → ℝ} {ρ L S sg : ℝ} {n : ℝ × ℝ × ℝ × ℝ} (h : GoodNeck half ρ L n S) (hL : 1 ≤ L) (hψ : ∀ x, |1 - ψ x| ≤ L) (hsg : sg = 1 ∨ sg = -1) {v : ℝ × ℝ}
    (hv : half = true → |v.2| ≤ Real.pi / 2) (l : S - 65 / 64 ≤ sg * v.1) (u : sg * v.1 ≤ S + 1 / 8) :
    1 < neckRadius half χ n.1 n.2.1 n.2.2.1 n.2.2.2 v / n.1 ∧ ρ / 2 < n.1 * Real.cosh (rectified half χ ψ sg n S v) ∧ n.1 * Real.cosh (rectified half χ ψ sg n S v) < 3 * ρ := by
  have ha := h.small.1
  have big := h.cosh_ge hL
  have cut := h.cut
  have range := end_range h.pos (show 100 ≤ Real.cosh S by linarith)
  have S4 := (range 0).1
  have r1 (w : ℝ) := (range w).2.1
  have r2 (w : ℝ) := (range w).2.2.1
  set r := neckRadius half χ n.1 n.2.1 n.2.2.1 n.2.2.2 v / n.1 with hr
  have s1 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have p0 : 0 ≤ sg * v.1 := by linarith
  have ap : |v.1| = sg * v.1 := by
    rcases hsg with rfl | rfl
    · rw [one_mul] at p0 ⊢; exact abs_of_nonneg p0
    · rw [neg_one_mul] at p0 ⊢; exact abs_of_nonpos (by linarith)
  have cp : Real.cosh (sg * v.1) = Real.cosh v.1 := by rw [← ap, Real.cosh_abs]
  have dev := neckRadius_deviation hc he hs hn hm half (show SmallNumbers ρ (n.1, n.2.1, n.2.2.1, n.2.2.2) from h.small) hv
  have dev' : |r - Real.cosh (sg * v.1)| ≤ 1 / 2 := by
    rw [cp, hr, show neckRadius half χ n.1 n.2.1 n.2.2.1 n.2.2.2 v / n.1 - Real.cosh v.1 = (neckRadius half χ n.1 n.2.1 n.2.2.1 n.2.2.2 v - n.1 * Real.cosh v.1) / n.1 by field_simp, abs_div, abs_of_pos ha,
      div_le_iff₀ ha]
    linarith
  have low : 20 * L ≤ Real.cosh (sg * v.1) := by
    have := r1 (sg * v.1) (by rw [abs_of_nonneg p0]; linarith)
    linarith
  have close := arcosh_close p0 hL low dev'
  have disp : |(1 - ψ (sg * v.1 - S)) * (Real.arcosh r - sg * v.1)| ≤ 1 / 37 := by
    rw [abs_mul]
    refine (mul_le_mul (hψ _) close (abs_nonneg _) (by linarith)).trans (le_of_eq ?_)
    field_simp
  have er : sg * rectified half χ ψ sg n S v = sg * v.1 + (1 - ψ (sg * v.1 - S)) * (Real.arcosh r - sg * v.1) := by
    unfold rectified
    linear_combination (1 - ψ (sg * v.1 - S)) * Real.arcosh r * s1
  have cr : Real.cosh (sg * rectified half χ ψ sg n S v) = Real.cosh (rectified half χ ψ sg n S v) := by
    rcases hsg with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cosh_neg]
  obtain ⟨d1, d2⟩ := abs_le.mp disp
  have pos : 0 ≤ sg * rectified half χ ψ sg n S v := by rw [er]; linarith
  have c1 := r1 (sg * rectified half χ ψ sg n S v) (by rw [abs_of_nonneg pos, er]; linarith)
  have c2 := r2 (sg * rectified half χ ψ sg n S v) (by rw [abs_of_nonneg pos, er]; linarith)
  rw [cr] at c1 c2
  refine ⟨?_, ?_, ?_⟩
  · linarith [(abs_le.mp dev').1]
  · have := mul_lt_mul_of_pos_left c1 ha
    linarith
  · have := mul_lt_mul_of_pos_left c2 ha
    linarith

/-- **The chart of a neck is locally one smooth function** of the parameters `q`, the numbers of the bridge, the length `S` and the point, for `|σ| < S + 1/8`. -/
theorem exists_neck_function {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) {L : ℝ} (hL : 1 ≤ L) (hψ : ∀ x, |1 - ψ x| ≤ L)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : WithTop ℕ∞} (hm' : m ≤ ∞) (half : Bool) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {𝔅 𝔊 : Q × ℝ × ℝ → ℝ} {q₀ : Q}
    {n₀ : ℝ × ℝ × ℝ × ℝ} {S₀ : ℝ} {v₀ : ℝ × ℝ} (good : GoodNeck half ρ L n₀ S₀) (hv : |v₀.1| < S₀ + 1 / 8) (hφ : half = true → |v₀.2| ≤ Real.pi / 2)
    (h𝔅 : ∀ u : ℝ × ℝ, ‖u‖ ≤ 4 * ρ → ContDiffAt ℝ m 𝔅 (q₀, u)) (h𝔊 : ∀ u : ℝ × ℝ, (half = true → 0 ≤ u.1) → u ≠ 0 → ‖u‖ ≤ 4 * ρ → ContDiffWithinAt ℝ m 𝔊 {y | half = true → 0 ≤ y.2.1} (q₀, u)) :
    ∃ N : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ExteriorAmbient, ContDiffWithinAt ℝ m N {y | half = true → |y.2.2| ≤ Real.pi / 2} ((q₀, n₀, S₀), v₀) ∧
      ∀ᶠ y in 𝓝 ((q₀, n₀, S₀), v₀), ∀ (B G : ℝ × ℝ → ℝ) (X : ℝ → ℂ → ℝ), (half = true → |y.2.2| ≤ Real.pi / 2) → GoodNeck half ρ L y.1.2.1 y.1.2.2 →
        (∀ u : ℝ × ℝ, ‖u‖ ≤ 4 * ρ → B u = 𝔅 (y.1.1, u)) → (∀ x : ℂ, ρ ≤ ‖x‖ → ‖x‖ ≤ 4 * ρ → (half = true → 0 ≤ x.re) → G (x.re, x.im) = 𝔊 (y.1.1, (x.re, x.im))) →
        (∀ sg : ℝ, |sg| = 1 → ∃ F : ℂ → ℝ, IsBridgeTail half χ ρ y.1.2.1.1 y.1.2.1.2.1 y.1.2.1.2.2.1 y.1.2.1.2.2.2 sg B F ∧ IsBridgeTail half χ (ρ / 2) y.1.2.1.1 y.1.2.1.2.1 y.1.2.1.2.2.1 y.1.2.1.2.2.2 sg B F ∧
          ∀ x : ℂ, ρ / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * ρ → (half = true → 0 ≤ x.re) →
            X sg x = articlePregluingGraphBlend ρ (2 * ρ) (fun p => F ⟨p.1, p.2⟩) (articlePregluingPlateauGraph sg B G) (x.re, x.im)) →
        neckPiece half χ ψ y.1.2.2 y.1.2.1.1 y.1.2.1.2.1 y.1.2.1.2.2.1 y.1.2.1.2.2.2 B X y.2 = N y := by
  let y₀ : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ := ((q₀, n₀, S₀), v₀)
  have ha := good.small.1
  have big := good.cosh_ge hL
  obtain ⟨S4, -⟩ := end_range good.pos (by linarith) 0
  -- the coordinates of the point
  have cn : ContDiffAt ℝ ∞ (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => y.1.2.1) y₀ := contDiffAt_fst.snd.fst
  have ca : ContDiffAt ℝ ∞ (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => y.1.2.1.1) y₀ := cn.fst
  have cS : ContDiffAt ℝ ∞ (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => y.1.2.2) y₀ := contDiffAt_fst.snd.snd
  have cσ : ContDiffAt ℝ ∞ (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => y.2.1) y₀ := contDiffAt_snd.fst
  have cφ : ContDiffAt ℝ ∞ (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => y.2.2) y₀ := contDiffAt_snd.snd
  have cq : ContDiffAt ℝ m (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => y.1.1) y₀ := contDiffAt_fst.fst
  have ccos := Real.contDiff_cos.contDiffAt.comp y₀ cφ
  have csin := Real.contDiff_sin.contDiffAt.comp y₀ cφ
  let w : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ := fun y => ((y.1.2.1, y.2.2), y.2.1)
  have cw : ContDiffAt ℝ ∞ w y₀ := (cn.prodMk cφ).prodMk cσ
  let R : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ℝ := fun y => tailRadius half χ (w y)
  have cR : ContDiffAt ℝ ∞ R y₀ := (tailRadius_contDiff hc half).contDiffAt.comp y₀ cw
  have trig (t φ : ℝ) (ht : 0 ≤ t) : ‖((t * Real.cos φ, t * Real.sin φ) : ℝ × ℝ)‖ ≤ t := by
    refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    · exact mul_le_of_le_one_right ht (Real.abs_cos_le_one _)
    · exact mul_le_of_le_one_right ht (Real.abs_sin_le_one _)
  rcases lt_or_ge |v₀.1| (S₀ - 1) with core | outer
  · -- near the waist
    let U : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ℝ × ℝ := fun y => (y.1.2.1.1 * Real.cosh y.2.1 * Real.cos y.2.2, y.1.2.1.1 * Real.cosh y.2.1 * Real.sin y.2.2)
    have cch := ca.mul (Real.contDiff_cosh.contDiffAt.comp y₀ cσ)
    have cU : ContDiffAt ℝ ∞ U y₀ := (cch.mul ccos).prodMk (cch.mul csin)
    have inside {n : ℝ × ℝ × ℝ × ℝ} {S σ : ℝ} (g : GoodNeck half ρ L n S) (h : |σ| ≤ S - 1) : n.1 * Real.cosh σ ≤ ρ := by
      have b := g.cosh_ge hL
      obtain ⟨s4, -⟩ := end_range g.pos (by linarith) 0
      have := mul_le_mul_of_nonneg_left (cosh_inner (by linarith) (by linarith) h) g.small.1.le
      linarith [g.cut]
    have uU : ‖U y₀‖ ≤ 4 * ρ := (trig _ _ (mul_pos ha (Real.cosh_pos _)).le).trans (by linarith [inside good core.le])
    have cB : ContDiffAt ℝ m (fun y => 𝔅 (y.1.1, U y)) y₀ :=
      ContDiffAt.comp y₀ (g := 𝔅) (f := fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => (y.1.1, U y)) (h𝔅 _ uU) (cq.prodMk (cU.of_le hm'))
    have cN : ContDiffAt ℝ ∞ (fun y => normalPart half χ (w y)) y₀ := (normalPart_contDiff hc half).contDiffAt.comp y₀ cw
    have cth : ContDiffAt ℝ ∞ (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => Real.tanh y.2.1) y₀ := contDiff_tanh'.contDiffAt.comp y₀ cσ
    let P : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ := fun y =>
      (R y * Real.cos y.2.2, R y * Real.sin y.2.2, y.1.2.1.1 * y.2.1 + 𝔅 (y.1.1, U y) + normalPart half χ (w y) * Real.tanh y.2.1)
    have cP : ContDiffAt ℝ m P y₀ := ((cR.mul ccos).of_le hm').prodMk (((cR.mul csin).of_le hm').prodMk ((((ca.mul cσ).of_le hm').add cB).add ((cN.mul cth).of_le hm')))
    have dev := neckRadius_deviation hc he hs hn hm half (show SmallNumbers ρ (n₀.1, n₀.2.1, n₀.2.2.1, n₀.2.2.2) from good.small) hφ
    have aρ : n₀.1 ≤ ρ := good.tiny.trans (div_le_self hρ.le (by linarith))
    have P2 : (P y₀).1 < 2 := by
      have r1 : |R y₀| ≤ 3 / 2 * ρ := by
        have h1 := inside good core.le
        have h2 := mul_pos ha (Real.cosh_pos v₀.1)
        obtain ⟨h3, h4⟩ := abs_le.mp dev
        change |neckRadius half χ n₀.1 n₀.2.1 n₀.2.2.1 n₀.2.2.2 v₀| ≤ _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have : |R y₀ * Real.cos v₀.2| ≤ |R y₀| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      change R y₀ * Real.cos v₀.2 < 2
      linarith [le_abs_self (R y₀ * Real.cos v₀.2)]
    refine ⟨fun y => placed half (P y), (ContDiffAt.comp y₀ (g := placed half) (f := P) ((placed_contDiffAt half P2).of_le hm') cP).contDiffWithinAt, ?_⟩
    have near : ∀ᶠ y in 𝓝 y₀, |y.2.1| < y.1.2.2 - 1 := cσ.continuousAt.abs.eventually_lt (cS.continuousAt.sub continuousAt_const) core
    filter_upwards [near] with y h1 B G X hy g hB _ _
    have uy : ‖U y‖ ≤ 4 * ρ := (trig _ _ (mul_pos g.small.1 (Real.cosh_pos _)).le).trans (by linarith [inside g h1.le])
    unfold neckPiece
    rw [ite_eq_left h1.le, forcedBridge_eq_placed]
    have h := preBridge_height half χ y.1.2.1.1 y.1.2.1.2.1 y.1.2.1.2.2.1 y.1.2.1.2.2.2 B y.2.1 y.2.2
    rw [hB _ uy] at h
    exact congrArg (placed half) (Prod.ext rfl (Prod.ext rfl h))
  · -- over the ring
    obtain ⟨sg, hsg, sv⟩ : ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ sg * v₀.1 = |v₀.1| := by
      rcases le_total 0 v₀.1 with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
    have asg : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
    obtain ⟨r1, r2, r3⟩ := rectified_range hc he hs hn hm half good hL hψ hsg hφ (by rw [sv]; linarith) (by rw [sv]; exact hv.le)
    let σ' : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ℝ := fun y => rectified half χ ψ sg y.1.2.1 y.1.2.2 y.2
    have cσ' : ContDiffAt ℝ ∞ σ' y₀ := by
      have c1 : ContDiffAt ℝ ∞ (fun y => R y / y.1.2.1.1) y₀ := cR.div ca ha.ne'
      have c2 : ContDiffAt ℝ ∞ (fun y => Real.arcosh (R y / y.1.2.1.1)) y₀ := ContDiffAt.comp y₀ (g := Real.arcosh) (f := fun y => R y / y.1.2.1.1) (Real.contDiffAt_arcosh r1) c1
      have c3 : ContDiffAt ℝ ∞ (fun y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => ψ (sg * y.2.1 - y.1.2.2)) y₀ := cψ.contDiffAt.comp y₀ ((contDiffAt_const.mul cσ).sub cS)
      exact cσ.add ((contDiffAt_const.sub c3).mul ((contDiffAt_const.mul c2).sub cσ))
    let x : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ℂ := fun y => ringC y.1.2.1.1 (σ' y, y.2.2)
    have cch := Real.contDiff_cosh.contDiffAt.comp y₀ cσ'
    have cre : ContDiffAt ℝ ∞ (fun y => (x y).re) y₀ := ca.mul (cch.mul ccos)
    have cim : ContDiffAt ℝ ∞ (fun y => (x y).im) y₀ := ca.mul (cch.mul csin)
    have cx : ContDiffAt ℝ ∞ x y₀ := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp y₀ (cre.prodMk cim)
    have nx {y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ} (h : 0 < y.1.2.1.1) : ‖x y‖ = y.1.2.1.1 * Real.cosh (σ' y) := norm_ringC h _
    have re {y : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ} (h : 0 < y.1.2.1.1) (h' : half = true → |y.2.2| ≤ Real.pi / 2) (e : half = true) : 0 ≤ (x y).re :=
      mul_nonneg h.le (mul_nonneg (Real.cosh_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp (h' e))))
    have n1 : ρ / 2 < ‖x y₀‖ := by rw [nx ha]; exact r2
    have n2 : ‖x y₀‖ < 3 * ρ := by rw [nx ha]; exact r3
    have sup (z : ℂ) : ‖((z.re, z.im) : ℝ × ℝ)‖ ≤ ‖z‖ := max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
    have x0 : (((x y₀).re, (x y₀).im) : ℝ × ℝ) ≠ 0 := fun h => by
      have : x y₀ = 0 := Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      rw [this, norm_zero] at n1
      linarith
    obtain ⟨T, cT, ev⟩ := exists_blend_function hc he hs hn hm hm' half asg hρ good.small n1 n2 (re ha hφ) h𝔅 (h𝔊 _ (re ha hφ) x0 ((sup _).trans (by linarith)))
    let I : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → (Q × ℝ × ℝ × ℝ × ℝ) × ℂ := fun y => ((y.1.1, y.1.2.1), x y)
    have cI : ContDiffAt ℝ m I y₀ := (cq.prodMk (cn.of_le hm')).prodMk (cx.of_le hm')
    let P : (Q × (ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => ((x y).re, (x y).im, T (I y))
    have pos : ∀ᶠ y in 𝓝 y₀, 0 < y.1.2.1.1 := ca.continuousAt.eventually (lt_mem_nhds ha)
    have cP : ContDiffWithinAt ℝ m P ({y | half = true → |y.2.2| ≤ Real.pi / 2} ∩ {y | 0 < y.1.2.1.1}) y₀ :=
      (cre.of_le hm').contDiffWithinAt.prodMk ((cim.of_le hm').contDiffWithinAt.prodMk (ContDiffWithinAt.comp y₀ (g := T) (f := I) cT cI.contDiffWithinAt fun y hy => re hy.2 hy.1))
    have P2 : (P y₀).1 < 2 := by
      change (x y₀).re < 2
      linarith [le_abs_self (x y₀).re, Complex.abs_re_le_norm (x y₀)]
    refine ⟨fun y => placed half (P y), (contDiffWithinAt_inter pos).mp (((placed_contDiffAt half P2).of_le hm').comp_contDiffWithinAt y₀ cP), ?_⟩
    have l1 : ∀ᶠ y in 𝓝 y₀, y.1.2.2 - 65 / 64 < sg * y.2.1 :=
      (cS.continuousAt.sub continuousAt_const).eventually_lt (continuousAt_const.mul cσ.continuousAt) (by change S₀ - 65 / 64 < sg * v₀.1; rw [sv]; linarith)
    have l2 : ∀ᶠ y in 𝓝 y₀, sg * y.2.1 < y.1.2.2 + 1 / 8 :=
      (continuousAt_const.mul cσ.continuousAt).eventually_lt (cS.continuousAt.add continuousAt_const) (by change sg * v₀.1 < S₀ + 1 / 8; rw [sv]; exact hv)
    filter_upwards [l1, l2, cI.continuousAt.eventually ev] with y h1 h2 h3 B G X hy g hB hG hX
    have by' := g.cosh_ge hL
    have ay := g.small.1
    obtain ⟨s4, -⟩ := end_range g.pos (by linarith) 0
    obtain ⟨t1, t2, t3⟩ := rectified_range hc he hs hn hm half g hL hψ hsg hy h1.le h2.le
    have p0 : 0 < sg * y.2.1 := by linarith
    have ap : |y.2.1| = sg * y.2.1 := by
      rcases hsg with rfl | rfl
      · rw [one_mul] at p0 ⊢; exact abs_of_pos p0
      · rw [neg_one_mul] at p0 ⊢; exact abs_of_neg (by linarith)
    have sgn : ((SignType.sign y.2.1 : SignType) : ℝ) = sg := by
      rcases hsg with rfl | rfl
      · rw [one_mul] at p0; rw [sign_pos p0]; rfl
      · rw [neg_one_mul] at p0; rw [sign_neg (by linarith)]; rfl
    obtain ⟨F, T1, T2, hF⟩ := hX sg asg
    have m1 : ρ / 2 < ‖x y‖ := by rw [nx ay]; exact t2
    have m2 : ‖x y‖ < 3 * ρ := by rw [nx ay]; exact t3
    have bl := h3 B G F (re ay hy) hB (fun h => hG _ h (by linarith) (re ay hy)) T1 T2
    change _ = T (I y) at bl
    unfold neckPiece
    split_ifs with hin
    · -- inside the circle the graph is the tail
      have e0 : ψ (sg * y.2.1 - y.1.2.2) = 0 := ψ0 _ (by linarith [ap])
      set r := neckRadius half χ y.1.2.1.1 y.1.2.1.2.1 y.1.2.1.2.2.1 y.1.2.1.2.2.2 y.2 with hr
      have eσ : σ' y = sg * Real.arcosh (r / y.1.2.1.1) := by
        change y.2.1 + (1 - ψ (sg * y.2.1 - y.1.2.2)) * (sg * Real.arcosh (r / y.1.2.1.1) - y.2.1) = _
        rw [e0]
        ring
      have ec : y.1.2.1.1 * Real.cosh (σ' y) = r := by
        have : Real.cosh (σ' y) = r / y.1.2.1.1 := by
          rw [eσ]
          rcases hsg with rfl | rfl
          · rw [one_mul, Real.cosh_arcosh t1.le]
          · rw [neg_one_mul, Real.cosh_neg, Real.cosh_arcosh t1.le]
        rw [this]
        field_simp
      have ex : x y = ⟨r * Real.cos y.2.2, r * Real.sin y.2.2⟩ := by
        refine Complex.ext ?_ ?_
        · change y.1.2.1.1 * (Real.cosh (σ' y) * Real.cos y.2.2) = _
          rw [← mul_assoc, ec]
        · change y.1.2.1.1 * (Real.cosh (σ' y) * Real.sin y.2.2) = _
          rw [← mul_assoc, ec]
      have dev := neckRadius_deviation hc he hs hn hm half (show SmallNumbers ρ (y.1.2.1.1, y.1.2.1.2.1, y.1.2.1.2.2.1, y.1.2.1.2.2.2) from g.small) hy
      have rρ : r ≤ ρ := by
        have c1 := mul_le_mul_of_nonneg_left (cosh_inner (by linarith) (by linarith) hin) ay.le
        have c2 : y.1.2.1.1 ≤ ρ / 40 := g.tiny.trans (div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith))
        linarith [(abs_le.mp dev).2, g.cut]
      have r2 : ρ / 2 ≤ r := by rw [← ec]; exact t2.le
      have tail := tail_graph_closed (B := B) T2 (by linarith) (v := y.2) r2 (show r ≤ 4 * (ρ / 2) by linarith) p0.le hy
      rw [forcedBridge_eq_placed, tail]
      refine congrArg (placed half) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact (congrArg Complex.re ex).symm
      · exact (congrArg Complex.im ex).symm
      · change F ⟨r * Real.cos y.2.2, r * Real.sin y.2.2⟩ = T (I y)
        rw [← ex, ← bl]
        have esq : articlePregluingRadiusSq ((x y).re, (x y).im) = ‖x y‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [articlePregluingRadiusSq, sq]
        refine (articlePregluingGraphBlend_eq_inner hρ.le (show ρ < 2 * ρ by linarith) (fun p => F ⟨p.1, p.2⟩) (articlePregluingPlateauGraph sg B G) ((x y).re, (x y).im) ?_).symm
        rw [esq, nx ay, ec]
        exact pow_le_pow_left₀ (by linarith) rρ 2
    · have ev' : y.2 + endShift half χ ψ y.1.2.2 y.1.2.1.1 y.1.2.1.2.1 y.1.2.1.2.2.1 y.1.2.1.2.2.2 y.2 = (σ' y, y.2.2) := by
        unfold endShift neckTurn
        rw [sgn, ap]
        exact Prod.ext rfl (add_zero _)
      rw [ringSurface_eq_placed, ev', sgn]
      refine congrArg (placed half) (Prod.ext rfl (Prod.ext rfl ?_))
      change X sg (x y) = T (I y)
      rw [← bl]
      exact hF _ m1.le m2.le (re ay hy)
end


end Steklov.Realization.Analytic
