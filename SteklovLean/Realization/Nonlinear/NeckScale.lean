module

public import SteklovLean.Realization.Finite.StackCollarPoints
public import SteklovLean.Realization.Nonlinear.HalfNeckSurface

@[expose] public section

/-! **The scale of a half bridge in the chart of the neck.** The scale function `s` of the surface is `a cosh σ` on the core and is interpolated with the horizontal radius on the collars. `half_neck_ratio`: the ratio `a cosh σ / s` is bounded
and Lipschitz on the half neck, with constants independent of the waist. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_8bf187c5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- A continuous function that is `1` for `|σ| ≤ c` and Lipschitz on the two sides `|σ| > c` is Lipschitz with the same constant. -/
theorem glue_tail {g : Pl → ℝ} {D : Set Pl} (hD : Convex ℝ D) {c L κ : ℝ} (c1 : 1 ≤ c) (κ1 : κ ≤ 1) (hL : 0 ≤ L) (cont : ContinuousOn g D) (one : ∀ x ∈ D, |x.1| ≤ c → g x = 1)
    (lip : ∀ x ∈ D, ∀ y ∈ D, c < |x.1| → c < |y.1| → SignType.sign x.1 = SignType.sign y.1 → dist x y ≤ κ → |g x - g y| ≤ L * dist x y) : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ κ → |g x - g y| ≤ L * dist x y := by
  have key : ∀ x ∈ D, ∀ y ∈ D, |x.1| ≤ c → c < |y.1| → dist x y ≤ κ → |g x - g y| ≤ L * dist x y := by
    intro x hx y hy h1 h2 d
    let e : ℝ := SignType.sign y.1
    have y0 : y.1 ≠ 0 := fun h => by rw [h, abs_zero] at h2; linarith
    have ey : e * y.1 = |y.1| := sign_mul_self y.1
    have ee : |e| = 1 := by
      rcases lt_or_gt_of_ne y0 with h | h
      · simp [e, sign_neg h]
      · simp [e, sign_pos h]
    have ex : e * x.1 ≤ c := (le_abs_self _).trans (by rw [abs_mul, ee, one_mul]; exact h1)
    let t₀ := (e * y.1 - c) / (e * y.1 - e * x.1)
    have den : 0 < e * y.1 - e * x.1 := by linarith
    have t0 : 0 < t₀ := div_pos (by linarith) den
    have t1 : t₀ ≤ 1 := by rw [div_le_one den]; linarith
    let z : ℝ → Pl := fun t => y + t • (x - y)
    have zD (t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) : z t ∈ D := hD.add_smul_sub_mem hy hx ⟨a, b⟩
    have z1 (t : ℝ) : e * (z t).1 = e * y.1 - t * (e * y.1 - e * x.1) := by change e * (y.1 + t * (x.1 - y.1)) = _; ring
    have zt : e * (z t₀).1 = c := by rw [z1, div_mul_cancel₀ _ den.ne']; ring
    have ab (u : ℝ) (h : 0 < e * u) : |u| = e * u := by rw [← abs_of_pos h, abs_mul, ee, one_mul]
    have gz : g (z t₀) = 1 := one _ (zD _ t0.le t1) (by rw [ab _ (by rw [zt]; linarith), zt])
    have cz : Continuous z := by unfold z; fun_prop
    have lim : Tendsto (fun t => |g (z t) - g y|) (𝓝[<] t₀) (𝓝 |g (z t₀) - g y|) := by
      have a : Tendsto z (𝓝[<] t₀) (𝓝[D] (z t₀)) := tendsto_nhdsWithin_iff.mpr ⟨cz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT t0] with t _ b using zD t b.1.le (b.2.le.trans t1)⟩
      exact (((cont _ (zD _ t0.le t1)).tendsto.comp a).sub_const _).abs
    rw [one x hx h1, ← gz]
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT t0] with t ht
    have tl : t ≤ 1 := ht.2.le.trans t1
    have zc : c < e * (z t).1 := by
      rw [← zt, z1, z1]
      have := mul_lt_mul_of_pos_right ht.2 den
      linarith
    have dz : dist (z t) y ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show z t - y = t • (x - y) by simp [z], norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) tl
    have sg : SignType.sign (z t).1 = SignType.sign y.1 := by
      have pz : 0 < e * (z t).1 := by linarith
      rcases lt_or_gt_of_ne y0 with h | h
      · have : e = -1 := by simp [e, sign_neg h]
        rw [this] at pz
        rw [sign_neg h, sign_neg (by linarith)]
      · have : e = 1 := by simp [e, sign_pos h]
        rw [this] at pz
        rw [sign_pos h, sign_pos (by linarith)]
    exact (lip _ (zD t ht.1.le tl) y hy (by rw [ab _ (by linarith)]; exact zc) h2 sg (dz.trans d)).trans (mul_le_mul_of_nonneg_left dz hL)
  intro x hx y hy d
  rcases le_or_gt |x.1| c with h1 | h1 <;> rcases le_or_gt |y.1| c with h2 | h2
  · rw [one x hx h1, one y hy h2, sub_self, abs_zero]; positivity
  · exact key x hx y hy h1 h2 d
  · rw [abs_sub_comm, dist_comm]; exact key y hy x hx h2 h1 (by rwa [dist_comm])
  · refine lip x hx y hy h1 h2 ?_ d
    have dd : |x.1 - y.1| ≤ 1 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (d.trans κ1)
    obtain ⟨d1, d2⟩ := abs_le.mp dd
    rcases lt_abs.mp h1 with a | a <;> rcases lt_abs.mp h2 with b | b
    · rw [sign_pos (by linarith), sign_pos (by linarith)]
    · linarith
    · linarith
    · rw [sign_neg (by linarith), sign_neg (by linarith)]

/-- Beyond the core the half neck is the graph of the collar. -/
theorem neckPiece_tail {D : StackHalfBridge} {ρ S : ℝ} (hp : 0 < D.a) (ha : D.a * 16 ≤ ρ) (ψ : ℝ → ℝ) {x : Pl} (h2 : |x.2| ≤ Real.pi / 2) (q : S - 1 < |x.1|)
    (ring : ρ / 2 ≤ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ∧ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ≤ 3 * ρ) :
    ∃ p ∈ tailPlane D.a ρ, ρ / 2 ≤ flatRadius p ∧ flatRadius p ≤ 3 * ρ ∧
      neckPiece true D.χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) (fun sign z => D.collar ρ sign (z.re, z.im)) x = collarGraph D ρ (SignType.sign x.1) p := by
  obtain ⟨r1, r2⟩ := ring
  unfold neckPiece
  rw [ite_eq_right (not_le.mpr q)]
  set z := ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x) with hz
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
    exact mul_nonneg hp.le (mul_nonneg (Real.cosh_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp h2)))
  have c1' : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have h₁ := Real.exp_one_lt_d9
    have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  refine ⟨(z.re, z.im), ⟨re0, by rw [fr]; nlinarith, by rw [fr]; linarith⟩, by rw [fr]; exact r1, by rw [fr]; exact r2, ?_⟩
  refine congrArg sphereChart (graphPoint_ext ?_ ?_ ?_).symm <;> simp [BridgeCurvature.vec, hz]

theorem hasScale_collar {D : StackHalfBridge} {ρ d : ℝ} {s : ExteriorAmbient → ℝ} (hv : D.valid ρ) (hs : D.hasScale ρ s) (hd : d = 1 ∨ d = -1) {x : Pl} (hx : x ∈ tailPlane D.a ρ) :
    s (collarGraph D ρ d x) = halfTailScale D.χ D.a D.k D.c ρ d x := by
  have h := collar_scale hv hd (hs.place 0 0 0) hx
  rw [← h]
  change _ = s ((stackFrame 0 0 0).symm (stackFrame 0 0 0 _))
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- **The ratio of the two scales on a half neck.** -/
theorem half_neck_ratio {L : ℝ} (hL : 0 ≤ L) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ {D : StackHalfBridge} {ρ S : ℝ} {s : ExteriorAmbient → ℝ} (ψ : ℝ → ℝ), D.valid ρ → D.hasScale ρ s → 0 < ρ → 4 * ρ < 1 → 4 ≤ S → D.a * Real.cosh S = 5 / 2 * ρ → D.a * 16 ≤ ρ →
    let X := neckPiece true D.χ ψ S D.a D.k 0 D.c (Function.uncurry D.B) (fun sign z => D.collar ρ sign (z.re, z.im))
    (∀ x ∈ neckInterior true S, S - 1 < |x.1| → ρ / 2 ≤ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ∧ ‖ringC D.a (x + endShift true D.χ ψ S D.a D.k 0 D.c x)‖ ≤ 3 * ρ) →
    (∀ x ∈ neckInterior true S, ContinuousAt X x ∧ X x ∈ range (D.rectangle ρ) ∧ ‖X x - sphereChartXAxis‖ ≤ 1 / 4) →
    (∀ x ∈ neckInterior true S, ∀ y ∈ neckInterior true S, dist x y ≤ 1 / 64 → ‖X x - X y‖ ≤ L * (D.a * Real.cosh x.1) * dist x y) →
    (∀ x ∈ neckInterior true S, 0 < s (X x) ∧ D.a * Real.cosh x.1 ≤ 10 * s (X x) ∧ s (X x) ≤ 10 * (D.a * Real.cosh x.1)) ∧
    ∀ x ∈ neckInterior true S, ∀ y ∈ neckInterior true S, dist x y ≤ 1 / 64 → |D.a * Real.cosh x.1 / s (X x) - D.a * Real.cosh y.1 / s (X y)| ≤ Λ * dist x y := by
  obtain ⟨Lt, hLt, tl⟩ := halfTailScale_lipschitz
  obtain ⟨m, hm, -, chord⟩ := chart_chord
  refine ⟨(5 / 2 * (Lt * (L * (5 / 2)) / m) + 6 * (5 / 2)) * 16, by positivity, ?_⟩
  intro D ρ S s ψ hv hs hρ hρ1 hS hcut a16 X ring fac lipX
  have hv' := hv
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _, _⟩ := hv'
  have up (x : Pl) (hx : x ∈ neckInterior true S) : D.a * Real.cosh x.1 ≤ 5 / 2 * ρ := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0 < S)]; exact hx.1.le)) d1.le
  have core (x : Pl) (hx : x ∈ neckInterior true S) (q : |x.1| ≤ S - 1) : s (X x) = D.a * Real.cosh x.1 := by
    have m : x ∈ coreDomain D.χ D.a D.k D.c ρ := by
      refine ⟨(hx.2 rfl).le, ?_⟩
      have dev := (abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (hx.2 rfl).le)).2
      have := mul_le_mul_of_nonneg_left (cosh_before_cut hS q) d1.le
      nlinarith
    have e : X x = sphereChart (forcedHalf D.χ D.a D.k D.c D.B x.1 x.2) := by
      change (if |x.1| ≤ S - 1 then _ else _) = _
      rw [ite_eq_left q]
      rfl
    rw [e]
    exact (hs.2.2.1 x m).2
  have sgn (x : Pl) (q : S - 1 < |x.1|) : ((SignType.sign x.1 : SignType) : ℝ) = 1 ∨ ((SignType.sign x.1 : SignType) : ℝ) = -1 := by
    have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; linarith
    rcases lt_or_gt_of_ne x0 with h | h
    · right; simp [sign_neg h]
    · left; simp [sign_pos h]
  have tail (x : Pl) (hx : x ∈ neckInterior true S) (q : S - 1 < |x.1|) := neckPiece_tail (D := D) d1 a16 ψ (hx.2 rfl).le q (ring x hx q)
  have flat (p : Pl) (d : ℝ) (hp : flatRadius p ≤ 3 * ρ) : flatRadius (chartPlane (collarGraph D ρ d p)) = flatRadius p := by rw [(plane_collar hρ1 (by linarith)).1]
  have size (x : Pl) (hx : x ∈ neckInterior true S) (q : S - 1 < |x.1|) : ρ / 4 ≤ s (X x) ∧ s (X x) ≤ 6 * ρ := by
    obtain ⟨p, hp, p1, p2, e⟩ := tail x hx q
    have b := (hs.1 _ (fac x hx).2.1).2.2
    have e' : flatRadius (chartPlane (X x)) = flatRadius p := by
      change flatRadius (chartPlane (neckPiece _ _ _ _ _ _ _ _ _ _ _)) = _
      rw [e, flat p _ p2]
    rw [e'] at b
    constructor <;> linarith [b.1, b.2]
  have low (x : Pl) (q : S - 1 < |x.1|) : 5 / 6 * ρ ≤ D.a * Real.cosh x.1 := by
    have h1 : Real.cosh S ≤ 3 * Real.cosh x.1 := by
      have a1 : Real.cosh S ≤ Real.exp S / 2 + 1 / 2 := by
        rw [Real.cosh_eq]
        have : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have a2 : Real.exp S = Real.exp (S - 1) * Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
      have a3 : Real.exp (S - 1) ≤ Real.exp |x.1| := Real.exp_le_exp.mpr q.le
      have a4 : Real.exp |x.1| / 2 ≤ Real.cosh x.1 := by rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|x.1|)]
      have a5 := Real.exp_one_lt_d9
      have a6 : 4 ≤ Real.exp (S - 1) := by have := Real.add_one_le_exp (S - 1); linarith
      nlinarith [Real.exp_pos 1]
    have := mul_le_mul_of_nonneg_left h1 d1.le
    linarith
  have pos (x : Pl) (hx : x ∈ neckInterior true S) : 0 < s (X x) := by
    rcases le_or_gt |x.1| (S - 1) with q | q
    · rw [core x hx q]; exact mul_pos d1 (Real.cosh_pos _)
    · linarith [(size x hx q).1]
  refine ⟨fun x hx => ⟨pos x hx, ?_⟩, ?_⟩
  · rcases le_or_gt |x.1| (S - 1) with q | q
    · rw [core x hx q]
      have := mul_pos d1 (Real.cosh_pos x.1)
      constructor <;> linarith
    · obtain ⟨b1, b2⟩ := size x hx q
      constructor <;> linarith [up x hx, low x q]
  · refine glue_tail (g := fun x => D.a * Real.cosh x.1 / s (X x)) (neckInterior_open true S).2 (c := S - 1) (by linarith) (by norm_num) (by positivity) ?_ ?_ ?_
    · intro x hx
      obtain ⟨G, G1, G2⟩ := (hs.1 _ (fac x hx).2.1).1
      have c : ContinuousWithinAt (fun x => s (X x)) (neckInterior true S) x := by
        have h1 : ContinuousWithinAt s (range (D.rectangle ρ)) (X x) := (G1.continuousAt.continuousWithinAt).congr_of_eventuallyEq G2 (G2.eq_of_nhdsWithin (fac x hx).2.1)
        exact h1.comp (fac x hx).1.continuousWithinAt fun y hy => (fac y hy).2.1
      exact ContinuousWithinAt.div (by fun_prop) c (pos x hx).ne'
    · intro x hx q
      change D.a * Real.cosh x.1 / s (X x) = 1
      rw [core x hx q, div_self (mul_pos d1 (Real.cosh_pos _)).ne']
    · intro x hx y hy q1 q2 sg d
      change |D.a * Real.cosh x.1 / s (X x) - D.a * Real.cosh y.1 / s (X y)| ≤ _
      obtain ⟨p, hp, p1, p2, e⟩ := tail x hx q1
      obtain ⟨p', hp', p1', p2', e'⟩ := tail y hy q2
      change X x = _ at e
      change X y = _ at e'
      rw [← sg] at e'
      have nx := (fac x hx).2.2
      have ny := (fac y hy).2.2
      rw [e] at nx
      rw [e'] at ny
      have fst (p : Pl) (h : flatRadius p ≤ 3 * ρ) : p.1 < 1 := by
        have : p.1 ≤ flatRadius p := (le_abs_self _).trans (Real.abs_le_sqrt (by unfold articlePregluingRadiusSq; linarith [sq_nonneg p.2]))
        linarith
      have ch := chord (D.collar ρ (SignType.sign x.1)) p p' (fst p p2) (fst p' p2') nx ny
      have sd := lipX x hx y hy d
      rw [e, e'] at sd
      have d0 : 0 ≤ dist x y := dist_nonneg
      have dp : dist p p' ≤ L * (5 / 2 * ρ) * dist x y / m := by
        rw [le_div_iff₀' hm]
        exact ch.trans (sd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (up x hx) hL) d0))
      have ds : |s (X x) - s (X y)| ≤ Lt * (L * (5 / 2)) / m * ρ * dist x y := by
        rw [e, e', hasScale_collar hv hs (sgn x q1) hp, hasScale_collar hv hs (sgn x q1) hp']
        refine (tl c1 c2 c3 c4 c5 d1 d2 d3 d4 (by rcases sgn x q1 with h | h <;> rw [h] <;> norm_num) p hp p' hp').trans ?_
        rw [← dist_eq_norm]
        exact (mul_le_mul_of_nonneg_left dp hLt.le).trans_eq (by ring)
      have dr : |D.a * Real.cosh x.1 - D.a * Real.cosh y.1| ≤ 5 / 2 * ρ * dist x y := by
        have cv : Convex ℝ (Icc (-S) S) := convex_Icc _ _
        have := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => D.a * Real.cosh t) (f' := fun t => D.a * Real.sinh t) (C := 5 / 2 * ρ) (fun t _ => ((Real.hasDerivAt_cosh t).const_mul D.a).hasDerivWithinAt)
          (fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos d1, ← hcut]
            refine mul_le_mul_of_nonneg_left ?_ d1.le
            have : Real.cosh t ≤ Real.cosh S := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0 < S)]; exact abs_le.mpr ht)
            exact (abs_le.mpr ⟨by have := Real.sinh_lt_cosh (-t); rw [Real.sinh_neg, Real.cosh_neg] at this; linarith, (Real.sinh_lt_cosh t).le⟩).trans this) (abs_le.mp hy.1.le) (abs_le.mp hx.1.le)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← Real.dist_eq]; exact le_max_left _ _
      obtain ⟨b1, b2⟩ := size x hx q1
      obtain ⟨b1', b2'⟩ := size y hy q2
      have P := pos x hx
      have P' := pos y hy
      have ux := up x hx
      have rx : 0 < D.a * Real.cosh x.1 := mul_pos d1 (Real.cosh_pos _)
      generalize D.a * Real.cosh x.1 = r at *
      generalize D.a * Real.cosh y.1 = r' at *
      generalize s (X x) = u at *
      generalize s (X y) = u' at *
      have id : r / u - r' / u' = (u * (r - r') - r * (u - u')) / (u * u') := by field_simp; ring
      have num : |u * (r - r') - r * (u - u')| ≤ (5 / 2 * (Lt * (L * (5 / 2)) / m) + 6 * (5 / 2)) * ρ ^ 2 * dist x y := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos P, abs_of_pos rx]
        have k1 := mul_le_mul b2 dr (abs_nonneg _) (by positivity)
        have k2 := mul_le_mul ux ds (abs_nonneg _) (by positivity)
        refine (add_le_add k1 k2).trans_eq (by ring)
      have denl : ρ ^ 2 / 16 ≤ u * u' := by nlinarith
      rw [id, abs_div, abs_of_pos (mul_pos P P'), div_le_iff₀ (mul_pos P P')]
      refine num.trans ?_
      have T0 : 0 ≤ (5 / 2 * (Lt * (L * (5 / 2)) / m) + 6 * (5 / 2)) * 16 * dist x y := by positivity
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left denl T0)


end Steklov.Realization.Nonlinear
