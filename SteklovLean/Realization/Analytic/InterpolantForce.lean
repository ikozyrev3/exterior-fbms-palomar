module

public import SteklovLean.Realization.Analytic.TailForce
public import SteklovLean.Realization.Finite.InitialFullInner

@[expose] public section

/-! **lem:continuity: the interpolated bridges.** The graphs of the bridges between the tail, the middle graph and the gap, as the construction defines them, are locally smooth functions of the lifted data,
of the numbers of the bridge and of the point. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail Jets
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The smallness of the numbers `(a, k, b, c)` of a bridge under which the tails are constructed, with `ρ = √τ`. -/
def SmallNumbers (ρ : ℝ) (n : ℝ × ℝ × ℝ × ℝ) : Prop :=
  0 < n.1 ∧ n.1 * (14 + 3 * |n.2.1| / 4) ≤ 1 / 4 ∧ |n.2.2.1| + |n.2.2.2| ≤ 1 / 24 ∧ n.1 * (Real.cosh 1 + 1) ≤ ρ / 2

theorem SmallNumbers.shift {ρ : ℝ} {n : ℝ × ℝ × ℝ × ℝ} (h : SmallNumbers ρ n) : n.1 ^ 2 * (10 + |n.2.1| / 4) + 2 * n.1 * (|n.2.2.1| + |n.2.2.2|) < ρ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 : n.1 ^ 2 * (10 + |n.2.1| / 4) ≤ n.1 * (1 / 4) := by
    rw [sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h1.le
    nlinarith [abs_nonneg n.2.1]
  have a2 : 2 * n.1 * (|n.2.2.1| + |n.2.2.2|) ≤ 2 * n.1 * (1 / 24) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have a3 : 1 < Real.cosh 1 + 1 := by linarith [Real.cosh_pos 1]
  nlinarith

theorem smallNumbers_of_bounds {N τ a k b c : ℝ} (hN : 1 ≤ N) (ht : 0 < τ) (h3 : Real.sqrt τ ≤ 1 / (N * (56 + 3 * N))) (h4 : Real.sqrt τ ≤ 1 / (2 * N * (Real.cosh 1 + 1))) (h5 : Real.sqrt τ ≤ 1 / (24 * N ^ 2))
    (h6 : Real.sqrt τ ≤ 1) (ha : 0 < a) (haτ : a ≤ N * τ) (hk : |k| ≤ N) (hbc : |b| + |c| ≤ N * a) : SmallNumbers (Real.sqrt τ) (a, k, b, c) := by
  set ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  have N0 : 0 < N := by linarith
  have cp := Real.cosh_pos 1
  have aρ : a ≤ N * ρ := haτ.trans (mul_le_mul_of_nonneg_left (by nlinarith) N0.le)
  refine ⟨ha, ?_, ?_, ?_⟩
  · have h := (le_div_iff₀ (by positivity)).mp h3
    have : a * (14 + 3 * |k| / 4) ≤ N * ρ * (14 + 3 * N / 4) := by gcongr
    change a * (14 + 3 * |k| / 4) ≤ 1 / 4
    nlinarith
  · have h := (le_div_iff₀ (by positivity)).mp h5
    have : N * a ≤ N * (N * ρ) := mul_le_mul_of_nonneg_left aρ N0.le
    change |b| + |c| ≤ 1 / 24
    nlinarith
  · have h := (le_div_iff₀ (by positivity)).mp h4
    calc a * (Real.cosh 1 + 1) ≤ N * τ * (Real.cosh 1 + 1) := by gcongr
      _ = ρ * (ρ * (2 * N * (Real.cosh 1 + 1))) / 2 := by rw [← ρ2]; ring
      _ ≤ ρ * 1 / 2 := by gcongr
      _ = ρ / 2 := by ring

section tails
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
include hc he hs hn hm

/-- The tail of the construction at a full centre is a bridge tail. -/
theorem fullTailHeight_isBridgeTail {a k b c sign R : ℝ} (ha : 0 < a) (hk : a * (14 + 3 * |k| / 4) ≤ 1 / 4) (hb : |b| + |c| ≤ 1 / 24) (hR : a * (Real.cosh 1 + 1) ≤ R) (hsg : |sign| = 1) (B : ℝ × ℝ → ℝ) :
    IsBridgeTail false χ R a k b c sign B fun x => fullTailHeight χ a k b c sign (curry B) (x.re, x.im) := by
  intro x hx
  have hl : R ≤ ‖x‖ := hx.1
  obtain ⟨u1, u2, u3⟩ := fullCut_spec hc he hs hn hm ha hk hb (hR.trans hl) hsg (x.arg : Real.Angle)
  set σ := fullCut χ a k b c sign ‖x‖ (x.arg : Real.Angle)
  rw [fullRadius_coe] at u2
  have esq : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [articlePregluingRadiusSq, sq]
  obtain ⟨p0, p1⟩ := forced_horizontal false χ a k b c (fun u v => B (u, v)) σ x.arg
  have rr : rawRadius false a k σ x.arg - forceHeight χ a b c σ x.arg / Real.cosh σ = ‖x‖ := u2
  refine ⟨σ, u1, u2, fun s h e => u3 s h ((fullRadius_coe _ _ _ _ _ _ _).trans e), ?_, ?_, ?_⟩
  · exact p0.trans (by rw [rr, Complex.norm_mul_cos_arg])
  · exact p1.trans (by rw [rr, Complex.norm_mul_sin_arg])
  · have ang : fullAngle (x.re, x.im) = (x.arg : Real.Angle) := rfl
    unfold fullTailHeight
    beta_reduce
    rw [ang, esq, Real.sqrt_sq (norm_nonneg x), fullPoint_raw]
    rfl

/-- The tail of the construction at a boundary mark is a bridge tail. -/
theorem tailHeight_isBridgeTail {a k c sign R : ℝ} (ha : 0 < a) (hk : a * (14 + 3 * |k| / 4) ≤ 1 / 4) (hb : |(0 : ℝ)| + |c| ≤ 1 / 24) (hR : a * (Real.cosh 1 + 1) ≤ R) (hsg : |sign| = 1) (B : ℝ × ℝ → ℝ) :
    IsBridgeTail true χ R a k 0 c sign B fun x => tailHeight χ a k c sign (curry B) (x.re, x.im) := by
  intro x hx
  have hl : R ≤ ‖x‖ := hx.1.1
  have hp : 0 < ‖x‖ := (mul_pos ha (by linarith [Real.cosh_pos 1])).trans_le (hR.trans hl)
  have hφ : |x.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hx.2
  obtain ⟨u1, u2, u3⟩ := tailParam_spec hc he hs hn hm ha hk (by rwa [abs_zero, zero_add] at hb) (hR.trans hl) hsg hφ
  have eray : ((x.re, x.im) : ℝ × ℝ) = ray x.arg ‖x‖ := by
    unfold ray
    rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have esq : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by rw [eray]; exact ray_square _ _
  have ang : articlePregluingHalfAngle (x.re, x.im) = x.arg := by rw [eray]; exact ray_half_angle hp hφ
  obtain ⟨p0, p1⟩ := forced_horizontal true χ a k 0 c (fun u v => B (u, v)) (tailParam χ a k c sign ‖x‖ x.arg) x.arg
  have rr : rawRadius true a k (tailParam χ a k c sign ‖x‖ x.arg) x.arg - forceHeight χ a 0 c (tailParam χ a k c sign ‖x‖ x.arg) x.arg / Real.cosh (tailParam χ a k c sign ‖x‖ x.arg) = ‖x‖ := u2
  refine ⟨tailParam χ a k c sign ‖x‖ x.arg, u1, u2, u3, ?_, ?_, ?_⟩
  · exact p0.trans (by rw [rr, Complex.norm_mul_cos_arg])
  · exact p1.trans (by rw [rr, Complex.norm_mul_sin_arg])
  · unfold tailHeight
    simp only [ang, esq, Real.sqrt_sq (norm_nonneg x)]
    rfl

omit hc he hs hn hm in
/-- Inside the radius `3ρ` the outer sheet does not enter the interpolation. -/
theorem threeStage_inner {ρ : ℝ} (hρ : 0 < ρ) (t p o : ℝ × ℝ → ℝ) {x : ℂ} (hx : ‖x‖ ≤ 3 * ρ) :
    articlePregluingThreeStageInterpolation ρ t p o (x.re, x.im) = articlePregluingGraphBlend ρ (2 * ρ) t p (x.re, x.im) := by
  have esq : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [articlePregluingRadiusSq, sq]
  have h : articlePregluingOuterInterpolation ρ p o (x.re, x.im) = p (x.re, x.im) := by
    refine articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ ?_
    rw [esq]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  unfold articlePregluingThreeStageInterpolation
  simp only [articlePregluingGraphBlend] at h ⊢
  rw [h]

/-- **The blend of the tail and the plateau is locally one smooth function** of the parameters, the numbers and the point. -/
theorem exists_blend_function {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : WithTop ℕ∞} (hm' : m ≤ ∞) (half : Bool) {sign ρ : ℝ} (hsg : |sign| = 1) (hρ : 0 < ρ) {𝔅 𝔊 : Q × ℝ × ℝ → ℝ} {q₀ : Q}
    {n₀ : ℝ × ℝ × ℝ × ℝ} {x₀ : ℂ} (small : SmallNumbers ρ n₀) (l0 : ρ / 2 < ‖x₀‖) (l1 : ‖x₀‖ < 3 * ρ) (re0 : half = true → 0 ≤ x₀.re) (h𝔅 : ∀ u : ℝ × ℝ, ‖u‖ ≤ 4 * ρ → ContDiffAt ℝ m 𝔅 (q₀, u))
    {s : Set (Q × ℝ × ℝ)} (h𝔊 : ContDiffWithinAt ℝ m 𝔊 s (q₀, (x₀.re, x₀.im))) :
    ∃ T : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ℝ, ContDiffWithinAt ℝ m T {y | (y.1.1, (y.2.re, y.2.im)) ∈ s} ((q₀, n₀), x₀) ∧ ∀ᶠ y in 𝓝 ((q₀, n₀), x₀), ∀ (B G : ℝ × ℝ → ℝ) (F : ℂ → ℝ), (half = true → 0 ≤ y.2.re) →
      (∀ u : ℝ × ℝ, ‖u‖ ≤ 4 * ρ → B u = 𝔅 (y.1.1, u)) → (ρ ≤ ‖y.2‖ → G (y.2.re, y.2.im) = 𝔊 (y.1.1, (y.2.re, y.2.im))) →
      IsBridgeTail half χ ρ y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 sign B F → IsBridgeTail half χ (ρ / 2) y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 sign B F →
      articlePregluingGraphBlend ρ (2 * ρ) (fun p => F ⟨p.1, p.2⟩) (articlePregluingPlateauGraph sign B G) (y.2.re, y.2.im) = T y := by
  obtain ⟨a, k, b, c⟩ := n₀
  have sh := small.shift
  obtain ⟨ha, hk, hb, haR⟩ := small
  -- one of the two rings contains a neighbourhood of the point
  obtain ⟨R, hR, haR', hl, hu, which⟩ : ∃ R, 0 < R ∧ a * (Real.cosh 1 + 1) ≤ R ∧ R < ‖x₀‖ ∧ ‖x₀‖ < 4 * R ∧ (R = ρ ∨ R = ρ / 2) := by
    rcases lt_or_ge ‖x₀‖ (2 * ρ) with h | h
    · exact ⟨ρ / 2, by linarith, haR, l0, by linarith, Or.inr rfl⟩
    · exact ⟨ρ, hρ, haR.trans (by linarith), by linarith, by linarith, Or.inl rfl⟩
  have mem {x : ℂ} (h1 : R < ‖x‖) (h2 : ‖x‖ < 4 * R) (h3 : half = true → 0 ≤ x.re) : x ∈ matchingRing half R := by
    cases half
    · exact ⟨h1.le, h2.le⟩
    · exact ⟨⟨h1.le, h2.le⟩, h3 rfl⟩
  obtain ⟨T, cT, eT⟩ := exists_tail_function (Q := Q) hc he hs hn hm hm' half hsg hR (𝔅 := 𝔅) (q₀ := q₀) ha hk hb haR' (mem hl hu re0) (ρ := 4 * ρ) (by linarith) h𝔅
  let y₀ : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ := ((q₀, a, k, b, c), x₀)
  let xy : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ℝ × ℝ := fun y => (y.2.re, y.2.im)
  have cxy : ContDiffAt ℝ ∞ xy y₀ := (Complex.reCLM.contDiff.contDiffAt.comp y₀ contDiffAt_snd).prodMk (Complex.imCLM.contDiff.contDiffAt.comp y₀ contDiffAt_snd)
  let w : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ℝ := fun y => articlePregluingRadialWeight ρ (2 * ρ) (xy y)
  have cw : ContDiffAt ℝ m w y₀ := (articlePregluingRadialWeight_contDiff.contDiffAt.comp y₀ cxy).of_le hm'
  have cq : ContDiffAt ℝ m (fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => (y.1.1, xy y)) y₀ := contDiffAt_fst.fst.prodMk (cxy.of_le hm')
  have sup (x : ℂ) : ‖((x.re, x.im) : ℝ × ℝ)‖ ≤ ‖x‖ := max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
  have cB : ContDiffAt ℝ m (fun y => 𝔅 (y.1.1, xy y)) y₀ := ContDiffAt.comp y₀ (g := 𝔅) (f := fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => (y.1.1, xy y)) (h𝔅 _ ((sup x₀).trans (by linarith))) cq
  have cG : ContDiffWithinAt ℝ m (fun y => 𝔊 (y.1.1, xy y)) {y | (y.1.1, (y.2.re, y.2.im)) ∈ s} y₀ :=
    ContDiffWithinAt.comp y₀ (g := 𝔊) (f := fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => (y.1.1, xy y)) h𝔊 cq.contDiffWithinAt fun y hy => hy
  refine ⟨fun y => w y * T y + (1 - w y) * (𝔅 (y.1.1, xy y) + sign * 𝔊 (y.1.1, xy y)),
    (cw.mul cT).contDiffWithinAt.add ((contDiffAt_const.sub cw).contDiffWithinAt.mul (cB.contDiffWithinAt.add (contDiffWithinAt_const.mul cG))), ?_⟩
  have cn : ContinuousAt (fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => ‖y.2‖) y₀ := continuousAt_snd.norm
  filter_upwards [eT, cn.eventually (lt_mem_nhds hl), cn.eventually (gt_mem_nhds hu), cn.eventually (gt_mem_nhds l1)] with y h1 h2 h3 h4 B G F hre hB hG T1 T2
  have tl : F y.2 = T y := h1 B F (mem h2 h3 hre) hB (by rcases which with rfl | rfl; exacts [T1, T2])
  have eB : B (xy y) = 𝔅 (y.1.1, xy y) := hB _ ((sup y.2).trans (by linarith))
  change w y * F y.2 + (1 - w y) * (B (xy y) + sign * G (xy y)) = _
  rw [tl, eB]
  rcases le_or_gt ρ ‖y.2‖ with h | h
  · rw [show G (xy y) = 𝔊 (y.1.1, xy y) from hG h]
  · have : w y = 1 := by
      refine articlePregluingRadialWeight_eq_one_of_radiusSq_le hρ.le (by linarith) _ ?_
      have esq : articlePregluingRadiusSq (y.2.re, y.2.im) = ‖y.2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [articlePregluingRadiusSq, sq]
      change articlePregluingRadiusSq (y.2.re, y.2.im) ≤ _
      rw [esq]
      exact pow_le_pow_left₀ (norm_nonneg _) h.le 2
    rw [this]
    ring
end tails


end Steklov.Realization.Analytic
