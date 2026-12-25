module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import SteklovLean.Realization.Analytic.SheetCutoffGreen

@[expose] public section

/-! Green's formula on the whole half strip: the end contributes nothing if `u` is bounded, `v` is bounded and `v_t → 0`.
No bound for the derivatives of `u` is needed: the height cutoff is put on `v`. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

theorem RegularAt.congr {a : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : RegularAt a u p) (he : v =ᶠ[𝓝 p] u) :
    RegularAt a v p := by
  have h1 : radialD a v =ᶠ[𝓝 p] radialD a u := by
    filter_upwards [he.eventually_nhds] with q hq
    have hl : (fun t => v (t, q.2)) =ᶠ[𝓝 q.1] fun t => u (t, q.2) := (line_t q).continuousAt.eventually hq
    exact (hl.filter_mono nhdsWithin_le_nhds).derivWithin_eq hl.self_of_nhds
  have h2 : angularD v =ᶠ[𝓝 p] angularD u := by
    filter_upwards [he.eventually_nhds] with q hq
    have hl : (fun θ => v (q.1, θ)) =ᶠ[𝓝 q.2] fun θ => u (q.1, θ) := (line_θ q).continuousAt.eventually hq
    exact hl.deriv_eq
  refine ⟨h.value.congr_of_eventuallyEq (nhdsWithin_le_nhds he) he.self_of_nhds,
    h.radial.congr_of_eventuallyEq (nhdsWithin_le_nhds h1) h1.self_of_nhds,
    h.angular.congr_of_eventuallyEq (nhdsWithin_le_nhds h2) h2.self_of_nhds,
    fun hp => (h.interior hp).congr_of_eventuallyEq he, ?_⟩
  filter_upwards [h.lines, nhdsWithin_le_nhds he.eventually_nhds, self_mem_nhdsWithin] with q h3 hq hqa
  have l1 : (fun t => v (t, q.2)) =ᶠ[𝓝 q.1] fun t => u (t, q.2) := (line_t q).continuousAt.eventually hq
  have l2 : (fun θ => v (q.1, θ)) =ᶠ[𝓝 q.2] fun θ => u (q.1, θ) := (line_θ q).continuousAt.eventually hq
  exact ⟨h3.1.congr_of_eventuallyEq (l1.filter_mono nhdsWithin_le_nhds) l1.self_of_nhds, h3.2.congr_of_eventuallyEq l2⟩

theorem regularAt_of_contDiffAt {a : ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : a < p.1) (hu : ContDiffAt ℝ 2 u p) :
    RegularAt a u p :=
  ⟨hu.continuousAt.continuousWithinAt, (radialD_differentiableAt hp hu).continuousAt.continuousWithinAt,
    (angularD_differentiableAt hu).continuousAt.continuousWithinAt, fun _ => hu,
    nhdsWithin_le_nhds ((hu.eventually (by simp)).mono fun q hq => by
      have h := (hq.differentiableAt (by norm_num)).hasFDerivAt
      exact ⟨(h.comp_hasDerivAt q.1 (line_t q)).differentiableAt.differentiableWithinAt,
        (h.comp_hasDerivAt q.2 (line_θ q)).differentiableAt⟩)⟩

/-- The cutoff in the height: `1` for `t ≤ S`, `0` for `t ≥ S + L`. -/
def heightCutoff (S L t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - S) / L)

theorem smoothTransition_deriv_bounds : ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |deriv Real.smoothTransition x| ≤ K) ∧
    ∀ x, |deriv (deriv Real.smoothTransition) x| ≤ K := by
  have h2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ 1 (deriv Real.smoothTransition) := (contDiff_succ_iff_deriv (n := 1)).mp h2 |>.2.2
  have h0 : Continuous (deriv (deriv Real.smoothTransition)) := h1.continuous_deriv (by norm_num)
  have hout (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : ∃ c, Real.smoothTransition =ᶠ[𝓝 x] fun _ => c := by
    rcases lt_or_ge x 0 with h | h
    · exact ⟨0, (gt_mem_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)⟩
    · have h' : 1 < x := by
        by_contra hc
        exact hx ⟨h, not_lt.mp hc⟩
      exact ⟨1, (lt_mem_nhds h').mono fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)⟩
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn (h0.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max 0 (max K1 K2), le_max_left _ _, fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hK1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨c, hc⟩ := hout x hx
    rw [hc.deriv_eq]
    simp
  · exact (hK2 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨c, hc⟩ := hout x hx
    rw [hc.deriv.deriv_eq]
    simp

section
variable {S L : ℝ}

theorem heightCutoff_contDiff (S L : ℝ) : ContDiff ℝ 2 (heightCutoff S L) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const L))

theorem heightCutoff_one (hL : 0 < L) {t : ℝ} (ht : t ≤ S) : heightCutoff S L t = 1 := by
  unfold heightCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), sub_zero]

theorem heightCutoff_zero (hL : 0 < L) {t : ℝ} (ht : S + L ≤ t) : heightCutoff S L t = 0 := by
  unfold heightCutoff
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr (by linarith)), sub_self]

theorem heightCutoff_abs_le (S L t : ℝ) : |heightCutoff S L t| ≤ 1 := by
  unfold heightCutoff
  rw [abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg ((t - S) / L), Real.smoothTransition.le_one ((t - S) / L)]

theorem heightCutoff_deriv (S L t : ℝ) :
    deriv (heightCutoff S L) t = -(deriv Real.smoothTransition ((t - S) / L) / L) := by
  have h1 : HasDerivAt (fun t : ℝ => (t - S) / L) (1 / L) t := ((hasDerivAt_id t).sub_const S).div_const L
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((t - S) / L)) ((t - S) / L) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h := ((h2.comp t h1).const_sub 1).deriv
  refine Eq.trans h ?_
  ring

theorem heightCutoff_deriv2 (S L t : ℝ) :
    deriv (deriv (heightCutoff S L)) t = -(deriv (deriv Real.smoothTransition) ((t - S) / L) / L ^ 2) := by
  have h2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have h1' : ContDiff ℝ 1 (deriv Real.smoothTransition) := (contDiff_succ_iff_deriv (n := 1)).mp h2 |>.2.2
  have h1 : HasDerivAt (fun t : ℝ => (t - S) / L) (1 / L) t := ((hasDerivAt_id t).sub_const S).div_const L
  have h3 : HasDerivAt (deriv Real.smoothTransition) (deriv (deriv Real.smoothTransition) ((t - S) / L)) ((t - S) / L) :=
    (h1'.differentiable (by norm_num) _).hasDerivAt
  rw [show deriv (heightCutoff S L) = fun t => -(deriv Real.smoothTransition ((t - S) / L) / L) from
    funext (heightCutoff_deriv S L)]
  have h : HasDerivAt (fun t => -(deriv Real.smoothTransition ((t - S) / L) / L))
      (-(deriv (deriv Real.smoothTransition) ((t - S) / L) * (1 / L) / L)) t := by
    have h4 : HasDerivAt (fun t => deriv Real.smoothTransition ((t - S) / L))
        (deriv (deriv Real.smoothTransition) ((t - S) / L) * (1 / L)) t := by
      have h5 := h3.comp t h1
      exact h5
    exact (h4.div_const L).fun_neg
  rw [h.deriv, mul_one_div, div_div, pow_two]

theorem heightCutoff_eventually_one (hL : 0 < L) {t : ℝ} (ht : t < S) : heightCutoff S L =ᶠ[𝓝 t] fun _ => 1 :=
  (gt_mem_nhds ht).mono fun _ hs => heightCutoff_one hL (le_of_lt hs)

theorem heightCutoff_eventually_zero (hL : 0 < L) {t : ℝ} (ht : S + L < t) : heightCutoff S L =ᶠ[𝓝 t] fun _ => 0 :=
  (lt_mem_nhds ht).mono fun _ hs => heightCutoff_zero hL (le_of_lt hs)

end

/-- The operator applied to `κ(t) v`. -/
theorem cylinderOp_cutoff {a : ℝ} (b V : ℝ → ℝ) {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) {v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : a < p.1)
    (hv : ContDiffAt ℝ 2 v p) : cylinderOp b V (fun q => κ q.1 * v q) p =
      κ p.1 * cylinderOp b V v p + 2 * deriv κ p.1 * radialD a v p + deriv (deriv κ) p.1 * v p +
        b p.1 * deriv κ p.1 * v p := by
  have hκ1 : ContDiff ℝ 1 (deriv κ) := (contDiff_succ_iff_deriv (n := 1)).mp hκ |>.2.2
  have d0 (t : ℝ) : HasDerivAt κ (deriv κ t) t := (hκ.differentiable (by norm_num) t).hasDerivAt
  have d1 : HasDerivAt (deriv κ) (deriv (deriv κ) p.1) p.1 := (hκ1.differentiable (by norm_num) _).hasDerivAt
  have e1 : (fun s => deriv (fun t => κ t * v (t, p.2)) s) =ᶠ[𝓝 p.1]
      fun s => deriv κ s * v (s, p.2) + κ s * radialD a v (s, p.2) := by
    have h1 : ∀ᶠ s in 𝓝 p.1, ContDiffAt ℝ 2 v (s, p.2) :=
      (line_t p).continuousAt.eventually (hv.eventually (by simp))
    filter_upwards [h1, lt_mem_nhds hp] with s hs hs'
    exact ((d0 s).mul (value_line_t (p := (s, p.2)) hs' hs)).deriv
  have e2 : (fun φ => deriv (fun θ => κ p.1 * v (p.1, θ)) φ) = fun φ => κ p.1 * deriv (fun θ => v (p.1, θ)) φ :=
    funext fun φ => deriv_const_mul_field _
  have h2 := ((d1.mul (value_line_t hp hv)).add ((d0 p.1).mul (radialD_line hp hv))).deriv
  have h3 := e1.self_of_nhds
  unfold cylinderOp
  simp only at h3 ⊢
  rw [e1.deriv_eq, e2, deriv_const_mul_field, h3, ← radialD_eq hp]
  refine (congrArg (fun x => x + _ + _ + _) h2).trans ?_
  ring

/-- **Green's formula on the half strip.** `ζ` equals one for `t ≥ T₁`; `u` is homogeneous and bounded there; `v` is bounded
with `v_t → 0`, and its source vanishes for `t ≥ T₁`. -/
theorem end_green {a T1 : ℝ} (haT : a < T1) {ρ b V : ℝ → ℝ} (hρ : ∀ t, HasDerivAt ρ (ρ t * b t) t) {ζ u v g : ℝ × ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζ1 : ∀ t θ, T1 ≤ t → ζ (t, θ) = 1)
    (hreg : ∀ p : ℝ × ℝ, a ≤ p.1 → (∀ᶠ q in 𝓝 p, ζ q = 0) ∨ (RegularAt a u p ∧ RegularAt a v p ∧
      ContinuousWithinAt g {q | a ≤ q.1} p))
    (heq : ∀ p : ℝ × ℝ, a < p.1 → ζ p = 0 ∨ (cylinderOp b V u p = 0 ∧ cylinderOp b V v p = g p))
    (hbd : ∀ θ, ζ (a, θ) = 0 ∨ (radialD a u (a, θ) = 0 ∧ radialD a v (a, θ) = 0))
    (hζp : ∀ t θ, ζ (t, θ + 2 * Real.pi) = ζ (t, θ)) (hup : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (hvp : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ)) {Mu Mv Cρ : ℝ} (hu : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |u p| ≤ Mu)
    (hv : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |v p| ≤ Mv)
    (hvt : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD a v p| ≤ ε)
    (hg : ∀ p : ℝ × ℝ, T1 ≤ p.1 → g p = 0) (hb : ∀ t, T1 ≤ t → b t = 0) (hCρ : ∀ t, T1 ≤ t → |ρ t| ≤ Cρ) :
    ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), ρ t * (fderiv ℝ ζ (t, θ) (1, 0) * crossRadial a u v (t, θ) +
      fderiv ℝ ζ (t, θ) (0, 1) * crossAngular u v (t, θ) + ζ (t, θ) * (u (t, θ) * g (t, θ))) = 0 := by
  obtain ⟨K, hK, hK1, hK2⟩ := smoothTransition_deriv_bounds
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans (hu (T1, 0) le_rfl)
  have hMv : 0 ≤ Mv := (abs_nonneg _).trans (hv (T1, 0) le_rfl)
  have hC0 : 0 ≤ Cρ := (abs_nonneg _).trans (hCρ T1 le_rfl)
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun t => (hρ t).continuousAt
  have hπ := Real.pi_pos
  -- the main estimate
  have main (ε : ℝ) (hε : 0 < ε) (T : ℝ) (hT1 : T1 + 1 ≤ T) (hT : 1 ≤ T) (haT0 : 0 ≤ T1 + T)
      (hεT : ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD a v p| ≤ ε) :
      |∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), ρ t * (fderiv ℝ ζ (t, θ) (1, 0) * crossRadial a u v (t, θ) +
        fderiv ℝ ζ (t, θ) (0, 1) * crossAngular u v (t, θ) + ζ (t, θ) * (u (t, θ) * g (t, θ)))| ≤
        Cρ * Mu * (2 * (K / T) * ε + K / T ^ 2 * Mv) * (2 * Real.pi) * (5 * T) := by
    have hT0 : 0 < T := by linarith
    set κ := heightCutoff T T with hκ
    set κ2 := heightCutoff (2 * T + 1) 1 with hκ2
    have hκc : ContDiff ℝ 2 κ := heightCutoff_contDiff T T
    have hκ2c : ContDiff ℝ 2 κ2 := heightCutoff_contDiff _ 1
    have hκ1c : ContDiff ℝ 1 (deriv κ) := (contDiff_succ_iff_deriv (n := 1)).mp hκc |>.2.2
    have hκ0c : Continuous (deriv (deriv κ)) := hκ1c.continuous_deriv (by norm_num)
    have hζ2 : ContDiff ℝ 1 (fun q : ℝ × ℝ => ζ q * κ2 q.1) := hζ.mul ((hκ2c.of_le (by norm_num)).comp contDiff_fst)
    have low {t : ℝ} (ht : t < T) : κ =ᶠ[𝓝 t] fun _ => 1 := heightCutoff_eventually_one hT0 ht
    have low1 {t : ℝ} (ht : t < T) : deriv κ t = 0 := by rw [(low ht).deriv_eq, deriv_const]
    have low2 {t : ℝ} (ht : t < T) : deriv (deriv κ) t = 0 := by rw [(low ht).deriv.deriv_eq]; simp
    let v' : ℝ × ℝ → ℝ := fun q => κ q.1 * v q
    let g' : ℝ × ℝ → ℝ := fun q => κ q.1 * g q + (2 * deriv κ q.1 * radialD a v q + deriv (deriv κ) q.1 * v q +
      b q.1 * deriv κ q.1 * v q)
    have near {p : ℝ × ℝ} (hp : p.1 < T) : v' =ᶠ[𝓝 p] v :=
      (continuousAt_fst.eventually (low hp)).mono fun q hq => by
        change κ q.1 * v q = v q
        rw [hq, one_mul]
    have nearg {p : ℝ × ℝ} (hp : p.1 < T) : g' =ᶠ[𝓝 p] g := by
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hp)] with q hq
      change κ q.1 * g q + (2 * deriv κ q.1 * radialD a v q + deriv (deriv κ) q.1 * v q +
        b q.1 * deriv κ q.1 * v q) = g q
      rw [low1 hq, low2 hq, (low hq).self_of_nhds]
      ring
    have high {p : ℝ × ℝ} (hp : T ≤ p.1) : RegularAt a u p ∧ RegularAt a v p := by
      rcases hreg p (by linarith) with h | h
      · have := h.self_of_nhds
        rw [hζ1 p.1 p.2 (by linarith)] at this
        exact absurd this one_ne_zero
      · exact ⟨h.1, h.2.1⟩
    have hreg' (p : ℝ × ℝ) (hp : a ≤ p.1) : (∀ᶠ q in 𝓝 p, ζ q * κ2 q.1 = 0) ∨ (RegularAt a u p ∧ RegularAt a v' p ∧
        ContinuousWithinAt (fun _ : ℝ × ℝ => (0 : ℝ)) {q | a ≤ q.1} p ∧ ContinuousWithinAt g' {q | a ≤ q.1} p) := by
      rcases lt_or_ge p.1 T with h | h
      · rcases hreg p hp with h' | ⟨h1, h2, h3⟩
        · exact Or.inl (h'.mono fun q hq => by rw [hq, zero_mul])
        · exact Or.inr ⟨h1, h2.congr (near h), continuousWithinAt_const,
            h3.congr_of_eventuallyEq (nhdsWithin_le_nhds (nearg h)) (nearg h).self_of_nhds⟩
      · obtain ⟨h1, h2⟩ := high h
        have hap : a < p.1 := by linarith
        have hv2 := h2.interior hap
        refine Or.inr ⟨h1, regularAt_of_contDiffAt hap ((hκc.contDiffAt.comp p contDiffAt_fst).mul hv2),
          continuousWithinAt_const, ?_⟩
        have hc : ContinuousAt (fun q : ℝ × ℝ => 2 * deriv κ q.1 * radialD a v q + deriv (deriv κ) q.1 * v q) p :=
          ((continuousAt_const.mul (hκ1c.continuous.continuousAt.comp continuousAt_fst)).mul
            (radialD_differentiableAt hap hv2).continuousAt).add
            ((hκ0c.continuousAt.comp continuousAt_fst).mul hv2.continuousAt)
        refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
        filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (by linarith : T1 < p.1))] with q hq
        change κ q.1 * g q + (2 * deriv κ q.1 * radialD a v q + deriv (deriv κ) q.1 * v q +
          b q.1 * deriv κ q.1 * v q) = _
        rw [hg q (le_of_lt hq), hb q.1 (le_of_lt hq)]
        ring
    have hend : a ≤ 2 * T + 2 := by linarith
    have hG := cutoff_green hend hρ (V := V) (f := fun _ => 0) (g := g') hζ2
      (fun θ => by
        change ζ (2 * T + 2, θ) * κ2 (2 * T + 2) = 0
        rw [hκ2, heightCutoff_zero one_pos (by linarith), mul_zero]) hreg' (fun p hp => by
        rcases hreg p hp.le with h' | ⟨-, h2, -⟩
        · exact Or.inl (by rw [h'.self_of_nhds, zero_mul])
        · rcases heq p hp with h | ⟨h3, h4⟩
          · exact Or.inl (by rw [h, zero_mul])
          · refine Or.inr ⟨h3, ?_⟩
            rw [cylinderOp_cutoff b V hκc hp (h2.interior hp), h4]
            ring) (fun θ => (hbd θ).imp (fun h => by rw [h, zero_mul]) fun h => ⟨h.1, by
              have hl : (fun t => v' (t, θ)) =ᶠ[𝓝 a] fun t => v (t, θ) :=
                (line_t (a, θ)).continuousAt.eventually (near (p := (a, θ)) (by change a < T; linarith))
              exact ((hl.filter_mono nhdsWithin_le_nhds).derivWithin_eq hl.self_of_nhds).trans h.2⟩)
      (fun t θ => by simp only [hζp]) hup (fun t θ => by simp only [v', hvp])
    have hcont := cutoff_integrand_continuousOn hρc hζ2 hreg'
    set D : ℝ × ℝ → ℝ := fun q => ρ q.1 * (fderiv ℝ (fun q : ℝ × ℝ => ζ q * κ2 q.1) q (1, 0) * crossRadial a u v' q +
      fderiv ℝ (fun q : ℝ × ℝ => ζ q * κ2 q.1) q (0, 1) * crossAngular u v' q +
        (ζ q * κ2 q.1) * (u q * g' q - v' q * 0)) with hD
    have hint (s r : ℝ) (hs : a ≤ s) (hsr : s ≤ r) :
        IntervalIntegrable (fun t => ∫ θ in 0..(2 * Real.pi), D (t, θ)) volume s r := by
      have h1 : IntegrableOn D (Icc s r ×ˢ Icc 0 (2 * Real.pi)) :=
        (hcont.mono fun q hq => hs.trans hq.1.1).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have h2 : Integrable D ((volume.restrict (Ioc s r)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsr]
      refine h2.integral_prod_left.congr (Eventually.of_forall fun t => ?_)
      exact (intervalIntegral.integral_of_le (by positivity)).symm
    have hG' : ∫ t in a..(2 * T + 2), ∫ θ in 0..(2 * Real.pi), D (t, θ) = 0 := hG
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a T1 le_rfl haT.le)
      (hint T1 (2 * T + 2) haT.le (by linarith))] at hG'
    have hfirst : ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), D (t, θ) = ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi),
        ρ t * (fderiv ℝ ζ (t, θ) (1, 0) * crossRadial a u v (t, θ) +
          fderiv ℝ ζ (t, θ) (0, 1) * crossAngular u v (t, θ) + ζ (t, θ) * (u (t, θ) * g (t, θ))) := by
      refine intervalIntegral.integral_congr fun t ht => intervalIntegral.integral_congr fun θ _ => ?_
      rw [uIcc_of_le haT.le] at ht
      have hlt : t < T := by linarith [ht.2]
      have hz : (fun q : ℝ × ℝ => ζ q * κ2 q.1) =ᶠ[𝓝 (t, θ)] ζ := by
        have h := heightCutoff_eventually_one (S := 2 * T + 1) one_pos (by linarith : t < 2 * T + 1)
        exact ((continuousAt_fst (p := (t, θ))).eventually h).mono fun q hq => by
          change ζ q * κ2 q.1 = ζ q
          rw [show κ2 q.1 = 1 from hq, mul_one]
      have n1 := near (p := (t, θ)) hlt
      have hl1 : (fun s => v' (s, θ)) =ᶠ[𝓝 t] fun s => v (s, θ) := (line_t (t, θ)).continuousAt.eventually n1
      have hl2 : (fun s => v' (t, s)) =ᶠ[𝓝 θ] fun s => v (t, s) := (line_θ (t, θ)).continuousAt.eventually n1
      have r1 : radialD a v' (t, θ) = radialD a v (t, θ) :=
        (hl1.filter_mono nhdsWithin_le_nhds).derivWithin_eq hl1.self_of_nhds
      have r2 : angularD v' (t, θ) = angularD v (t, θ) := hl2.deriv_eq
      have r3 : ζ (t, θ) * κ2 t = ζ (t, θ) := hz.self_of_nhds
      simp only [hD, crossRadial, crossAngular]
      rw [hz.fderiv_eq, r1, r2, n1.self_of_nhds, (nearg (p := (t, θ)) hlt).self_of_nhds, r3]
      ring
    have hbound : ∀ t ∈ uIoc T1 (2 * T + 2), ‖∫ θ in 0..(2 * Real.pi), D (t, θ)‖ ≤
        Cρ * Mu * (2 * (K / T) * ε + K / T ^ 2 * Mv) * (2 * Real.pi) := by
      intro t ht
      rw [uIoc_of_le (by linarith)] at ht
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (C := Cρ * Mu * (2 * (K / T) * ε + K / T ^ 2 * Mv)) (f := fun θ => D (t, θ)) ?_
      · rwa [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
      intro θ _
      have hB : 0 ≤ 2 * (K / T) * ε + K / T ^ 2 * Mv := by positivity
      have hat : a < t := by linarith [ht.1]
      have hζe : (fun q : ℝ × ℝ => ζ q * κ2 q.1) =ᶠ[𝓝 (t, θ)] fun q => κ2 q.1 :=
        (continuousAt_fst.eventually (lt_mem_nhds ht.1)).mono fun q hq => by
          change ζ q * κ2 q.1 = κ2 q.1
          rw [show ζ q = 1 from hζ1 q.1 q.2 (le_of_lt hq), one_mul]
      have f1 : fderiv ℝ (fun q : ℝ × ℝ => ζ q * κ2 q.1) (t, θ) (1, 0) = deriv κ2 t := by
        have := (((hκ2c.differentiable (by norm_num) t).hasDerivAt).hasFDerivAt.comp (t, θ)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, θ)))).fderiv
        rw [hζe.fderiv_eq]
        refine (congrArg (fun L => L ((1 : ℝ), (0 : ℝ))) this).trans ?_
        simp
      have f2 : fderiv ℝ (fun q : ℝ × ℝ => ζ q * κ2 q.1) (t, θ) (0, 1) = 0 := by
        have := (((hκ2c.differentiable (by norm_num) t).hasDerivAt).hasFDerivAt.comp (t, θ)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, θ)))).fderiv
        rw [hζe.fderiv_eq]
        refine (congrArg (fun L => L ((0 : ℝ), (1 : ℝ))) this).trans ?_
        simp
      have hcross : deriv κ2 t * crossRadial a u v' (t, θ) = 0 := by
        rcases lt_or_ge t (2 * T + 1) with h | h
        · rw [(heightCutoff_eventually_one one_pos h).deriv_eq, deriv_const, zero_mul]
        · have hv0 : v' =ᶠ[𝓝 (t, θ)] fun _ => 0 :=
            (continuousAt_fst.eventually (heightCutoff_eventually_zero (S := T) hT0 (by linarith : T + T < t))).mono
              fun q hq => by
                change κ q.1 * v q = 0
                rw [show κ q.1 = 0 from hq, zero_mul]
          have hl : (fun s => v' (s, θ)) =ᶠ[𝓝 t] fun _ => 0 := (line_t (t, θ)).continuousAt.eventually hv0
          have hr : radialD a v' (t, θ) = 0 := by
            refine ((hl.filter_mono nhdsWithin_le_nhds).derivWithin_eq hl.self_of_nhds).trans ?_
            simp
          simp [crossRadial, hr, hv0.self_of_nhds]
      have hDe : D (t, θ) = ρ t * (κ2 t * (u (t, θ) * (2 * deriv κ t * radialD a v (t, θ) + deriv (deriv κ) t * v (t, θ)))) := by
        simp only [hD]
        rw [f1, f2, hcross, hζ1 t θ ht.1.le]
        simp only [g', hg (t, θ) ht.1.le, hb t ht.1.le]
        ring
      have hsrc : |2 * deriv κ t * radialD a v (t, θ) + deriv (deriv κ) t * v (t, θ)| ≤
          2 * (K / T) * ε + K / T ^ 2 * Mv := by
        rcases lt_or_ge t T with h | h
        · rw [low1 h, low2 h]
          simpa using hB
        · have k1 : |deriv κ t| ≤ K / T := by
            rw [hκ, heightCutoff_deriv, abs_neg, abs_div, abs_of_pos hT0]
            exact div_le_div_of_nonneg_right (hK1 _) hT0.le
          have k2 : |deriv (deriv κ) t| ≤ K / T ^ 2 := by
            rw [hκ, heightCutoff_deriv2, abs_neg, abs_div, abs_of_pos (by positivity : 0 < T ^ 2)]
            exact div_le_div_of_nonneg_right (hK2 _) (by positivity)
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_two]
            exact mul_le_mul (mul_le_mul_of_nonneg_left k1 (by norm_num)) (hεT (t, θ) h) (abs_nonneg _) (by positivity)
          · rw [abs_mul]
            exact mul_le_mul k2 (hv (t, θ) ht.1.le) (abs_nonneg _) (by positivity)
      rw [hDe, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul (u (t, θ)), mul_assoc Cρ Mu]
      refine mul_le_mul (hCρ t ht.1.le) ?_ (by positivity) hC0
      refine (mul_le_of_le_one_left (by positivity) (heightCutoff_abs_le _ _ t)).trans ?_
      exact mul_le_mul (hu (t, θ) ht.1.le) hsrc (abs_nonneg _) hMu
    have htail := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [← hfirst, eq_neg_of_add_eq_zero_left hG', abs_neg]
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- the limit
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _))
  let A := Cρ * Mu * (2 * Real.pi) * 5 * K
  have hA : 0 ≤ A := by positivity
  let ε := η / (2 * (2 * A + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨T0, hT0⟩ := hvt ε hε
  let T := max (max T0 (T1 + 1)) (max (1 + |T1|) (2 * (A * Mv + 1) / η))
  have t1 : T0 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have t2 : T1 + 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have t3 : 1 + |T1| ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have t4 : 2 * (A * Mv + 1) / η ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hTp : 0 < T := by linarith [abs_nonneg T1]
  have h := main ε hε T t2 (by linarith [abs_nonneg T1]) (by linarith [neg_abs_le T1]) fun p hp => hT0 p (t1.trans hp)
  refine h.trans ?_
  have e : Cρ * Mu * (2 * (K / T) * ε + K / T ^ 2 * Mv) * (2 * Real.pi) * (5 * T) = 2 * A * ε + A * Mv / T := by
    simp only [A]
    field_simp
  rw [e, zero_add]
  have h1 : 2 * A * ε ≤ η / 2 := by
    have : (2 * A + 1) * ε = η / 2 := by
      simp only [ε]
      field_simp
    linarith
  have h2 : A * Mv / T ≤ η / 2 := by
    rw [div_le_iff₀ hη] at t4
    rw [div_le_iff₀ hTp]
    linarith
  linarith


end Steklov.Realization.Analytic
