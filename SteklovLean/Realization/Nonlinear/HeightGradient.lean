module

public import SteklovLean.Realization.Analytic.SheetHeightNorm
public import SteklovLean.Realization.Analytic.SheetLiftTraces
public import SteklovLean.Realization.Analytic.SheetMiddleLaplacian
public import SteklovLean.Realization.Nonlinear.HeightFunctions

@[expose] public section

/-! **lem:nonlinear, first assertion: the height norm bounds the first derivatives.** On a neck they are at most `‖u‖`. On a sheet they are at most `4 ‖u‖ / r` at distance `r ≤ κ` from a centre (there the norm is taken in logarithmic polar coordinates), and at most `4 ‖u‖` elsewhere. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck Analytic.Holder
open Set Filter Metric
open SteklovLean.Realization.Finite
set_option autoImplicit false
local instance localInstance_7ffbfd90_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **A neck height has a derivative, and its functions are at most the norm.** -/
theorem heightJet_gradient {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) {p : ℝ × ℝ} (hp : |p.1| < S) :
    HasFDerivAt (heightJet hS U 0) (realCoordinateDifferential (heightJet hS U 1 p) (heightJet hS U 2 p)) p ∧ ∀ m, |heightJet hS U m p| ≤ ‖U‖ := by
  refine ⟨?_, fun m => (heightJet_HB hS U m univ).bound p (mem_univ p)⟩
  have hO : IsOpen {q : ℝ × ℝ | |q.1| < S} := isOpen_lt (by fun_prop) continuous_const
  have hu := heightJet_isJet hS U
  have n1 {p : ℝ × ℝ} (hp : p ∈ {q : ℝ × ℝ | |q.1| < S}) : {t : ℝ | (t, p.2) ∈ {q : ℝ × ℝ | |q.1| < S}} ∈ 𝓝 p.1 := (hO.preimage (by fun_prop : Continuous fun t : ℝ => (t, p.2))).mem_nhds hp
  have n2 {p : ℝ × ℝ} (hp : p ∈ {q : ℝ × ℝ | |q.1| < S}) : {t : ℝ | (p.1, t) ∈ {q : ℝ × ℝ | |q.1| < S}} ∈ 𝓝 p.2 := (hO.preimage (by fun_prop : Continuous fun t : ℝ => (p.1, t))).mem_nhds hp
  exact (hasStrictFDerivAt_of_continuous_coordinate_partials hO (heightJet_continuous hS U 1).continuousOn (heightJet_continuous hS U 2).continuousOn (fun p hp => (hu.d1 p hp).hasDerivAt (n1 hp)) (fun p hp => (hu.d2 p hp).hasDerivAt (n2 hp)) hp).hasFDerivAt

theorem differential_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (v : ℝ × ℝ) : |realCoordinateDifferential x y v| ≤ 2 * M * ‖v‖ := by
  have hM := (abs_nonneg x).trans hx
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  rw [realCoordinateDifferential_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul hx h1 (abs_nonneg _) hM, mul_le_mul hy h2 (abs_nonneg _) hM]

/-- The differential of the logarithmic polar coordinates, with its inverse. -/
def polarEquiv (r C s : ℝ) (hr : r ≠ 0) (h : C ^ 2 + s ^ 2 = 1) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((realCoordinateDifferential (-(r * C)) (-(r * s))).prod (realCoordinateDifferential (-(r * s)) (r * C)))
    ((realCoordinateDifferential (-(C / r)) (-(s / r))).prod (realCoordinateDifferential (-(s / r)) (C / r)))
    (fun v => by
      ext <;> simp only [ContinuousLinearMap.prod_apply, realCoordinateDifferential_apply] <;> field_simp
      · linear_combination v.1 * h
      · linear_combination v.2 * h)
    (fun v => by
      ext <;> simp only [ContinuousLinearMap.prod_apply, realCoordinateDifferential_apply] <;> field_simp
      · linear_combination v.1 * h
      · linear_combination v.2 * h)

theorem centrePolar_strict (a c : ℝ) (w : ℝ × ℝ) : HasStrictFDerivAt (centrePolar a c)
    (polarEquiv (Real.exp (-w.1)) (Real.cos w.2) (Real.sin w.2) (Real.exp_pos _).ne' (Real.cos_sq_add_sin_sq _) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) w := by
  have e : HasStrictFDerivAt (fun z : ℝ × ℝ => Real.exp (-z.1)) (Real.exp (-w.1) • -ContinuousLinearMap.fst ℝ ℝ ℝ) w := (hasStrictFDerivAt_fst.neg).exp
  have k1 : HasStrictFDerivAt (fun z : ℝ × ℝ => Real.cos z.2) (-Real.sin w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) w := hasStrictFDerivAt_snd.cos
  have k2 : HasStrictFDerivAt (fun z : ℝ × ℝ => Real.sin z.2) (Real.cos w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) w := hasStrictFDerivAt_snd.sin
  refine (((e.mul k1).const_add a).prodMk ((e.mul k2).const_add c)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · change _ = realCoordinateDifferential _ _ v
    simp [realCoordinateDifferential_apply]; ring
  · change _ = realCoordinateDifferential _ _ v
    simp [realCoordinateDifferential_apply]; ring

/-- **Near a hole**, in logarithmic polar coordinates. -/
theorem gradient_near {α : ℝ≥0} {a τ c h κ M : ℝ} {u : ℝ × ℝ → ℝ} (hτ : a ≤ τ) (hb : PatchC2Bound α {z | a ≤ (centrePolar τ c z).1 ∧ h ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ} (fun z => u (centrePolar τ c z)) M)
    {w : ℝ × ℝ} (h1 : a ≤ (centrePolar τ c w).1) (h2 : h < Real.exp (-w.1)) (h3 : Real.exp (-w.1) ≤ κ) {L : ℝ × ℝ →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {q | a ≤ q.1} (centrePolar τ c w)) (v : ℝ × ℝ) :
    |L v| ≤ 4 * M / Real.exp (-w.1) * ‖v‖ := by
  obtain ⟨G, ⟨g0, g1, -, -⟩, gb, -⟩ := hb
  set r := Real.exp (-w.1) with hr
  have r0 : 0 < r := Real.exp_pos _
  have κ0 : 0 < κ := r0.trans_le h3
  set D : Set (ℝ × ℝ) := {z | a ≤ (centrePolar τ c z).1 ∧ h ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ} with hD
  have wD : w ∈ D := ⟨h1, h2.le, h3⟩
  let K : Set (ℝ × ℝ) := {q | a ≤ q.1 ∧ (q.1 - τ) ^ 2 + (q.2 - c) ^ 2 ≤ κ ^ 2}
  have rad (z : ℝ × ℝ) : ((centrePolar τ c z).1 - τ) ^ 2 + ((centrePolar τ c z).2 - c) ^ 2 = Real.exp (-z.1) ^ 2 := by
    simp only [centrePolar, add_sub_cancel_left]
    linear_combination Real.exp (-z.1) ^ 2 * Real.cos_sq_add_sin_sq z.2
  have cK : Convex ℝ K := by
    rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ s t hs ht hst
    have e1 : (s • x + t • y).1 = s * x.1 + t * y.1 := rfl
    have e2 : (s • x + t • y).2 = s * x.2 + t * y.2 := rfl
    obtain rfl : s = 1 - t := by linarith
    refine ⟨?_, ?_⟩
    · rw [e1]; nlinarith
    · rw [e1, e2]
      nlinarith [mul_nonneg (mul_nonneg hs ht) (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2))), mul_le_mul_of_nonneg_left x2 hs, mul_le_mul_of_nonneg_left y2 ht]
  have iK : (interior K).Nonempty := by
    refine ⟨(τ + κ / 2, c), mem_interior.mpr ⟨{q | a < q.1 ∧ (q.1 - τ) ^ 2 + (q.2 - c) ^ 2 < κ ^ 2}, fun q hq => ⟨hq.1.le, hq.2.le⟩,
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (f := fun q : ℝ × ℝ => (q.1 - τ) ^ 2 + (q.2 - c) ^ 2) (by fun_prop) continuous_const), ?_, ?_⟩⟩
    · change a < τ + κ / 2; linarith
    · change (τ + κ / 2 - τ) ^ 2 + (c - c) ^ 2 < κ ^ 2; nlinarith
  have pK : centrePolar τ c w ∈ K := ⟨h1, by rw [rad]; exact pow_le_pow_left₀ r0.le h3 2⟩
  have hs := centrePolar_strict τ c w
  let g := hs.localInverse (centrePolar τ c) _ w
  have gw : g (centrePolar τ c w) = w := hs.localInverse_apply_image
  have gd : HasStrictFDerivAt g _ (centrePolar τ c w) := hs.to_localInverse
  have ev1 : ∀ᶠ q in 𝓝 (centrePolar τ c w), centrePolar τ c (g q) = q := hs.eventually_right_inverse
  have ev2 : ∀ᶠ q in 𝓝 (centrePolar τ c w), h < Real.exp (-(g q).1) := by
    have cg : ContinuousAt (fun q => Real.exp (-(g q).1)) (centrePolar τ c w) := (Real.continuous_exp.comp (continuous_fst.neg)).continuousAt.comp gd.continuousAt
    refine cg.eventually_const_lt ?_
    change h < Real.exp (-(g (centrePolar τ c w)).1)
    rw [gw]; exact h2
  have uK : UniqueDiffWithinAt ℝ (K ∩ {q | centrePolar τ c (g q) = q ∧ h < Real.exp (-(g q).1)}) (centrePolar τ c w) :=
    (uniqueDiffWithinAt_convex cK iK (subset_closure pK)).inter (ev1.and ev2)
  have uD : UniqueDiffWithinAt ℝ D w := by
    have := gd.hasFDerivAt.hasFDerivWithinAt.uniqueDiffWithinAt uK (ContinuousLinearEquiv.surjective _).denseRange
    rw [gw] at this
    refine this.mono ?_
    rintro _ ⟨q, ⟨⟨q1, q2⟩, q3, q4⟩, rfl⟩
    refine ⟨by rw [q3]; exact q1, q4.le, ?_⟩
    rw [← q3, rad] at q2
    exact le_of_sq_le_sq q2 κ0.le
  have d1 : HasFDerivWithinAt (fun z => u (centrePolar τ c z)) (L.comp _) D w := hL.comp w hs.hasFDerivAt.hasFDerivWithinAt fun z hz => hz.1
  have d2 : HasFDerivWithinAt (fun z => u (centrePolar τ c z)) (realCoordinateDifferential (G 1 w) (G 2 w)) D w := (g1 w wD).congr (fun z hz => (g0 z hz).symm) (g0 w wD).symm
  have key := uD.eq d1 d2
  set e := polarEquiv r (Real.cos w.2) (Real.sin w.2) r0.ne' (Real.cos_sq_add_sin_sq _)
  have : L v = realCoordinateDifferential (G 1 w) (G 2 w) (e.symm v) := by
    rw [← key]; change _ = L (e (e.symm v)); rw [e.apply_symm_apply]
  rw [this]
  refine (differential_le (gb w wD 1) (gb w wD 2) _).trans ?_
  have M0 : 0 ≤ M := (abs_nonneg _).trans (gb w wD 1)
  have hv : ‖e.symm v‖ ≤ 2 / r * ‖v‖ := by
    have b1 : |Real.cos w.2 / r| ≤ 1 / r := by rw [abs_div, abs_of_pos r0]; gcongr; exact Real.abs_cos_le_one _
    have b2 : |Real.sin w.2 / r| ≤ 1 / r := by rw [abs_div, abs_of_pos r0]; gcongr; exact Real.abs_sin_le_one _
    have e1 := differential_le (x := -(Real.cos w.2 / r)) (y := -(Real.sin w.2 / r)) (M := 1 / r) (by rwa [abs_neg]) (by rwa [abs_neg]) v
    have e2 := differential_le (x := -(Real.sin w.2 / r)) (y := Real.cos w.2 / r) (M := 1 / r) (by rwa [abs_neg]) b1 v
    rw [show 2 * (1 / r) = 2 / r by ring] at e1 e2
    exact max_le e1 e2
  calc 2 * M * ‖e.symm v‖ ≤ 2 * M * (2 / r * ‖v‖) := by gcongr
    _ = _ := by ring

/-- **The height norm bounds the derivative on a sheet with holes**: `4 M / r` at distance `r ≤ κ` from a centre, `4 M` elsewhere. -/
theorem sheet_gradient {ι : Type*} [Finite ι] {α : ℝ≥0} {δ a S M : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ} (hb : SheetHeightBound α δ a τ c Sh κ S u M) (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    (hτ : ∀ j, a ≤ τ j) (hS : a < S) (S0 : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hSh : ∀ j, 0 < Sh j) {p : ℝ × ℝ} (hp : a ≤ p.1) (hh : ∀ j, Sh j < holeDist (τ j) (c j) p)
    {L : ℝ × ℝ →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {q | a ≤ q.1} p) :
    (∃ j, holeDist (τ j) (c j) p ≤ κ j ∧ ∀ v, |L v| ≤ 4 * M / holeDist (τ j) (c j) p * ‖v‖) ∨ ∀ v, |L v| ≤ 4 * M * ‖v‖ := by
  by_cases hj : ∃ j, holeDist (τ j) (c j) p ≤ κ j
  · obtain ⟨j, hj⟩ := hj
    refine .inl ⟨j, hj, fun v => ?_⟩
    obtain ⟨n, -, hn⟩ := exists_centre_image (τ j) (c j) p
    set z : ℝ × ℝ := (p.1 - τ j, p.2 - (c j + n * (2 * Real.pi))) with hz
    have hn' : holeDist (τ j) (c j) p = √(z.1 ^ 2 + z.2 ^ 2) := hn
    have hpos : 0 < √(z.1 ^ 2 + z.2 ^ 2) := by rw [← hn']; exact (hSh j).trans (hh j)
    have q1 : centrePolar (τ j) (c j + n * (2 * Real.pi)) (logPolar z) = p := by rw [centrePolar_logPolar _ _ hpos]; simp [hz]
    have q2 : Real.exp (-(logPolar z).1) = holeDist (τ j) (c j) p := by rw [exp_logPolar hpos, hn']
    have per (t θ : ℝ) : u (t, θ + n * (2 * Real.pi)) = u (t, θ) := Function.Periodic.int_mul (f := fun θ => u (t, θ)) (hper t) n θ
    have hb' : PatchC2Bound α {z | a ≤ (centrePolar (τ j) (c j + n * (2 * Real.pi)) z).1 ∧ Sh j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ j}
        (fun z => u (centrePolar (τ j) (c j + n * (2 * Real.pi)) z)) M := by
      refine PatchC2Bound.congr (hb.1 j) fun z _ => ?_
      have := per (τ j + Real.exp (-z.1) * Real.cos z.2) (c j + Real.exp (-z.1) * Real.sin z.2)
      rw [add_right_comm] at this
      first | exact this | exact this.symm
    have := gradient_near (hτ j) hb' (w := logPolar z) (by rw [q1]; exact hp) (by rw [q2]; exact hh j) (by rw [q2]; exact hj) (L := L) (by rw [q1]; exact hL) v
    rwa [q2] at this
  push Not at hj
  refine .inr fun v => ?_
  rcases le_total p.1 S with pS | pS
  · obtain ⟨G, ⟨g0, g1, -, -⟩, gb, -⟩ := hb.2.1
    have pD : p ∈ {p | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ j ≤ holeDist (τ j) (c j) p} := ⟨hp, pS, fun j => (hj j).le⟩
    have M0 : 0 ≤ M := (abs_nonneg _).trans (gb p pD 1)
    have ev : ∀ᶠ q in 𝓝 p, ∀ j, κ j ≤ holeDist (τ j) (c j) q := by
      refine eventually_all.mpr fun j => ?_
      filter_upwards [(continuous_holeDist (τ j) (c j)).continuousAt.eventually_const_lt (hj j)] with q hq using le_of_lt hq
    have uS : UniqueDiffWithinAt ℝ ((Icc a S ×ˢ (univ : Set ℝ)) ∩ {q | ∀ j, κ j ≤ holeDist (τ j) (c j) q}) p :=
      (((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ) p ⟨⟨hp, pS⟩, mem_univ _⟩).inter ev
    have uD := uS.mono (t := {p | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ j ≤ holeDist (τ j) (c j) p}) fun q hq => ⟨hq.1.1.1, hq.1.1.2, hq.2⟩
    rw [uD.eq (hL.mono fun q hq => hq.1) ((g1 p pD).congr (fun z hz => (g0 z hz).symm) (g0 p pD).symm)]
    refine (differential_le (gb p pD 1) (gb p pD 2) v).trans ?_
    nlinarith [mul_nonneg M0 (norm_nonneg v)]
  · obtain ⟨l, w, -, hw, G, ⟨g0, g1, -, -⟩, gb, -⟩ := hb.2.2
    have pD : p ∈ {p : ℝ × ℝ | S ≤ p.1} := pS
    have M0 : 0 ≤ M := (abs_nonneg _).trans (gb p pD 1)
    have uD : UniqueDiffWithinAt ℝ {p : ℝ × ℝ | S ≤ p.1} p :=
      (((uniqueDiffOn_Ici S).prod uniqueDiffOn_univ) p ⟨pS, mem_univ _⟩).mono fun q hq => hq.1
    have de : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (-δ * q.1)) (Real.exp (-δ * p.1) • -δ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := (hasFDerivAt_fst.const_mul (-δ)).exp
    have dw : HasFDerivWithinAt w (realCoordinateDifferential (G 1 p) (G 2 p)) {p : ℝ × ℝ | S ≤ p.1} p := (g1 p pD).congr (fun z hz => (g0 z hz).symm) (g0 p pD).symm
    have du := ((de.hasFDerivWithinAt.mul dw).const_add l).congr (fun q hq => hw q hq) (hw p pS)
    rw [uD.eq (hL.mono fun q (hq : S ≤ q.1) => hS.le.trans hq) du]
    have ex : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have e0 := Real.exp_pos (-δ * p.1)
    have wM : |w p| ≤ M := by rw [← g0 p pD]; exact gb p pD 0
    have b1 := differential_le (gb p pD 1) (gb p pD 2) v
    have b2 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have eq : (Real.exp (-δ * p.1) • realCoordinateDifferential (G 1 p) (G 2 p) + w p • Real.exp (-δ * p.1) • -δ • ContinuousLinearMap.fst ℝ ℝ ℝ) v =
        Real.exp (-δ * p.1) * (realCoordinateDifferential (G 1 p) (G 2 p) v - w p * δ * v.1) := by simp; ring
    rw [eq, abs_mul, abs_of_pos e0]
    have b3 : |w p * δ * v.1| ≤ M * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hδ]
      calc _ ≤ M * 1 * ‖v‖ := by gcongr
        _ = _ := by ring
    have b4 : |realCoordinateDifferential (G 1 p) (G 2 p) v - w p * δ * v.1| ≤ 4 * M * ‖v‖ := by
      refine (abs_sub _ _).trans ?_
      nlinarith [mul_nonneg M0 (norm_nonneg v)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ex).trans b4


end Steklov.Realization.Nonlinear
