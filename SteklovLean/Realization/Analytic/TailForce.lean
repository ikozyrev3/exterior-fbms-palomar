module

public import SteklovLean.Realization.Analytic.NeckPiece
public import SteklovLean.Realization.Analytic.OuterFormula

@[expose] public section

/-! **lem:continuity: the tails of the bridges.** The construction chooses the tail of every bridge point by point, as the solution of the equation for the radius. Near any point of the ring the tail is one
smooth function of the numbers `(a, k, b, c)`, of the parameters of the middle graph and of the point. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail Jets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The local solution of an equation in one real unknown. -/
theorem exists_real_solution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {H : P × ℝ → ℝ} {p₀ : P} {w₀ : ℝ} (hH : ContDiffAt ℝ ∞ H (p₀, w₀)) (hd : deriv (fun w => H (p₀, w)) w₀ ≠ 0) :
    ∃ g : P × ℝ → ℝ, ContDiffAt ℝ ∞ g (p₀, H (p₀, w₀)) ∧ g (p₀, H (p₀, w₀)) = w₀ ∧ ∀ᶠ y : P × ℝ in 𝓝 (p₀, H (p₀, w₀)), H (y.1, g y) = y.2 := by
  have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let D := fderiv ℝ H (p₀, w₀)
  have dH : HasFDerivAt H D (p₀, w₀) := (hH.differentiableAt n0).hasFDerivAt
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd)
  have d1 : HasFDerivAt (fun w => H (p₀, w)) (D.comp (ContinuousLinearMap.inr ℝ P ℝ)) w₀ := dH.comp w₀ (hasFDerivAt_prodMk_right p₀ w₀)
  have eA : D.comp (ContinuousLinearMap.inr ℝ P ℝ) = A := by
    refine d1.unique ?_
    have h := d1.differentiableAt.hasDerivAt.hasFDerivAt
    convert h using 1
    ext
    simp [A]
  let f : P × ℝ → P × ℝ := fun y => (y.1, H y)
  let E : (P × ℝ) ≃L[ℝ] (P × ℝ) := (ContinuousLinearEquiv.refl ℝ P).skewProd A (D.comp (ContinuousLinearMap.inl ℝ P ℝ))
  have hE : (E : P × ℝ →L[ℝ] P × ℝ) = (ContinuousLinearMap.fst ℝ P ℝ).prod D := by
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    change A v.2 + D (v.1, 0) = D v
    have e2 : A v.2 = D (0, v.2) := (congrArg (fun L : ℝ →L[ℝ] ℝ => L v.2) eA).symm
    rw [e2, ← map_add]
    simp
  have cf : ContDiffAt ℝ ∞ f (p₀, w₀) := contDiffAt_fst.prodMk hH
  have df : HasFDerivAt f (E : P × ℝ →L[ℝ] P × ℝ) (p₀, w₀) := by rw [hE]; exact hasFDerivAt_fst.prodMk dH
  let g := cf.localInverse df n0
  refine ⟨fun y => (g y).2, (cf.to_localInverse df n0).snd, congrArg Prod.snd (cf.localInverse_apply_image df n0), ?_⟩
  filter_upwards [(cf.hasStrictFDerivAt' df n0).eventually_right_inverse] with y hy
  have hy : f (g y) = y := hy
  have h1 : (g y).1 = y.1 := by have := congrArg Prod.fst hy; exact this
  have h2 : H (g y) = y.2 := by have := congrArg Prod.snd hy; exact this
  rw [← h1]
  exact h2

theorem contDiffAt_arg {x : ℂ} (h : x ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg x := by
  have e : Complex.arg = fun z => Complex.imCLM (Complex.log z) := by
    funext z
    exact (Complex.log_im z).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp x ((Complex.contDiffAt_log h).restrict_scalars ℝ)

/-- A smooth angle near a point off the centre, which is the argument on the right half plane. -/
theorem exists_local_angle {x₀ : ℂ} (h : x₀ ≠ 0) : ∃ θ : ℂ → ℝ, ContDiffAt ℝ ∞ θ x₀ ∧ θ x₀ = x₀.arg ∧ (∀ᶠ x in 𝓝 x₀, (θ x : Real.Angle) = x.arg) ∧ (0 ≤ x₀.re → θ = Complex.arg) := by
  by_cases hs : x₀ ∈ Complex.slitPlane
  · exact ⟨Complex.arg, contDiffAt_arg hs, rfl, Eventually.of_forall fun x => rfl, fun _ => rfl⟩
  have ns : ¬ 0 ≤ x₀.re := fun h0 => hs <| by
    rw [Complex.mem_slitPlane_iff]
    by_contra n
    push Not at n
    exact h (Complex.ext (le_antisymm n.1 h0) n.2)
  have arg0 : x₀.arg = Real.pi := by
    rw [Complex.mem_slitPlane_iff_arg] at hs
    by_contra n
    exact hs ⟨n, h⟩
  have hm : -x₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.neg_re]
    linarith [not_le.mp ns]
  refine ⟨fun x => (-x).arg + Real.pi, ((contDiffAt_arg hm).comp x₀ contDiffAt_id.neg).add contDiffAt_const, ?_, ?_, fun h0 => absurd h0 ns⟩
  · have : (-x₀).arg = 0 := by
      have e := Complex.arg_eq_pi_iff.mp arg0
      exact Complex.arg_eq_zero_iff.mpr ⟨by rw [Complex.neg_re]; linarith [e.1], by rw [Complex.neg_im, e.2, neg_zero]⟩
    simp only
    rw [this, arg0, zero_add]
  · filter_upwards [isOpen_ne.mem_nhds h] with x hx
    rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle hx, add_assoc, ← Real.Angle.coe_add, ← two_mul, Real.Angle.coe_two_pi, add_zero]

/-- The radius of the bridge as a function of the numbers `(a, k, b, c)`, the angle and `σ`. -/
def tailRadius (half : Bool) (χ : ℝ → ℝ) (y : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ) : ℝ := neckRadius half χ y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (y.2, y.1.2)

theorem tailRadius_contDiff {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (half : Bool) : ContDiff ℝ ∞ (tailRadius half χ) := by
  have hW := force_W_smooth hc
  unfold tailRadius neckRadius forceHeight forceAngle
  cases half <;>
    simp only [rawRadius, ite_true, Bool.false_eq_true, ite_false, articleFullBridgeRadialCoefficient, articleHalfBridgeRawHorizontalRadius, articleBridgeSphereCorrection, articleBridgeHalfA,
      articleBridgeHalfE, ← Real.Angle.coe_nsmul, Real.Angle.cos_coe, Real.tanh_eq_sinh_div_cosh, nsmul_eq_mul] <;>
    fun_prop (disch := exact fun x => (Real.cosh_pos _).ne')

/-- The coefficient of the normal in the bridge. -/
def normalPart (half : Bool) (χ : ℝ → ℝ) (y : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  (if half then y.1.1.1 ^ 2 * (articleBridgeSphereCorrection y.2 y.1.2 + 1 / 4 * y.1.1.2.1 * Real.tanh y.2 * Real.cos (2 * y.1.2)) else 1 / 4 * y.1.1.2.1 * y.1.1.1 ^ 2 * Real.tanh y.2 * Real.cos (2 * y.1.2)) +
    forceHeight χ y.1.1.1 y.1.1.2.2.1 y.1.1.2.2.2 y.2 y.1.2

theorem normalPart_contDiff {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (half : Bool) : ContDiff ℝ ∞ (normalPart half χ) := by
  have hW := force_W_smooth hc
  unfold normalPart forceHeight forceAngle
  cases half <;>
    simp only [ite_true, Bool.false_eq_true, ite_false, articleBridgeSphereCorrection, articleBridgeHalfA, articleBridgeHalfE, Real.tanh_eq_sinh_div_cosh] <;>
    fun_prop (disch := exact fun x => (Real.cosh_pos _).ne')

/-- The height of the bridge. -/
theorem preBridge_height (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ × ℝ → ℝ) (σ φ : ℝ) :
    preBridge half χ a k b c B (σ, φ) 2 = a * σ + B (a * Real.cosh σ * Real.cos φ, a * Real.cosh σ * Real.sin φ) + normalPart half χ (((a, k, b, c), φ), σ) * Real.tanh σ := by
  have e : Real.Angle.cos (2 • (φ : Real.Angle)) = Real.cos (2 * φ) := by rw [← Real.Angle.coe_nsmul, Real.Angle.cos_coe, nsmul_eq_mul]; norm_num
  cases half <;> simp [preBridge, rawPoint, forceVector, normalPart, articleHalfBridgeRaw, articleFullBridgeMap, e] <;> ring

/-- **The tail of a bridge is locally one smooth function** of the parameters `q` of the middle graph, the numbers of the bridge and the point. The bridge tail `F` may be chosen separately
for all values of the parameters. -/
theorem exists_tail_function {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : WithTop ℕ∞} (hm' : m ≤ ∞) (half : Bool) {sign R ρ : ℝ} (hsg : |sign| = 1) (hR : 0 < R) {𝔅 : Q × ℝ × ℝ → ℝ} {q₀ : Q} {a k b c : ℝ} {x₀ : ℂ}
    (ha : 0 < a) (hk : a * (14 + 3 * |k| / 4) ≤ 1 / 4) (hb : |b| + |c| ≤ 1 / 24) (haR : a * (Real.cosh 1 + 1) ≤ R) (hx : x₀ ∈ matchingRing half R)
    (hρ : ‖x₀‖ + (a ^ 2 * (10 + |k| / 4) + 2 * a * (|b| + |c|)) < ρ) (h𝔅 : ∀ u : ℝ × ℝ, ‖u‖ ≤ ρ → ContDiffAt ℝ m 𝔅 (q₀, u)) :
    ∃ T : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ℝ, ContDiffAt ℝ m T ((q₀, a, k, b, c), x₀) ∧ ∀ᶠ y in 𝓝 ((q₀, a, k, b, c), x₀), ∀ (B : ℝ × ℝ → ℝ) (F : ℂ → ℝ), y.2 ∈ matchingRing half R →
      (∀ u : ℝ × ℝ, ‖u‖ ≤ ρ → B u = 𝔅 (y.1.1, u)) → IsBridgeTail half χ R y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 sign B F → F y.2 = T y := by
  have ring {x : ℂ} (hx : x ∈ matchingRing half R) : R ≤ ‖x‖ ∧ (half = true → 0 ≤ x.re) := by
    cases half
    · exact ⟨hx.1, fun h => by cases h⟩
    · exact ⟨hx.1.1, fun _ => hx.2⟩
  obtain ⟨r0, re0⟩ := ring hx
  have x0 : x₀ ≠ 0 := norm_pos_iff.mp (hR.trans_le r0)
  obtain ⟨θ, cθ, eθ, aθ, sθ⟩ := exists_local_angle x0
  have hφ : half = true → |x₀.arg| ≤ Real.pi / 2 := fun h => Complex.abs_arg_le_pi_div_two_iff.mpr (re0 h)
  obtain ⟨σ₀, s1, s2, s3, -, -⟩ := forced_inverse hc he hs hn hm ha hk hb hφ (haR.trans r0) hsg
  let n₀ : ℝ × ℝ × ℝ × ℝ := (a, k, b, c)
  have e0 : tailRadius half χ ((n₀, x₀.arg), σ₀) = ‖x₀‖ := s2
  obtain ⟨g, cg, eg, sol⟩ := exists_real_solution (H := tailRadius half χ) (p₀ := (n₀, x₀.arg)) (w₀ := σ₀) (tailRadius_contDiff hc half).contDiffAt
    (forced_deriv_ne hc he hs hn hm ha hk hb hφ hsg s1)
  rw [e0] at cg eg sol
  let y₀ : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ := ((q₀, n₀), x₀)
  let pre : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ := fun y => ((y.1.2, θ y.2), ‖y.2‖)
  have cθ' : ContDiffAt ℝ ∞ (fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => θ y.2) y₀ := ContDiffAt.comp y₀ (g := θ) (f := fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => y.2) cθ contDiffAt_snd
  have cn : ContDiffAt ℝ ∞ (fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => ‖y.2‖) y₀ := ContDiffAt.norm ℝ contDiffAt_snd x0
  have cpre : ContDiffAt ℝ ∞ pre y₀ := (contDiffAt_fst.snd.prodMk cθ').prodMk cn
  have epre : pre y₀ = ((n₀, x₀.arg), ‖x₀‖) := by simp only [pre, y₀, eθ]
  let s : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ℝ := fun y => g (pre y)
  have cs : ContDiffAt ℝ ∞ s y₀ := ContDiffAt.comp y₀ (g := g) (f := pre) (by rw [epre]; exact cg) cpre
  have es : s y₀ = σ₀ := by simp only [s, epre, eg]
  let u : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ℝ × ℝ := fun y => (y.1.2.1 * Real.cosh (s y) * Real.cos (θ y.2), y.1.2.1 * Real.cosh (s y) * Real.sin (θ y.2))
  have ca : ContDiffAt ℝ ∞ (fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => y.1.2.1) y₀ := contDiffAt_fst.snd.fst
  have cch := ca.mul (Real.contDiff_cosh.contDiffAt.comp y₀ cs)
  have cu : ContDiffAt ℝ ∞ u y₀ := (cch.mul (Real.contDiff_cos.contDiffAt.comp y₀ cθ')).prodMk (cch.mul (Real.contDiff_sin.contDiffAt.comp y₀ cθ'))
  have small : ‖u y₀‖ < ρ := by
    have h1 : a * Real.cosh σ₀ < ρ := by linarith [(abs_le.mp s3).1]
    have h2 : 0 < a * Real.cosh σ₀ := mul_pos ha (Real.cosh_pos _)
    have b1 (t : ℝ) (ht : |t| ≤ 1) : ‖a * Real.cosh σ₀ * t‖ < ρ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2]
      nlinarith [abs_nonneg t]
    change ‖((a * Real.cosh (s y₀) * Real.cos (θ x₀), a * Real.cosh (s y₀) * Real.sin (θ x₀)) : ℝ × ℝ)‖ < ρ
    rw [es, Prod.norm_def]
    exact max_lt (b1 _ (Real.abs_cos_le_one _)) (b1 _ (Real.abs_sin_le_one _))
  let v : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ → ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ := fun y => ((y.1.2, θ y.2), s y)
  have cv : ContDiffAt ℝ ∞ v y₀ := (contDiffAt_fst.snd.prodMk cθ').prodMk cs
  have cN : ContDiffAt ℝ ∞ (fun y => normalPart half χ (v y)) y₀ := (normalPart_contDiff hc half).contDiffAt.comp y₀ cv
  have cth : ContDiffAt ℝ ∞ (fun y => Real.tanh (s y)) y₀ := contDiff_tanh'.contDiffAt.comp y₀ cs
  have cB : ContDiffAt ℝ m (fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => 𝔅 (y.1.1, u y)) y₀ :=
    ContDiffAt.comp y₀ (g := 𝔅) (f := fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => (y.1.1, u y)) (h𝔅 _ small.le) (contDiffAt_fst.fst.prodMk (cu.of_le hm'))
  refine ⟨fun y => y.1.2.1 * s y + 𝔅 (y.1.1, u y) + normalPart half χ (v y) * Real.tanh (s y), (((ca.mul cs).of_le hm').add cB).add ((cN.mul cth).of_le hm'), ?_⟩
  have sgn : ∀ᶠ y in 𝓝 y₀, 1 < sign * s y := (show ContinuousAt (fun y => sign * s y) y₀ from continuousAt_const.mul cs.continuousAt).eventually (lt_mem_nhds (by simp only [es]; exact s1))
  have sol' : ∀ᶠ y in 𝓝 y₀, tailRadius half χ (v y) = ‖y.2‖ := cpre.continuousAt.eventually (by rw [epre]; exact sol)
  have aθ' : ∀ᶠ y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ in 𝓝 y₀, (θ y.2 : Real.Angle) = y.2.arg := (show Tendsto (fun y : (Q × ℝ × ℝ × ℝ × ℝ) × ℂ => y.2) (𝓝 y₀) (𝓝 x₀) from continuousAt_snd).eventually aθ
  filter_upwards [sgn, sol', aθ', cu.continuousAt.norm.eventually (gt_mem_nhds small)] with y h1 h2 h3 h4 B F hy hB T
  obtain ⟨σ, t1, t2, t3, -, -, t6⟩ := T y.2 hy
  have same : preBridge half χ y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 B (s y, θ y.2) = preBridge half χ y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 B (s y, y.2.arg) ∧
      neckRadius half χ y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 (s y, θ y.2) = neckRadius half χ y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 (s y, y.2.arg) := by
    cases half
    · exact preBridge_angle χ _ _ _ _ B _ h3
    · rw [sθ (re0 rfl)]
      exact ⟨rfl, rfl⟩
  have e : s y = σ := t3 (s y) (by linarith) (same.2.symm.trans h2)
  have h := preBridge_height half χ y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 B (s y) (θ y.2)
  rw [same.1, hB _ h4.le] at h
  rw [← h, e]
  exact t6.symm


end Steklov.Realization.Analytic
