module

public import SteklovLean.Realization.Analytic.BridgeFactor
public import SteklovLean.Realization.Analytic.CollarMap

@[expose] public section

/-! **prop:operator, the displacement of the cuts.** Let `P(w,z)` be the composition of the chart, the normal projection to the base and the conformal
coordinate of the base: `P(0) = 0`, `dP(0)(w,z) = w`. The cut of a graph of height `h` over `|w| = R` is read as `R e + δ(e)` with `δ = O(R² + μ²)`, where `μ`
bounds `h`. If `P` preserves the edge and its normal line and `h` is Neumann, then `δ` satisfies the endpoint conditions of `collar_map`. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Collar

/-- The domain of the chart map: a ball, at a half centre a closed half ball. -/
def tube (half : Bool) (r : ℝ) : Set (ℂ × ℝ) := (side half ×ˢ univ) ∩ ball 0 r

theorem tube_convex (half : Bool) (r : ℝ) : Convex ℝ (tube half r) := ((side_convex half).prod convex_univ).inter (convex_ball 0 r)

theorem tube_unique (half : Bool) (r : ℝ) : UniqueDiffOn ℝ (tube half r) := ((side_unique half).prod uniqueDiffOn_univ).inter isOpen_ball

/-- Bounds for a smooth function on a ball. -/
theorem smooth_ball {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (r : ℝ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ s : Set E, UniqueDiffOn ℝ s → ∀ j ≤ n, ∀ x ∈ s, ‖x‖ ≤ r → ‖iteratedFDerivWithin ℝ j f s x‖ ≤ D := by
  have (j : ℕ) : ∃ D : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖iteratedFDeriv ℝ j f x‖ ≤ D :=
    (isCompact_closedBall 0 r).exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose D hD using this
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |D j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun s hs j hj x hx hr => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.contDiffAt.of_le (by exact_mod_cast le_top)) hx]
  have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < n + 1))
  linarith [hD j x (mem_closedBall_zero_iff.mpr hr), le_abs_self (D j)]

/-- The displacement of the cut. -/
def cutShift (P : ℂ × ℝ → ℂ) (R : ℝ) (h : ℂ → ℝ) (e : ℂ) : ℂ := P (R • e, h e) - R • e

/-- **The size of the displacement.** -/
theorem cutShift_bound (half : Bool) (n : ℕ) {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (P : ℂ × ℝ → ℂ) (R μ : ℝ) (h : ℂ → ℝ), ContDiffOn ℝ (n + 2 : ℕ) P (tube half r₀) →
      (∀ j ≤ n + 2, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j P (tube half r₀) y‖ ≤ K) → P 0 = 0 →
      fderivWithin ℝ P (tube half r₀) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ → 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ →
      ContDiffOn ℝ n h (unitRing half) → (∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j h (unitRing half) e‖ ≤ μ) →
      (∀ e ∈ unitRing half, (R • e, h e) ∈ tube half r₀) ∧ ContDiffOn ℝ n (cutShift P R h) (unitRing half) ∧
      ∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (cutShift P R h) (unitRing half) e‖ ≤ C * (R ^ 2 + μ ^ 2) := by
  obtain ⟨D₁, hD₁, d₁⟩ := smooth_ball (E := ℂ × ℝ) (f := fun y => y.1) contDiff_fst (n + 2) r₀
  obtain ⟨D₂, hD₂, d₂⟩ := smooth_ball (E := ℂ) (f := fun e => e) contDiff_id n 2
  let K' := K + D₁
  have hK' : 0 ≤ K' := by positivity
  let D := D₂ + 1
  refine ⟨min 1 (r₀ / 4), n.factorial * (n.factorial * (4 * K')) * D ^ n, by positivity, by positivity, ?_⟩
  intro P R μ h hP bP P0 dP hR hRρ hμ hμρ hh bh
  obtain ⟨R1, R2⟩ := le_min_iff.mp hRρ
  obtain ⟨μ1, μ2⟩ := le_min_iff.mp hμρ
  let ρ := max R μ
  have ρ0 : 0 < ρ := lt_max_of_lt_left hR
  have ρ1 : ρ ≤ 1 := max_le R1 μ1
  have ρr : ρ ≤ r₀ / 4 := max_le R2 μ2
  have uT := tube_unique half r₀
  have uR := unitRing_unique half
  have zT : (0 : ℂ × ℝ) ∈ tube half r₀ := by
    refine ⟨⟨?_, mem_univ _⟩, mem_ball_self hr₀⟩
    cases half
    · exact mem_univ _
    · exact le_refl (0 : ℝ)
  -- the remainder
  let Q : ℂ × ℝ → ℂ := fun y => P y - y.1
  have sQ : ContDiffOn ℝ (n + 2 : ℕ) Q (tube half r₀) := hP.sub contDiff_fst.contDiffOn
  have bQ : ∀ j ≤ n + 2, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j Q (tube half r₀) y‖ ≤ K' := by
    intro j hj y hy
    have : iteratedFDerivWithin ℝ j Q (tube half r₀) y = iteratedFDerivWithin ℝ j P (tube half r₀) y - iteratedFDerivWithin ℝ j (fun y => y.1) (tube half r₀) y :=
      iteratedFDerivWithin_sub_apply ((hP y hy).of_le (by exact_mod_cast hj)) (contDiff_fst.contDiffAt.contDiffWithinAt) uT hy
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (bP j hj y hy) (d₁ _ uT j hj y hy (mem_ball_zero_iff.mp hy.2).le))
  have Q0 : Q 0 = 0 := by simp [Q, P0]
  have dQ0 : fderivWithin ℝ Q (tube half r₀) 0 = 0 := by
    have := fderivWithin_sub (uT 0 zT) (hP.differentiableOn (by simp) 0 zT) (differentiableAt_fst (𝕜 := ℝ) (p := (0 : ℂ × ℝ))).differentiableWithinAt
    change fderivWithin ℝ (P - Prod.fst) _ 0 = 0
    rw [this, dP, fderivWithin_fst (uT 0 zT), sub_self]
  have dQ (y) (hy : y ∈ tube half r₀) : ‖fderivWithin ℝ Q (tube half r₀) y‖ ≤ K' * ‖y‖ := by
    have := (tube_convex half r₀).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := fderivWithin ℝ Q (tube half r₀)) (C := K')
      ((sQ.fderivWithin uT (m := 1) (by norm_cast; omega)).differentiableOn one_ne_zero)
      (fun x hx => by
        rw [← norm_iteratedFDerivWithin_one _ (uT x hx), norm_iteratedFDerivWithin_fderivWithin uT hx]
        exact bQ 2 (by omega) x hx) zT hy
    rwa [dQ0, sub_zero, sub_zero] at this
  have q0 (y) (hy : y ∈ tube half r₀) : ‖Q y‖ ≤ K' * ‖y‖ * ‖y‖ := by
    have hc : Convex ℝ (tube half r₀ ∩ closedBall 0 ‖y‖) := (tube_convex half r₀).inter (convex_closedBall 0 _)
    have := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := Q) (C := K' * ‖y‖) (f' := fderivWithin ℝ Q (tube half r₀))
      (fun x hx => ((sQ.differentiableOn (by simp)) x hx.1).hasFDerivWithinAt.mono inter_subset_left)
      (fun x hx => (dQ x hx.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx.2) hK')) ⟨zT, mem_closedBall_self (norm_nonneg y)⟩
      ⟨hy, mem_closedBall_zero_iff.mpr le_rfl⟩
    rwa [Q0, sub_zero, sub_zero] at this
  -- the rescaled argument
  let y : ℂ → ℂ × ℝ := fun e => ρ⁻¹ • (R • e, h e)
  have ry (e : ℂ) : ρ • y e = (R • e, h e) := by simp only [y]; rw [smul_smul, mul_inv_cancel₀ ρ0.ne', one_smul]
  have ny (e) (he : e ∈ unitRing half) : ‖(R • e, h e)‖ ≤ 2 * ρ := by
    refine max_le ?_ ?_
    · change ‖R • e‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      have := mul_le_mul (le_max_left R μ) he.2.2.le (norm_nonneg e) ρ0.le
      change R * ‖e‖ ≤ ρ * 2 at this
      linarith
    · have := bh 0 (Nat.zero_le _) e he
      rw [norm_iteratedFDerivWithin_zero] at this
      change ‖h e‖ ≤ _
      linarith [show μ ≤ ρ from le_max_right R μ]
  have yT (e) (he : e ∈ unitRing half) : (R • e, h e) ∈ tube half r₀ := by
    refine ⟨⟨?_, mem_univ _⟩, mem_ball_zero_iff.mpr (by linarith [ny e he])⟩
    change R • e ∈ side half
    rw [Complex.real_smul]; exact side_smul hR.le he.1
  have uR' := uR
  let L₁ : ℂ →L[ℝ] ℂ × ℝ := (R / ρ) • ContinuousLinearMap.inl ℝ ℂ ℝ
  let L₂ : ℝ →L[ℝ] ℂ × ℝ := ρ⁻¹ • ContinuousLinearMap.inr ℝ ℂ ℝ
  have nL₁ : ‖L₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have : ‖L₁ x‖ = R / ρ * ‖x‖ := by simp [L₁, norm_smul, abs_of_pos hR, abs_of_pos ρ0]; positivity
    rw [this]
    exact mul_le_mul_of_nonneg_right ((div_le_one ρ0).mpr (le_max_left _ _)) (norm_nonneg x)
  have nL₂ : ‖L₂‖ ≤ ρ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have : ‖L₂ x‖ = ρ⁻¹ * ‖x‖ := by simp [L₂, norm_smul, abs_of_pos ρ0]; positivity
    rw [this]
  have ey : y = fun e => L₁ e + L₂ (h e) := by
    funext e
    apply Prod.ext
    · simp [y, L₁, L₂, smul_smul, div_eq_inv_mul]; ring
    · simp [y, L₁, L₂]
  have s1 : ContDiffOn ℝ n (fun e => L₁ e) (unitRing half) := L₁.contDiff.contDiffOn
  have s2 : ContDiffOn ℝ n (fun e => L₂ (h e)) (unitRing half) := L₂.contDiff.comp_contDiffOn hh
  have sy : ContDiffOn ℝ n y (unitRing half) := by rw [ey]; exact s1.add s2
  have by' : ∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j y (unitRing half) e‖ ≤ D := by
    intro j hj e he
    have e0 : iteratedFDerivWithin ℝ j y (unitRing half) e = iteratedFDerivWithin ℝ j (fun e => L₁ e) (unitRing half) e +
        iteratedFDerivWithin ℝ j (fun e => L₂ (h e)) (unitRing half) e := by
      rw [ey]
      exact iteratedFDerivWithin_add_apply ((s1 e he).of_le (by exact_mod_cast hj)) ((s2 e he).of_le (by exact_mod_cast hj)) uR he
    have b1 : ‖iteratedFDerivWithin ℝ j (fun e => L₁ e) (unitRing half) e‖ ≤ 1 * D₂ := by
      have e1 := L₁.iteratedFDerivWithin_comp_left (f := fun e : ℂ => e) (n := j) contDiffWithinAt_id uR he (i := j) le_rfl
      change ‖iteratedFDerivWithin ℝ j (L₁ ∘ fun e => e) (unitRing half) e‖ ≤ _
      rw [e1]
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul nL₁ (d₂ _ uR j hj e he he.2.2.le) (norm_nonneg _) zero_le_one)
    have b2 : ‖iteratedFDerivWithin ℝ j (fun e => L₂ (h e)) (unitRing half) e‖ ≤ ρ⁻¹ * μ := by
      have e1 := L₂.iteratedFDerivWithin_comp_left (f := h) (n := j) ((hh e he).of_le (by exact_mod_cast hj)) uR he (i := j) le_rfl
      change ‖iteratedFDerivWithin ℝ j (L₂ ∘ h) (unitRing half) e‖ ≤ _
      rw [e1]
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul nL₂ (bh j hj e he) (norm_nonneg _) (by positivity))
    have b3 : ρ⁻¹ * μ ≤ 1 := by rw [inv_mul_le_iff₀ ρ0, mul_one]; exact le_max_right _ _
    rw [e0]
    refine (norm_add_le _ _).trans ?_
    simp only [D]; linarith
  -- the rescaled remainder
  let T := tube half (r₀ / ρ)
  have uT' : UniqueDiffOn ℝ T := tube_unique half _
  have mT : MapsTo (fun z : ℂ × ℝ => ρ • z) T (tube half r₀) := by
    intro z hz
    refine ⟨⟨?_, mem_univ _⟩, ?_⟩
    · change ρ • z.1 ∈ side half
      rw [Complex.real_smul]; exact side_smul ρ0.le hz.1.1
    · have := mem_ball_zero_iff.mp hz.2
      rw [lt_div_iff₀ ρ0] at this
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ρ0.le]; linarith
  have yT' : MapsTo y (unitRing half) T := by
    intro e he
    refine ⟨⟨?_, mem_univ _⟩, ?_⟩
    · change ρ⁻¹ • (R • e) ∈ side half
      rw [Complex.real_smul]; exact side_smul (inv_nonneg.mpr ρ0.le) (yT e he).1.1
    · have := mem_ball_zero_iff.mp (yT e he).2
      rw [mem_ball_zero_iff, lt_div_iff₀ ρ0]
      rw [← ry e, norm_smul, Real.norm_of_nonneg ρ0.le] at this; linarith
  let Qρ : ℂ × ℝ → ℂ := fun z => Q (ρ • z)
  have ss : ContDiffOn ℝ (n + 2 : ℕ) (fun z : ℂ × ℝ => ρ • z) T := (contDiff_id.const_smul ρ).contDiffOn
  have sQρ : ContDiffOn ℝ (n + 2 : ℕ) Qρ T := sQ.comp ss mT
  have nf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have bQρ : ∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j Qρ T (y e)‖ ≤ n.factorial * (4 * K') * ρ ^ 2 := by
    intro j hj e he
    have ny' := ny e he
    have z0 : ‖Q (ρ • y e)‖ ≤ 4 * K' * ρ ^ 2 := by
      rw [ry]
      refine (q0 _ (yT e he)).trans ?_
      have := mul_le_mul ny' ny' (norm_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_left this hK'
      linarith
    have z1 : ‖fderivWithin ℝ Q (tube half r₀) (ρ • y e)‖ ≤ 4 * K' * ρ := by
      rw [ry]
      refine (dQ _ (yT e he)).trans ?_
      have := mul_le_mul_of_nonneg_left ny' hK'
      have : 0 ≤ K' * ρ := by positivity
      linarith
    have comp (C : ℝ) (hC : ∀ i ≤ j, ‖iteratedFDerivWithin ℝ i Q (tube half r₀) (ρ • y e)‖ ≤ C) : ‖iteratedFDerivWithin ℝ j Qρ T (y e)‖ ≤ j.factorial * C * ρ ^ j :=
      norm_iteratedFDerivWithin_comp_le sQ ss (n := j) (by exact_mod_cast (by omega : j ≤ n + 2)) uT uT' mT (yT' he) hC fun i h1 _ => by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv uT' (f := fun z : ℂ × ℝ => ρ • z) (contDiff_id.const_smul ρ).contDiffAt (yT' he)]
        have := Jets.affine_jets (0 : ℂ × ℝ) ρ0.le (y e) i h1
        simpa only [zero_add] using this
    have jf : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
    have g0 : 0 ≤ 4 * K' * ρ ^ 2 := by positivity
    match j, hj, comp, jf with
    | 0, _, _, _ =>
      rw [norm_iteratedFDerivWithin_zero]
      refine z0.trans ?_
      rw [mul_assoc (n.factorial : ℝ)]
      exact le_mul_of_one_le_left g0 nf
    | 1, _, comp, _ =>
      refine (comp (4 * K' * ρ) fun i hi => ?_).trans ?_
      · match i, hi with
        | 0, _ =>
          rw [norm_iteratedFDerivWithin_zero]
          refine z0.trans ?_
          rw [sq, ← mul_assoc]
          exact mul_le_of_le_one_right (by positivity) ρ1
        | 1, _ => rw [norm_iteratedFDerivWithin_one _ (uT _ (by rw [ry]; exact yT e he))]; exact z1
      · rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, mul_assoc (n.factorial : ℝ)]
        refine le_trans (le_of_eq (by ring)) (le_mul_of_one_le_left g0 nf)
    | j + 2, hj, comp, jf =>
      refine (comp (4 * K') fun i hi => (bQ i (by omega) _ (by rw [ry]; exact yT e he)).trans (by linarith)).trans ?_
      have := pow_le_pow_of_le_one ρ0.le ρ1 (by omega : 2 ≤ j + 2)
      gcongr
  have eS : cutShift P R h = fun e => Qρ (y e) := by
    funext e
    simp only [Qρ, ry, Q, cutShift]
  refine ⟨yT, by rw [eS]; exact (sQρ.of_le (by exact_mod_cast (by omega : n ≤ n + 2))).comp sy yT', fun j hj e he => ?_⟩
  rw [eS]
  have hD : 1 ≤ D := by simp only [D]; linarith
  have := norm_iteratedFDerivWithin_comp_le (n := j) (sQρ.of_le (by exact_mod_cast (by omega : j ≤ n + 2))) (sy.of_le (by exact_mod_cast hj)) le_rfl uT' uR yT' he
    (C := n.factorial * (4 * K') * ρ ^ 2) (D := D) (fun i hi => bQρ i (hi.trans hj) e he) fun i h1 hi => (by' i (hi.trans hj) e he).trans (le_self_pow₀ hD (by omega))
  refine this.trans ?_
  have r2 : ρ ^ 2 ≤ R ^ 2 + μ ^ 2 := by
    rcases max_choice R μ with h | h <;> simp only [ρ, h] <;> nlinarith [sq_nonneg R, sq_nonneg μ]
  have jf : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have dp : D ^ j ≤ D ^ n := pow_le_pow_right₀ hD hj
  calc (j.factorial : ℝ) * (n.factorial * (4 * K') * ρ ^ 2) * D ^ j ≤ n.factorial * (n.factorial * (4 * K') * (R ^ 2 + μ ^ 2)) * D ^ n := by gcongr
    _ = _ := by ring

/-- The displacement is tangential at the edge if `P` preserves the edge. -/
theorem cutShift_edge {P : ℂ × ℝ → ℂ} {r₀ R : ℝ} {h : ℂ → ℝ} (hP : ∀ y ∈ tube true r₀, y.1.re = 0 → (P y).re = 0) {e : ℂ}
    (he : (R • e, h e) ∈ tube true r₀) (h0 : e.re = 0) : (cutShift P R h e).re = 0 := by
  have h1 : (R • e).re = 0 := by rw [Complex.real_smul, Complex.re_ofReal_mul, h0, mul_zero]
  rw [cutShift, Complex.sub_re, hP _ he h1, h1, sub_zero]

/-- The endpoint derivative of the displacement vanishes if `P` maps the normal line of the edge to itself and the height is Neumann. -/
theorem cutShift_normal {P : ℂ × ℝ → ℂ} {r₀ R : ℝ} {h : ℂ → ℝ} (dP : DifferentiableOn ℝ P (tube true r₀))
    (hP : ∀ y ∈ tube true r₀, y.1.re = 0 → (fderivWithin ℝ P (tube true r₀) y (1, 0)).im = 0) (hm : ∀ e ∈ unitRing true, (R • e, h e) ∈ tube true r₀)
    (dh : DifferentiableOn ℝ h (unitRing true)) {e : ℂ} (he : e ∈ unitRing true) (h0 : e.re = 0) (hN : fderivWithin ℝ h (unitRing true) e 1 = 0) :
    (fderivWithin ℝ (cutShift P R h) (unitRing true) e 1).im = 0 := by
  have d1 : HasFDerivWithinAt (fun e : ℂ => R • e) (R • ContinuousLinearMap.id ℝ ℂ) (unitRing true) e := (hasFDerivWithinAt_id e _).const_smul R
  have d2 := (dP _ (hm e he)).hasFDerivWithinAt.comp e (d1.prodMk (dh e he).hasFDerivWithinAt) hm
  have d3 : HasFDerivWithinAt (cutShift P R h) _ (unitRing true) e := d2.sub d1
  rw [d3.fderivWithin (unitRing_unique true e he)]
  have h1 : (R • e).re = 0 := by rw [Complex.real_smul, Complex.re_ofReal_mul, h0, mul_zero]
  have h2 : ((R • (1 : ℂ)), (0 : ℝ)) = R • ((1 : ℂ), (0 : ℝ)) := by simp
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.id_apply, hN, h2, map_smul,
    Complex.sub_im, Complex.smul_im, hP _ (hm e he) h1, Complex.one_im, smul_zero, sub_zero]

/-- **The identification at a cut.** Let the actual cut be the curve of height `h` over `|w| = R`, read by `P` in the conformal coordinate of the base. If `R`,
the bound `μ` of `h` and `μ²/R` are small, there is a bijection `Φ` of the plane (of the closed half plane) that takes the round cut to the actual one,
`Φ(R e) = P(R e, h(e))`, is the identity off the collar, and at the scale `R` is `C (R + μ²/R)`-close to the identity with derivatives through order `n`. At a
half centre it preserves the edge and, for a Neumann height, its transverse normal line. -/
theorem cut_identification {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) (half : Bool) {n : ℕ} (hn : 1 ≤ n)
    {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (P : ℂ × ℝ → ℂ) (R μ : ℝ) (h : ℂ → ℝ), ContDiffOn ℝ (n + 2 : ℕ) P (tube half r₀) →
      (∀ j ≤ n + 2, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j P (tube half r₀) y‖ ≤ K) → P 0 = 0 →
      fderivWithin ℝ P (tube half r₀) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ → (half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → (P y).re = 0) →
      0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ n h (unitRing half) → (∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j h (unitRing half) e‖ ≤ μ) →
      let Φ := collarMap χ R (cutShift P R h)
      BijOn Φ (side half) (side half) ∧ (∀ e ∈ side half, ‖e‖ = 1 → Φ (R • e) = P (R • e, h e)) ∧
      (∀ z, ¬ (2 / 3 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * R) → Φ z = z) ∧
      (∀ z ∈ side half, ∀ w ∈ side half, 1 / 2 * ‖z - w‖ ≤ ‖Φ z - Φ w‖ ∧ ‖Φ z - Φ w‖ ≤ 3 / 2 * ‖z - w‖) ∧
      ContDiffOn ℝ n (fun w => R⁻¹ • Φ (R • w) - w) (side half) ∧
      (∀ j ≤ n, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side half) w‖ ≤ C * (R + μ ^ 2 / R)) ∧
      (half = true → BijOn Φ {z | z.re = 0} {z | z.re = 0} ∧
        ((∀ y ∈ tube half r₀, y.1.re = 0 → (fderivWithin ℝ P (tube half r₀) y (1, 0)).im = 0) →
          (∀ e : ℂ, ‖e‖ = 1 → e.re = 0 → fderivWithin ℝ h (unitRing half) e 1 = 0) →
          ∀ z : ℂ, z.re = 0 → (fderivWithin ℝ Φ (side half) z 1).im = 0)) := by
  obtain ⟨ε₀, C₁, hε₀, hC₁, main⟩ := collar_map hχ hs h1 half hn
  obtain ⟨ρ₁, C₂, hρ₁, hC₂, size⟩ := cutShift_bound half n hr₀ hK
  refine ⟨min ρ₁ (ε₀ / (2 * (C₂ + 1))), C₁ * C₂, by positivity, by positivity, ?_⟩
  intro P R μ h hP bP P0 dP eP hR hRρ hμ hμρ hμR hh' bh Φ
  obtain ⟨R1, R2⟩ := le_min_iff.mp hRρ
  obtain ⟨mT, sm, bd⟩ := size P R μ h hP bP P0 dP hR R1 hμ (hμρ.trans (min_le_left _ _)) hh' bh
  let ε := C₂ * (R + μ ^ 2 / R)
  have hε : 0 ≤ ε := by positivity
  have hεε : ε ≤ ε₀ := by
    have q1 : μ ^ 2 / R ≤ ε₀ / (2 * (C₂ + 1)) := by
      rw [div_le_iff₀ hR]
      exact hμR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
    calc ε ≤ (C₂ + 1) * (ε₀ / (2 * (C₂ + 1)) + ε₀ / (2 * (C₂ + 1))) := by simp only [ε]; gcongr; linarith
      _ = ε₀ := by field_simp; ring
  have eR : ε * R = C₂ * (R ^ 2 + μ ^ 2) := by simp only [ε]; field_simp
  have ring1 {e : ℂ} (he : e ∈ side half) (n1 : ‖e‖ = 1) : e ∈ unitRing half := ⟨he, by rw [n1]; norm_num, by rw [n1]; norm_num⟩
  have edge {e : ℂ} (hh : half = true) (h0 : e.re = 0) : e ∈ side half := by subst hh; exact (le_of_eq h0.symm : 0 ≤ e.re)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := main R ε (cutShift P R h) hR hε hεε sm (fun j hj e he => by rw [eR]; exact bd j hj e he) fun hh e n1 h0 => by
    have hm := mT e (ring1 (edge hh h0) n1)
    subst hh
    exact cutShift_edge (eP rfl) hm h0
  refine ⟨g1, fun e _ n1 => ?_, g5, fun z hz w hw => ?_, g6, fun j hj w hw => (g7 j hj w hw).trans (le_of_eq (by simp only [ε]; ring)), fun hh => ?_⟩
  · refine (g4 e n1).trans ?_
    rw [cutShift, add_sub_cancel]
  · obtain ⟨a1, a2⟩ := g2 z hz w hw
    have := mul_le_mul_of_nonneg_right g3 (norm_nonneg (z - w))
    constructor <;> linarith
  · refine ⟨(g8 hh).1, fun nP nh => (g8 hh).2 fun e n1 h0 => ?_⟩
    have hr := ring1 (edge hh h0) n1
    have hN := nh e n1 h0
    subst hh
    exact cutShift_normal (hP.differentiableOn (by simp)) nP mT (hh'.differentiableOn (by exact_mod_cast (by omega : n ≠ 0))) hr h0 hN


end Steklov.Realization.Analytic.Collar
