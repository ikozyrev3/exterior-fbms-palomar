module

public import SteklovLean.Realization.Analytic.CentreHeight
public import SteklovLean.Realization.Nonlinear.SheetOrderFour

@[expose] public section

/-! **Heights over the catenoid near a cut, through order four**, for lem:nonlinear in the collars. These are the lemmas behind `centre_height` (`cutShift_bound`, `near_inverse`, `jet_difference`, `tube_ring_height`,
`tube_graph_height`, `blended_height`, `outer_graph_height`), stated there through order three, with the same proofs. All the data (the tube maps, their inverses, the plateau) are bounded through every order or
through order five. `cutShift_bound_four` is general in the order `n ≥ 2` and uses the chart map through order `n` only, not `n + 2`; this is what makes order five of the plateau sufficient. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

theorem cutShift_bound_four (half : Bool) (n : ℕ) (hn : 2 ≤ n) {r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (P : ℂ × ℝ → ℂ) (R μ : ℝ) (h : ℂ → ℝ), ContDiffOn ℝ (n : ℕ) P (tube half r₀) →
      (∀ j ≤ n, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j P (tube half r₀) y‖ ≤ K) → P 0 = 0 →
      fderivWithin ℝ P (tube half r₀) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ → 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ →
      ContDiffOn ℝ n h (unitRing half) → (∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j h (unitRing half) e‖ ≤ μ) →
      (∀ e ∈ unitRing half, (R • e, h e) ∈ tube half r₀) ∧ ContDiffOn ℝ n (cutShift P R h) (unitRing half) ∧
      ∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (cutShift P R h) (unitRing half) e‖ ≤ C * (R ^ 2 + μ ^ 2) := by
  obtain ⟨D₁, hD₁, d₁⟩ := smooth_ball (E := ℂ × ℝ) (f := fun y => y.1) contDiff_fst n r₀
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
  have sQ : ContDiffOn ℝ (n : ℕ) Q (tube half r₀) := hP.sub contDiff_fst.contDiffOn
  have bQ : ∀ j ≤ n, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j Q (tube half r₀) y‖ ≤ K' := by
    intro j hj y hy
    have : iteratedFDerivWithin ℝ j Q (tube half r₀) y = iteratedFDerivWithin ℝ j P (tube half r₀) y - iteratedFDerivWithin ℝ j (fun y => y.1) (tube half r₀) y :=
      iteratedFDerivWithin_sub_apply ((hP y hy).of_le (by exact_mod_cast hj)) (contDiff_fst.contDiffAt.contDiffWithinAt) uT hy
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (bP j hj y hy) (d₁ _ uT j hj y hy (mem_ball_zero_iff.mp hy.2).le))
  have Q0 : Q 0 = 0 := by simp [Q, P0]
  have dQ0 : fderivWithin ℝ Q (tube half r₀) 0 = 0 := by
    have := fderivWithin_sub (uT 0 zT) (hP.differentiableOn (by simp; omega) 0 zT) (differentiableAt_fst (𝕜 := ℝ) (p := (0 : ℂ × ℝ))).differentiableWithinAt
    change fderivWithin ℝ (P - Prod.fst) _ 0 = 0
    rw [this, dP, fderivWithin_fst (uT 0 zT), sub_self]
  have dQ (y) (hy : y ∈ tube half r₀) : ‖fderivWithin ℝ Q (tube half r₀) y‖ ≤ K' * ‖y‖ := by
    have := (tube_convex half r₀).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := fderivWithin ℝ Q (tube half r₀)) (C := K')
      ((sQ.fderivWithin uT (m := 1) (by norm_cast)).differentiableOn one_ne_zero)
      (fun x hx => by
        rw [← norm_iteratedFDerivWithin_one _ (uT x hx), norm_iteratedFDerivWithin_fderivWithin uT hx]
        exact bQ 2 (by omega) x hx) zT hy
    rwa [dQ0, sub_zero, sub_zero] at this
  have q0 (y) (hy : y ∈ tube half r₀) : ‖Q y‖ ≤ K' * ‖y‖ * ‖y‖ := by
    have hc : Convex ℝ (tube half r₀ ∩ closedBall 0 ‖y‖) := (tube_convex half r₀).inter (convex_closedBall 0 _)
    have := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := Q) (C := K' * ‖y‖) (f' := fderivWithin ℝ Q (tube half r₀))
      (fun x hx => ((sQ.differentiableOn (by simp; omega)) x hx.1).hasFDerivWithinAt.mono inter_subset_left)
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
  have ss : ContDiffOn ℝ (n : ℕ) (fun z : ℂ × ℝ => ρ • z) T := (contDiff_id.const_smul ρ).contDiffOn
  have sQρ : ContDiffOn ℝ (n : ℕ) Qρ T := sQ.comp ss mT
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
      norm_iteratedFDerivWithin_comp_le sQ ss (n := j) (by exact_mod_cast (by omega : j ≤ n)) uT uT' mT (yT' he) hC fun i h1 _ => by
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
  refine ⟨yT, by rw [eS]; exact (sQρ).comp sy yT', fun j hj e he => ?_⟩
  rw [eS]
  have hD : 1 ≤ D := by simp only [D]; linarith
  have := norm_iteratedFDerivWithin_comp_le (n := j) (sQρ.of_le (by exact_mod_cast (by omega : j ≤ n))) (sy.of_le (by exact_mod_cast hj)) le_rfl uT' uR yT' he
    (C := n.factorial * (4 * K') * ρ ^ 2) (D := D) (fun i hi => bQρ i (hi.trans hj) e he) fun i h1 hi => (by' i (hi.trans hj) e he).trans (le_self_pow₀ hD (by omega))
  refine this.trans ?_
  have r2 : ρ ^ 2 ≤ R ^ 2 + μ ^ 2 := by
    rcases max_choice R μ with h | h <;> simp only [ρ, h] <;> nlinarith [sq_nonneg R, sq_nonneg μ]
  have jf : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have dp : D ^ j ≤ D ^ n := pow_le_pow_right₀ hD hj
  calc (j.factorial : ℝ) * (n.factorial * (4 * K') * ρ ^ 2) * D ^ j ≤ n.factorial * (n.factorial * (4 * K') * (R ^ 2 + μ ^ 2)) * D ^ n := by gcongr
    _ = _ := by ring

theorem jets_smul_four {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] {f : X → H} {x : X} {κ : ℝ} (hκ : 0 < κ) (cf : ContDiffAt ℝ 4 f x)
    (bf : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j f x‖ ≤ κ) : ContDiffAt ℝ 4 (fun y => κ⁻¹ • f y) x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun y => κ⁻¹ • f y) x‖ ≤ 1 := by
  refine ⟨cf.const_smul _, fun j hj => ?_⟩
  have e : iteratedFDeriv ℝ j (fun y => κ⁻¹ • f y) x = _ := iteratedFDeriv_const_smul_apply (a := κ⁻¹) (cf.of_le (by exact_mod_cast hj))
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ, mul_one]
  exact bf j hj

theorem jets_prod_four {X H H' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H'] {f : X → H} {g : X → H'} {x : X}
    {B : ℝ} (cf : ContDiffAt ℝ 4 f x) (cg : ContDiffAt ℝ 4 g x) (bf : ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j f x‖ ≤ B) (bg : ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun y => (f y, g y)) x‖ ≤ B := fun j h1 hj => by
  have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  have e : iteratedFDeriv ℝ j (fun y => (f y, g y)) x = _ := iteratedFDeriv_prodMk (cf.of_le cj) (cg.of_le cj) le_rfl
  rw [e, ContinuousMultilinearMap.opNorm_prod]
  exact max_le (bf j h1 hj) (bg j h1 hj)

theorem local_inverse_jets_four {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) (hn : n ≤ 4) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (U W : Set E) (Q f : E → E), IsOpen U → IsOpen W → ContDiffOn ℝ 4 Q U → (∀ x ∈ U, ‖fderiv ℝ Q x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) →
    (∀ j, 1 ≤ j → j ≤ 4 → ∀ x ∈ U, ‖iteratedFDeriv ℝ j Q x‖ ≤ 2) → ContDiffOn ℝ 4 f W → MapsTo f W U → (∀ p ∈ W, Q (f p) = p) →
    ∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ W, ‖iteratedFDeriv ℝ j f p‖ ≤ K := by
  induction n with
  | zero => exact ⟨1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ j h1 hj => by omega⟩
  | succ n ih =>
    obtain ⟨K, hK, main⟩ := ih (by omega)
    obtain ⟨I, hI, inv⟩ := near_inverse_jets (E := E) n
    let K₁ := 1 + (n.factorial : ℝ) * 2 * K ^ n
    have k0 : 0 ≤ (n.factorial : ℝ) * 2 * K ^ n := by positivity
    have hK₁ : 1 ≤ K₁ := by simp only [K₁]; linarith
    have p0 : 0 ≤ (n.factorial : ℝ) * I * K₁ ^ n := by positivity
    refine ⟨K + (n.factorial : ℝ) * I * K₁ ^ n, by linarith, ?_⟩
    intro U W Q f hU hW sQ dQ bQ sf mf hf j h1 hj p hp
    have low := main U W Q f hU hW sQ dQ bQ sf mf hf
    rcases Nat.lt_or_ge n j with h | h
    swap
    · exact (low j h1 h p hp).trans (by linarith)
    obtain rfl : j = n + 1 := by omega
    have cn : (n : WithTop ℕ∞) + 1 ≤ 4 := by
      have : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ((4 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hn
      simpa using this
    have s1 : ContDiffOn ℝ n (fderiv ℝ Q) U := sQ.fderiv_of_isOpen hU cn
    have s2 : ContDiffOn ℝ n (fun y => fderiv ℝ Q (f y)) W := s1.comp (sf.of_le ((self_le_add_right _ _).trans cn)) mf
    let B : Set (E →L[ℝ] E) := ball (ContinuousLinearMap.id ℝ E) (3 / 4)
    have b2 (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i (fun y => fderiv ℝ Q (f y)) W p‖ ≤ (n.factorial : ℝ) * 2 * K ^ n := by
      have h := norm_iteratedFDerivWithin_comp_le (n := i) (N := n) s1 (sf.of_le ((self_le_add_right _ _).trans cn)) (by exact_mod_cast hi) hU.uniqueDiffOn hW.uniqueDiffOn mf hp (C := 2) (D := K)
        (fun a ha => by
          rw [iteratedFDerivWithin_of_isOpen a hU (mf hp), norm_iteratedFDeriv_fderiv]
          exact bQ (a + 1) (by omega) (by omega) _ (mf hp))
        (fun a h1 ha => by
          rw [iteratedFDerivWithin_of_isOpen a hW hp]
          exact (low a h1 (ha.trans hi) p hp).trans (le_self_pow₀ hK (by omega)))
      refine h.trans ?_
      have f : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
      exact mul_le_mul (mul_le_mul_of_nonneg_right f (by norm_num)) (pow_le_pow_right₀ hK hi) (by positivity) (by positivity)
    have e : EqOn (fderiv ℝ f) ((ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) ∘ fun y => fderiv ℝ Q (f y)) W := by
      intro y hy
      obtain ⟨L, hL⟩ := near_equiv ((dQ _ (mf hy)).trans (by norm_num))
      have d1 : HasFDerivAt Q (L : E →L[ℝ] E) (f y) := by
        rw [hL]; exact ((sQ.contDiffAt (hU.mem_nhds (mf hy))).differentiableAt (by norm_num)).hasFDerivAt
      have d2 : HasFDerivAt f (fderiv ℝ f y) y := ((sf.contDiffAt (hW.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have d3 : HasFDerivAt (Q ∘ f) (ContinuousLinearMap.id ℝ E) y := (hasFDerivAt_id y).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hy) hf)
      have d4 := (d1.comp y d2).unique d3
      rw [Function.comp_apply, ← hL, ContinuousLinearMap.inverse_equiv]
      refine ContinuousLinearMap.ext fun z => ?_
      have := congrArg (fun T : E →L[ℝ] E => T z) d4
      exact (L.symm_apply_eq.mpr this.symm).symm
    have mO : MapsTo (fun y => fderiv ℝ Q (f y)) W B := fun y hy => by
      rw [mem_ball, dist_eq_norm]; exact (dQ _ (mf hy)).trans_lt (by norm_num)
    have sm (T : E →L[ℝ] E) (hT : T ∈ B) := inv T (mem_ball_iff_norm.mp hT).le
    rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen n hW hp, iteratedFDerivWithin_congr e hp]
    have h := norm_iteratedFDerivWithin_comp_le (n := n) (N := n) (g := (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E))
      (fun T hT => ((sm T hT).1.of_le (by exact_mod_cast le_top)).contDiffWithinAt) s2 le_rfl isOpen_ball.uniqueDiffOn hW.uniqueDiffOn mO hp (C := I) (D := K₁)
      (fun a ha => by rw [iteratedFDerivWithin_of_isOpen a isOpen_ball (mO hp)]; exact (sm _ (mO hp)).2 a ha)
      (fun a h1 ha => (b2 a ha).trans ((by simp only [K₁]; linarith : (n.factorial : ℝ) * 2 * K ^ n ≤ K₁).trans (le_self_pow₀ hK₁ (by omega))))
    exact h.trans (by linarith)

theorem near_inverse_four {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U W : Set E) (ψ ξ : E → E) (ε : ℝ), IsOpen U → IsOpen W → 0 ≤ ε → ε ≤ 1 / 2 → ContDiffOn ℝ 4 ψ U → (∀ j ≤ 4, ∀ x ∈ U, ‖iteratedFDeriv ℝ j ψ x‖ ≤ ε) →
    ContinuousOn ξ W → (∀ p ∈ W, p + ξ p ∈ U ∧ (p + ξ p) + ψ (p + ξ p) = p) → ContDiffOn ℝ 4 ξ W ∧ ∀ j ≤ 4, ∀ p ∈ W, ‖iteratedFDeriv ℝ j ξ p‖ ≤ C * ε := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK, main⟩ := local_inverse_jets_four (E := E) 4 le_rfl
  refine ⟨24 * K ^ 4, by positivity, fun U W ψ ξ ε hU hW hε hε1 sψ bψ cξ hξ => ?_⟩
  let Q : E → E := fun x => x + ψ x
  let f : E → E := fun p => p + ξ p
  have sQ : ContDiffOn ℝ 4 Q U := contDiffOn_id.add sψ
  have cψ (x) (hx : x ∈ U) : ContDiffAt ℝ 4 ψ x := sψ.contDiffAt (hU.mem_nhds hx)
  have dψ (x) (hx : x ∈ U) : HasFDerivAt Q (ContinuousLinearMap.id ℝ E + fderiv ℝ ψ x) x := (hasFDerivAt_id x).add ((cψ x hx).differentiableAt (by norm_num)).hasFDerivAt
  have dQ (x) (hx : x ∈ U) : ‖fderiv ℝ Q x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    rw [(dψ x hx).fderiv, add_sub_cancel_left, ← norm_iteratedFDeriv_one]
    exact (bψ 1 (by norm_num) x hx).trans hε1
  have bQ (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ 4) (x) (hx : x ∈ U) : ‖iteratedFDeriv ℝ j Q x‖ ≤ 2 := by
    have e : iteratedFDeriv ℝ j Q x = _ := iteratedFDeriv_add_apply (f := fun x : E => x) (g := ψ) contDiffAt_id ((cψ x hx).of_le (by exact_mod_cast hj))
    have b1 : ‖iteratedFDeriv ℝ j (fun x : E => x) x‖ ≤ 1 := by
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · obtain rfl : j = 1 := by omega
        rw [norm_iteratedFDeriv_one, fderiv_fun_id]; exact ContinuousLinearMap.norm_id_le
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have e : fderiv ℝ (fun x : E => x) = fun _ => ContinuousLinearMap.id ℝ E := funext fun _ => fderiv_fun_id
        rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one
    rw [e]
    exact (norm_add_le _ _).trans (by linarith [bψ j hj x hx])
  have cf : ContinuousOn f W := continuousOn_id.add cξ
  have mf : MapsTo f W U := fun p hp => (hξ p hp).1
  have Qf (p) (hp : p ∈ W) : Q (f p) = p := (hξ p hp).2
  have sf : ContDiffOn ℝ 4 f W := fun p hp => by
    obtain ⟨L, hL⟩ := near_equiv ((dQ _ (mf hp)).trans (by norm_num))
    have cQ : ContDiffAt ℝ 4 Q (f p) := sQ.contDiffAt (hU.mem_nhds (mf hp))
    have dL : HasFDerivAt Q (L : E →L[ℝ] E) (f p) := by rw [hL]; exact (cQ.differentiableAt (by norm_num)).hasFDerivAt
    have cl := cQ.to_localInverse dL (by norm_num)
    rw [Qf p hp] at cl
    have hs := cQ.hasStrictFDerivAt' dL (by norm_num)
    have ev := (cf.continuousAt (hW.mem_nhds hp)).eventually hs.eventually_left_inverse
    refine (cl.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ev, hW.mem_nhds hp] with q h1 h2
    rw [Qf q h2] at h1
    exact h1.symm
  have bf := main U W Q f hU hW sQ dQ bQ sf mf Qf
  have eξ (p) (hp : p ∈ W) : ξ p = -ψ (f p) := by
    have := (hξ p hp).2
    have h2 : p + ξ p + ψ (p + ξ p) - p = 0 := sub_eq_zero.mpr this
    have h3 : ξ p + ψ (p + ξ p) = 0 := by rw [← h2]; abel
    exact eq_neg_of_add_eq_zero_left h3
  have pt (p) (hp : p ∈ W) : ContDiffAt ℝ 4 ξ p ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j ξ p‖ ≤ 24 * K ^ 4 * ε := by
    have ev : ξ =ᶠ[𝓝 p] -(ψ ∘ f) := Filter.eventuallyEq_of_mem (hW.mem_nhds hp) eξ
    obtain ⟨c1, c2⟩ := comp_jet_four (g := ψ) (f := f) (x := p) (cψ _ (mf hp)) (sf.contDiffAt (hW.mem_nhds hp)) hK (fun j hj => bψ j hj _ (mf hp)) fun j h1 hj => bf j h1 hj p hp
    refine ⟨c1.neg.congr_of_eventuallyEq ev, fun j hj => ?_⟩
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_neg_apply, norm_neg]
    exact (c2 j hj).trans (le_of_eq (by ring))
  exact ⟨fun p hp => (pt p hp).1.contDiffWithinAt, fun j hj p hp => (pt p hp).2 j hj⟩

theorem inverse_smooth_within_four {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U W : Set E} {Q f : E → E} (hU : UniqueDiffOn ℝ U) (hW : UniqueDiffOn ℝ W)
    (sQ : ContDiffOn ℝ 4 Q U) (dQ : ∀ x ∈ U, ‖fderivWithin ℝ Q U x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) (cf : ContinuousOn f W) (mf : MapsTo f W U) (hf : ∀ p ∈ W, Q (f p) = p) :
    ContDiffOn ℝ 4 f W := by
  obtain ⟨_, _, inv⟩ := near_inverse_jets (E := E) 0
  let I : (E →L[ℝ] E) → E →L[ℝ] E := ContinuousLinearMap.inverse
  have d (p) (hp : p ∈ W) : HasFDerivWithinAt f (I (fderivWithin ℝ Q U (f p))) W p := by
    obtain ⟨L, hL⟩ := near_equiv ((dQ _ (mf hp)).trans (by norm_num))
    have h1 : HasFDerivWithinAt Q (L : E →L[ℝ] E) U (f p) := by rw [hL]; exact (sQ.differentiableOn (by norm_num) _ (mf hp)).hasFDerivWithinAt
    have h2 : Tendsto f (𝓝[W] p) (𝓝[U] (f p)) := (cf p hp).tendsto_nhdsWithin mf
    have h3 := HasFDerivWithinAt.of_local_left_inverse h2 h1 hp (eventually_mem_nhdsWithin.mono hf)
    rw [← hL]
    simp only [I, ContinuousLinearMap.inverse_equiv]
    exact h3
  have s1 : ContDiffOn ℝ 3 (fderivWithin ℝ Q U) U := sQ.fderivWithin hU (by norm_num)
  have step (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 3) (h : ContDiffOn ℝ n f W) : ContDiffOn ℝ (n + 1) f W := by
    refine contDiffOn_succ_of_fderivWithin (fun p hp => (d p hp).differentiableWithinAt) (fun h => absurd h (by simp)) ?_
    have h1 : ContDiffOn ℝ n (fun p => fderivWithin ℝ Q U (f p)) W := (s1.of_le hn).comp h mf
    have h2 : ContDiffOn ℝ n (fun p => I (fderivWithin ℝ Q U (f p))) W := fun p hp =>
      ContDiffAt.comp_contDiffWithinAt (g := I) (f := fun p => fderivWithin ℝ Q U (f p)) p ((inv _ ((dQ _ (mf hp)).trans (by norm_num))).1.of_le (by exact_mod_cast le_top)) (h1 p hp)
    exact h2.congr fun p hp => (d p hp).fderivWithin (hW p hp)
  have a0 : ContDiffOn ℝ (0 : ℕ) f W := contDiffOn_zero.mpr cf
  have a1 := step 0 (by norm_num) a0
  have a2 := step 1 (by norm_num) (a1.of_le (by norm_num))
  have a3 := step 2 (by norm_num) (a2.of_le (by norm_num))
  have a4 := step 3 (by norm_num) (a3.of_le (by norm_num))
  exact a4.of_le (by norm_num)

theorem jet_difference_four {X Y H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (O : Set Y) (S : Y → H) (y δ : X → Y) (x : X) (κ : ℝ), IsOpen O → Convex ℝ O → O ⊆ ball 0 1 → ContDiffOn ℝ 5 S O →
      (∀ j ≤ 5, ∀ p ∈ O, ‖iteratedFDeriv ℝ j S p‖ ≤ M) → 0 < κ → κ ≤ 1 → y x ∈ O → y x + δ x ∈ O → ContDiffAt ℝ 4 y x → ContDiffAt ℝ 4 δ x →
      (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j y x‖ ≤ B) → (∀ j ≤ 4, ‖iteratedFDeriv ℝ j δ x‖ ≤ κ) →
      ContDiffAt ℝ 4 (fun p => S (y p + δ p) - S (y p)) x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun p => S (y p + δ p) - S (y p)) x‖ ≤ C * κ := by
  haveI : ProperSpace Y := FiniteDimensional.proper ℝ Y
  let Λ : ℝ × (Y × Y) → Y := fun z => z.2.1 + z.1 • z.2.2
  have sΛ : ContDiff ℝ ∞ Λ := by fun_prop
  have bΛ (j : ℕ) : ∃ D : ℝ, ∀ z ∈ closedBall (0 : ℝ × (Y × Y)) 1, ‖iteratedFDeriv ℝ j Λ z‖ ≤ D :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (sΛ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose D hD using bΛ
  let D' := 1 + ∑ j ∈ Finset.range 6, |D j|
  have hD1 : 1 ≤ D' := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD' (j : ℕ) (hj : j ≤ 5) (z) (hz : z ∈ closedBall (0 : ℝ × (Y × Y)) 1) : ‖iteratedFDeriv ℝ j Λ z‖ ≤ D' := by
    have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < 6))
    simp only [D']; linarith [hD j z hz, le_abs_self (D j)]
  let K := 120 * M * D' ^ 5
  have hK : 0 ≤ K := by positivity
  refine ⟨24 * K * B ^ 4, by positivity, ?_⟩
  intro O S y δ x κ hO cO bO sS bS hκ hκ1 m0 m1 cy cδ by' bδ
  let F := S ∘ Λ
  let W : Set (ℝ × (Y × Y)) := Λ ⁻¹' O
  have hW : IsOpen W := hO.preimage sΛ.continuous
  have sF : ContDiffOn ℝ 5 F W := sS.comp (contDiff_infty.mp sΛ 5).contDiffOn fun _ h => h
  have bF (j : ℕ) (hj : j ≤ 5) (z) (hz : z ∈ W) (hz1 : z ∈ closedBall (0 : ℝ × (Y × Y)) 1) : ‖iteratedFDeriv ℝ j F z‖ ≤ K := by
    have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := 5) sS (contDiff_infty.mp sΛ 5).contDiffOn (by exact_mod_cast hj) hO.uniqueDiffOn hW.uniqueDiffOn (fun _ h => h : MapsTo Λ W O) hz (C := M) (D := D')
      (fun a ha => by rw [iteratedFDerivWithin_of_isOpen a hO hz]; exact bS a (ha.trans hj) _ hz)
      (fun a h1 ha => by rw [iteratedFDerivWithin_of_isOpen a hW hz]; exact (hD' a (ha.trans hj) z hz1).trans (le_self_pow₀ hD1 (by omega)))
    rw [iteratedFDerivWithin_of_isOpen j hW hz] at h
    refine h.trans ?_
    have f : (j.factorial : ℝ) ≤ 120 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
    exact mul_le_mul (mul_le_mul_of_nonneg_right f hM) (pow_le_pow_right₀ hD1 hj) (by positivity) (by positivity)
  -- the point and the segment
  let q : Y × Y := (y x, κ⁻¹ • δ x)
  have nδ : ‖κ⁻¹ • δ x‖ ≤ 1 := by
    have := bδ 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ, mul_one]; exact this
  have seg (s : ℝ) (hs : s ∈ Icc 0 κ) : (s, q) ∈ W ∧ (s, q) ∈ closedBall (0 : ℝ × (Y × Y)) 1 := by
    refine ⟨?_, ?_⟩
    · have h := cO m0 m1 (a := 1 - s / κ) (b := s / κ) (by have := (div_le_one hκ).mpr hs.2; linarith) (div_nonneg hs.1 hκ.le) (by ring)
      have e : (1 - s / κ) • y x + (s / κ) • (y x + δ x) = Λ (s, q) := by
        change _ = y x + s • κ⁻¹ • δ x
        rw [smul_smul, ← div_eq_mul_inv, smul_add, sub_smul, one_smul]; abel
      rw [e] at h; exact h
    · rw [mem_closedBall_zero_iff]
      refine max_le ?_ (max_le (mem_ball_zero_iff.mp (bO m0)).le nδ)
      rw [Real.norm_of_nonneg hs.1]; exact hs.2.trans hκ1
  let f : Y × Y → H := fun z => F (κ, z) - F (0, z)
  have mκ := seg κ ⟨hκ.le, le_rfl⟩
  have mz := seg 0 ⟨le_rfl, hκ.le⟩
  have cF (z) (hz : z ∈ W) : ContDiffAt ℝ 5 F z := sF.contDiffAt (hW.mem_nhds hz)
  have cf : ContDiffAt ℝ 4 f q :=
    (((cF _ mκ.1).of_le (by norm_num)).comp q (contDiffAt_const.prodMk contDiffAt_id)).sub (((cF _ mz.1).of_le (by norm_num)).comp q (contDiffAt_const.prodMk contDiffAt_id))
  have bf (j : ℕ) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j f q‖ ≤ K * κ := by
    have cj : (j : WithTop ℕ∞) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
    let a : ℝ × (Y × Y) := (κ, 0)
    let g : ℝ × (Y × Y) → H := fun z => F (a + z) - F z
    have ea (z : Y × Y) : a + (0, z) = (κ, z) := by simp [a]
    have c₁ : ContDiffAt ℝ j (fun z => F (a + z)) (0, q) := by
      refine ContDiffAt.comp (g := F) (f := fun z => a + z) _ ?_ (by fun_prop)
      rw [ea]; exact (cF _ mκ.1).of_le cj
    have c₂ : ContDiffAt ℝ j F (0, q) := (cF _ mz.1).of_le cj
    have e : f = fun z => g (0, z) := funext fun z => by simp only [f, g, ea]
    rw [e]
    refine (SteklovLean.Realization.Finite.BridgeScale.finite_slice_norm_le (0 : ℝ) q j (c₁.sub c₂)).trans ?_
    have d : iteratedFDeriv ℝ j g (0, q) = iteratedFDeriv ℝ j F (κ, q) - iteratedFDeriv ℝ j F (0, q) := by
      rw [← ea, ← iteratedFDeriv_comp_add_left]
      exact iteratedFDeriv_sub_apply c₁ c₂
    change ‖iteratedFDeriv ℝ j g (0, q)‖ ≤ _
    rw [d]
    have hd (s : ℝ) (hs : s ∈ Icc 0 κ) : HasDerivWithinAt (fun s : ℝ => iteratedFDeriv ℝ j F (s, q)) (fderiv ℝ (iteratedFDeriv ℝ j F) (s, q) (1, 0)) (Icc 0 κ) s := by
      have h1 : HasFDerivAt (iteratedFDeriv ℝ j F) (fderiv ℝ (iteratedFDeriv ℝ j F) (s, q)) (s, q) :=
        (((cF _ (seg s hs).1).iteratedFDeriv_right (m := 1) (i := j) (by exact_mod_cast (by omega : 1 + j ≤ 5))).differentiableAt (by norm_num)).hasFDerivAt
      exact (h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s q))).hasDerivWithinAt
    have h := (convex_Icc 0 κ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K) hd (fun s hs => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have n1 : ‖((1 : ℝ), (0 : Y × Y))‖ ≤ 1 := max_le (by simp) (by simp)
      rw [norm_fderiv_iteratedFDeriv]
      exact (mul_le_of_le_one_right (norm_nonneg _) n1).trans (bF (j + 1) (by omega) _ (seg s hs).1 (seg s hs).2)) (left_mem_Icc.mpr hκ.le) (right_mem_Icc.mpr hκ.le)
    rwa [sub_zero, Real.norm_of_nonneg hκ.le] at h
  obtain ⟨s1, s2⟩ := jets_smul_four hκ cδ bδ
  obtain ⟨r1, r2⟩ := comp_jet_four (g := f) (f := fun p => (y p, κ⁻¹ • δ p)) (x := x) cf (cy.prodMk s1) hB bf (jets_prod_four cy s1 by' fun j _ hj => (s2 j hj).trans hB)
  have e : f ∘ (fun p => (y p, κ⁻¹ • δ p)) = fun p => S (y p + δ p) - S (y p) := funext fun p => by
    simp only [f, F, Λ, Function.comp, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, zero_smul, add_zero]
  rw [e] at r1 r2
  exact ⟨r1, fun j hj => (r2 j hj).trans (le_of_eq (by ring))⟩

theorem tube_ring_height_four : ∃ C : ℝ, 0 ≤ C ∧ ∀ (half : Bool) (ψ : ℂ → ℂ) (k : ℂ → ℝ) (ε κ : ℝ), 0 ≤ ε → ε ≤ 1 / 40 → 0 ≤ κ → ContDiffOn ℝ 4 ψ (unitRing half) →
    (∀ j ≤ 4, ∀ x ∈ unitRing half, ‖iteratedFDerivWithin ℝ j ψ (unitRing half) x‖ ≤ ε) → (half = true → ∀ x ∈ unitRing half, x.re = 0 → (ψ x).re = 0) →
    ContDiffOn ℝ 4 k (interior (unitRing half)) → (∀ j ≤ 4, ∀ x ∈ interior (unitRing half), ‖iteratedFDeriv ℝ j k x‖ ≤ κ) →
    ∃ ξ : ℂ → ℂ, ContinuousOn ξ (midRing half) ∧ (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ ε ∧ (p + ξ p) + ψ (p + ξ p) = p ∧
        ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → x + ψ x = p → x = p + ξ p) ∧
      ContDiffOn ℝ 4 ξ (interior (midRing half)) ∧ (∀ j ≤ 4, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j ξ p‖ ≤ C * ε) ∧
      ContDiffOn ℝ 4 (fun p => k (p + ξ p)) (interior (midRing half)) ∧ ∀ j ≤ 4, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j (fun p => k (p + ξ p)) p‖ ≤ C * κ := by
  obtain ⟨C, hC, inv⟩ := near_inverse_four (E := ℂ)
  refine ⟨max C (24 * (1 + C) ^ 4), le_max_of_le_left hC, ?_⟩
  intro half ψ k ε κ hε hε1 hκ sψ bψ ed sk bk
  have uR := unitRing_unique half
  obtain ⟨ξ, cξ, hξ⟩ := ring_inverse hε1 (sψ.differentiableOn (by norm_num)) (fun x hx => by simpa using bψ 0 (by norm_num) x hx)
    (fun x hx => by rw [← norm_iteratedFDerivWithin_one _ (uR x hx)]; exact bψ 1 (by norm_num) x hx) ed
  let U := interior (unitRing half)
  let W := interior (midRing half)
  -- interior points stay in the interior
  have io : ∀ x ∈ side half, (half = true → 0 < x.re) → x ∈ interior (side half) := by
    intro x hx h
    cases half
    · exact mem_interior_iff_mem_nhds.mpr univ_mem
    · exact mem_interior_iff_mem_nhds.mpr (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (h rfl)) fun y hy => (le_of_lt hy : 0 ≤ y.re))
  have oi : half = true → ∀ x ∈ interior (side half), 0 < x.re := by
    rintro rfl x hx
    have : interior (side true) = {x : ℂ | 0 < x.re} := by
      change interior {x : ℂ | 0 ≤ x.re} = _
      exact Complex.interior_setOf_le_re 0
    rw [this] at hx; exact hx
  have mU (p) (hp : p ∈ W) : p + ξ p ∈ U := by
    obtain ⟨h1, -, h3, -⟩ := hξ p (interior_subset hp)
    have ps : p ∈ interior (side half) := interior_mono inter_subset_left hp
    have : interior (unitRing half) = interior (side half) ∩ {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} := by rw [unitRing, interior_inter, ring_open.interior_eq]
    change _ ∈ interior (unitRing half)
    rw [this]
    refine ⟨io _ h1.1 fun h => ?_, h1.2⟩
    have p0 := oi h p ps
    have x0 : 0 ≤ (p + ξ p).re := by have := h1.1; rw [h] at this; exact this
    refine lt_of_le_of_ne x0 fun e => ?_
    have := ed h _ h1 e.symm
    have h4 := congrArg Complex.re h3
    rw [Complex.add_re (p + ξ p), this, ← e, add_zero] at h4
    exact absurd h4.symm p0.ne'
  have sψ' : ContDiffOn ℝ 4 ψ U := sψ.mono interior_subset
  have bψ' (j : ℕ) (hj : j ≤ 4) (x) (hx : x ∈ U) : ‖iteratedFDeriv ℝ j ψ x‖ ≤ ε := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR ((sψ.contDiffAt (mem_interior_iff_mem_nhds.mp hx)).of_le (by exact_mod_cast hj)) (interior_subset hx)]
    exact bψ j hj x (interior_subset hx)
  obtain ⟨a1, a2⟩ := inv U W ψ ξ ε isOpen_interior isOpen_interior hε (by linarith) sψ' bψ' (cξ.mono interior_subset) fun p hp => ⟨mU p hp, (hξ p (interior_subset hp)).2.2.1⟩
  have pt (p) (hp : p ∈ W) : ContDiffAt ℝ 4 (k ∘ fun p => p + ξ p) p ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (k ∘ fun p => p + ξ p) p‖ ≤ 24 * κ * (1 + C) ^ 4 := by
    have c1 : ContDiffAt ℝ 4 ξ p := a1.contDiffAt (isOpen_interior.mem_nhds hp)
    refine comp_jet_four (g := k) (f := fun p => p + ξ p) (x := p) (sk.contDiffAt (isOpen_interior.mem_nhds (mU p hp))) (contDiffAt_id.add c1) (by linarith) (fun j hj => bk j hj _ (mU p hp)) fun j h1 hj => ?_
    have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have e : iteratedFDeriv ℝ j (fun p => p + ξ p) p = _ := iteratedFDeriv_add_apply (f := fun p : ℂ => p) (g := ξ) contDiffAt_id (c1.of_le cj)
    have i1 := affine_jets_one (ContinuousLinearMap.id ℝ ℂ) ContinuousLinearMap.norm_id_le 0 p j h1
    simp only [ContinuousLinearMap.id_apply, zero_add] at i1
    change ‖iteratedFDeriv ℝ j (fun p => p + ξ p) p‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add i1 ((a2 j hj p hp).trans (mul_le_of_le_one_right hC (by linarith))))
  refine ⟨ξ, cξ, hξ, a1, fun j hj p hp => (a2 j hj p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε), fun p hp => (pt p hp).1.contDiffWithinAt, fun j hj p hp => ((pt p hp).2 j hj).trans ?_⟩
  calc 24 * κ * (1 + C) ^ 4 = 24 * (1 + C) ^ 4 * κ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hκ

theorem tube_graph_height_four (half : Bool) {r₀ K : ℝ} (hr₀ : 0 < r₀) (hr1 : r₀ ≤ 1) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (G : ℂ × ℝ → ℂ × ℝ) (R μ κ : ℝ) (g b : ℂ → ℝ), ContDiffOn ℝ ∞ G (tube half r₀) → (∀ j ≤ 5, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j G (tube half r₀) y‖ ≤ K) →
      G 0 = 0 → fderivWithin ℝ (fun y => (G y).1) (tube half r₀) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ → (half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → (G y).1.re = 0) →
      0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R → 0 < κ → κ ≤ 1 →
      ContDiffOn ℝ 4 g (unitRing half) → (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j g (unitRing half) w‖ ≤ μ) →
      ContDiffOn ℝ 4 b (interior (unitRing half)) → (∀ j ≤ 4, ∀ w ∈ interior (unitRing half), ‖iteratedFDeriv ℝ j b w‖ ≤ μ) →
      (∀ j ≤ 4, ∀ w ∈ interior (unitRing half), ‖iteratedFDeriv ℝ j (fun w => g w - b w) w‖ ≤ κ) → (∀ w ∈ interior (unitRing half), (G (R • w, b w)).2 = 0) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (midRing half) ∧
        (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ (R • (p + ξ p), g (p + ξ p)) ∈ tube half r₀ ∧ ‖ξ p‖ ≤ C * (R + μ ^ 2 / R) ∧ G (R • (p + ξ p), g (p + ξ p)) = (R • p, H p) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (G (R • x, g x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 4 ξ (interior (midRing half)) ∧ (∀ j ≤ 4, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j ξ p‖ ≤ C * (R + μ ^ 2 / R)) ∧
        ContDiffOn ℝ 4 H (midRing half) ∧ (∀ j ≤ 4, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 4, ∀ p ∈ midRing half, ‖iteratedFDerivWithin ℝ j H (midRing half) p‖ ≤ C * κ := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, size⟩ := cutShift_bound_four half 4 (by norm_num) hr₀ hK
  obtain ⟨C₂, hC₂, diff⟩ := jet_difference_four (X := ℂ) (Y := ℂ × ℝ) (H := ℝ) hK (le_refl (1 : ℝ))
  obtain ⟨C₃, hC₃, height⟩ := tube_ring_height_four
  refine ⟨min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))), max (max C₁ (C₃ * C₁)) (C₃ * C₂), by positivity, le_max_of_le_left (le_max_of_le_left hC₁), ?_⟩
  intro G R μ κ g b sG bG G0 dG eG hR hRρ hμ hμρ hμR hκ hκ1 sg bg sb bb bd zb
  have m1 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ 1 / (80 * (C₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have uT := tube_unique half r₀
  have uR := unitRing_unique half
  let P : ℂ × ℝ → ℂ := fun y => (G y).1
  have sP : ContDiffOn ℝ ∞ P (tube half r₀) := contDiff_fst.comp_contDiffOn sG
  have bP : ∀ j ≤ 4, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j P (tube half r₀) y‖ ≤ K := fun j hj y hy => by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((sG y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) uT hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans (bG j (by omega) y hy)
  obtain ⟨mT, sc, bc⟩ := size P R μ g (contDiffOn_infty.mp sP (4)) bP (by simp [P, G0]) dG hR (hRρ.trans m1) hμ (hμρ.trans m1) sg bg
  -- the change of the base point
  let ψ : ℂ → ℂ := fun w => R⁻¹ • cutShift P R g w
  let ε := C₁ * (R + μ ^ 2 / R)
  have hε : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 40 := by
    have h1 : μ ^ 2 / R ≤ 1 / (80 * (C₁ + 1)) := (div_le_iff₀ hR).mpr (hμR.trans (mul_le_mul_of_nonneg_right m4 hR.le))
    calc ε ≤ (C₁ + 1) * (1 / (80 * (C₁ + 1)) + 1 / (80 * (C₁ + 1))) := mul_le_mul (by linarith) (add_le_add (hRρ.trans m4) h1) (by positivity) (by positivity)
      _ = 1 / 40 := by field_simp; norm_num
  have sψ : ContDiffOn ℝ 4 ψ (unitRing half) := sc.const_smul R⁻¹
  have bψ : ∀ j ≤ 4, ∀ x ∈ unitRing half, ‖iteratedFDerivWithin ℝ j ψ (unitRing half) x‖ ≤ ε := fun j hj x hx => by
    have : iteratedFDerivWithin ℝ j ψ (unitRing half) x = R⁻¹ • iteratedFDerivWithin ℝ j (cutShift P R g) (unitRing half) x :=
      iteratedFDerivWithin_const_smul_apply (a := R⁻¹) (f := cutShift P R g) ((sc x hx).of_le (by exact_mod_cast hj)) uR hx
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
    refine (bc j hj x hx).trans (le_of_eq ?_)
    simp only [ε]; field_simp
  have eψ (w) : w + ψ w = R⁻¹ • P (R • w, g w) := by
    simp only [ψ, cutShift, smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; ring
  have edψ : half = true → ∀ x ∈ unitRing half, x.re = 0 → (ψ x).re = 0 := fun h x hx h0 => by
    have h1 : (R • x).re = 0 := by rw [Complex.smul_re, h0, smul_zero]
    have h2 : (P (R • x, g x)).re = 0 := eG h _ (mT x hx) h1
    simp only [ψ, cutShift, Complex.smul_re, Complex.sub_re, h2, h0, smul_eq_mul, mul_zero, sub_self]
  -- the height
  let k : ℂ → ℝ := fun w => (G (R • w, g w)).2
  let O := interior (tube half r₀)
  have eO : O = interior (side half) ×ˢ univ ∩ ball 0 r₀ := by simp only [O, tube, interior_inter, interior_prod_eq, interior_univ, isOpen_ball.interior_eq]
  have sm : ∀ w ∈ interior (unitRing half), R • w ∈ interior (side half) := by
    intro w hw
    have h1 : w ∈ interior (side half) := interior_mono inter_subset_left hw
    refine mem_interior.mpr ⟨(fun z : ℂ => R⁻¹ • z) ⁻¹' interior (side half), fun z hz => ?_, isOpen_interior.preimage (by fun_prop), ?_⟩
    · have h2 : R⁻¹ • z ∈ side half := interior_subset hz
      have h3 := side_smul hR.le h2
      rwa [← Complex.real_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at h3
    · have e : R⁻¹ • R • w = w := by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      exact mem_preimage.mpr (by rw [e]; exact h1)
  have mO (w) (hw : w ∈ interior (unitRing half)) (s : ℝ) (hs : |s| ≤ μ) : (R • w, s) ∈ O := by
    rw [eO]
    refine ⟨⟨sm w hw, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt ?_ ?_)⟩
    · have h2 : ‖w‖ < 2 := (interior_subset hw).2.2
      change ‖R • w‖ < r₀
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith [hRρ.trans m3]
    · exact (hs.trans (hμρ.trans m3)).trans_lt (by linarith)
  have sS : ContDiffOn ℝ 5 (fun y => (G y).2) O := (contDiff_snd.comp_contDiffOn ((contDiffOn_infty.mp sG 5).mono interior_subset))
  have bS : ∀ j ≤ 5, ∀ y ∈ O, ‖iteratedFDeriv ℝ j (fun y => (G y).2) y‖ ≤ K := fun j hj y hy => by
    have cG : ContDiffAt ℝ j G y := (sG.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).of_le (by exact_mod_cast le_top)
    have h := (ContinuousLinearMap.snd ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left cG (n := j) le_rfl
    refine (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))).trans ?_
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uT cG (interior_subset hy)]
    exact bG j (by omega) y (interior_subset hy)
  have cO : Convex ℝ O := (tube_convex half r₀).interior
  have pk (w) (hw : w ∈ interior (unitRing half)) : ContDiffAt ℝ 4 k w ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j k w‖ ≤ C₂ * κ := by
    have nw := isOpen_interior.mem_nhds hw
    have cb : ContDiffAt ℝ 4 b w := sb.contDiffAt nw
    have cg : ContDiffAt ℝ 4 g w := sg.contDiffAt (mem_interior_iff_mem_nhds.mp hw)
    have g0 : |g w| ≤ μ := by simpa using bg 0 (by norm_num) w (interior_subset hw)
    have b0 : |b w| ≤ μ := by simpa using bb 0 (by norm_num) w hw
    have nL : ‖R • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_le_mul (hRρ.trans m2) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have aj (j : ℕ) (h1 : 1 ≤ j) : ‖iteratedFDeriv ℝ j (fun w : ℂ => R • w) w‖ ≤ 1 := by
      have := affine_jets_one (R • ContinuousLinearMap.id ℝ ℂ) nL 0 w j h1
      simpa only [zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply] using this
    have cR : ContDiffAt ℝ 4 (fun w : ℂ => R • w) w := contDiffAt_id.const_smul R
    obtain ⟨d1, d2⟩ := diff O (fun y => (G y).2) (fun w => (R • w, b w)) (fun w => ((0 : ℂ), g w - b w)) w κ isOpen_interior cO (fun y hy => ball_subset_ball hr1 (interior_subset hy).2) sS bS hκ hκ1
      (mO w hw _ b0) (by simpa using mO w hw _ g0) (cR.prodMk cb) (contDiffAt_const.prodMk (cg.sub cb))
      (jets_prod_four cR cb (fun j h1 _ => aj j h1) fun j _ hj => (bb j hj w hw).trans (hμρ.trans m2)) fun j hj => by
        have e : iteratedFDeriv ℝ j (fun w => ((0 : ℂ), g w - b w)) w = _ :=
          iteratedFDeriv_prodMk (f := fun _ => (0 : ℂ)) contDiffAt_const ((cg.sub cb).of_le (by exact_mod_cast hj)) le_rfl
        rw [e, ContinuousMultilinearMap.opNorm_prod]
        refine max_le ?_ (bd j hj w hw)
        have z : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : ℂ)) w = 0 := by simp
        rw [z, norm_zero]; exact hκ.le
    have ev : k =ᶠ[𝓝 w] fun w => (G ((R • w, b w) + ((0 : ℂ), g w - b w))).2 - (G (R • w, b w)).2 := by
      filter_upwards [nw] with y hy
      rw [zb y hy, sub_zero]
      simp only [k, Prod.mk_add_mk, add_zero, add_sub_cancel]
    exact ⟨d1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact d2 j hj⟩
  obtain ⟨ξ, a1, a2, a3, a4, a5, a6⟩ := height half ψ k ε (C₂ * κ) hε hε1 (by positivity) sψ bψ edψ (fun w hw => (pk w hw).1.contDiffWithinAt) fun j hj w hw => (pk w hw).2 j hj
  have t0 : 0 ≤ R + μ ^ 2 / R := by positivity
  have c1 : ε ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * (R + μ ^ 2 / R) := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) t0
  have c2 : C₃ * ε ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * (R + μ ^ 2 / R) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) t0
  have c3 : C₃ * (C₂ * κ) ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * κ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hκ.le
  -- smoothness up to the edge
  have oM : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have uM : UniqueDiffOn ℝ (midRing half) := (side_unique half).inter oM
  have cψ := sψ.differentiableOn (by norm_num)
  have mf : MapsTo (fun p => p + ξ p) (midRing half) (unitRing half) := fun p hp => (a2 p hp).1
  have sf : ContDiffOn ℝ 4 (fun p => p + ξ p) (midRing half) := inverse_smooth_within_four (Q := fun w => w + ψ w) uR uM (contDiffOn_id.add sψ) (fun x hx => by
    have h := (hasFDerivWithinAt_id (𝕜 := ℝ) x (unitRing half)).add (cψ x hx).hasFDerivWithinAt
    have e : fderivWithin ℝ (fun w => w + ψ w) (unitRing half) x = ContinuousLinearMap.id ℝ ℂ + fderivWithin ℝ ψ (unitRing half) x := h.fderivWithin (uR x hx)
    rw [e, add_sub_cancel_left, ← norm_iteratedFDerivWithin_one _ (uR x hx)]
    exact (bψ 1 (by norm_num) x hx).trans (by linarith)) (continuousOn_id.add a1) mf fun p hp => (a2 p hp).2.2.1
  have sk : ContDiffOn ℝ 4 k (unitRing half) := contDiff_snd.comp_contDiffOn ((contDiffOn_infty.mp sG 4).comp ((contDiffOn_id.const_smul R).prodMk sg) mT)
  have sH : ContDiffOn ℝ 4 (fun p => k (p + ξ p)) (midRing half) := sk.comp sf mf
  have bH : ∀ j ≤ 4, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j (fun p => k (p + ξ p)) p‖ ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * κ := fun j hj p hp => (a6 j hj p hp).trans c3
  refine ⟨ξ, fun p => k (p + ξ p), a1, fun p hp => ?_, a3, fun j hj p hp => (a4 j hj p hp).trans c2, sH, bH, within_of_interior (n := 4) uM (side_closure half oM) sH bH⟩
  obtain ⟨h1, h2, h3, h4⟩ := a2 p hp
  rw [eψ] at h3
  have h5 : P (R • (p + ξ p), g (p + ξ p)) = R • p := by
    have := congrArg (fun z : ℂ => R • z) h3
    simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using this
  refine ⟨h1, mT _ h1, h2.trans c1, Prod.ext h5 rfl, fun x hx hd he => h4 x hx hd ?_⟩
  rw [eψ, show P (R • x, g x) = R • p from he, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

theorem within_mul_four {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : UniqueDiffOn ℝ s) {f g : E → ℝ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (cf : ContDiffOn ℝ 4 f s) (cg : ContDiffOn ℝ 4 g s) (bf : ∀ j ≤ 4, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M) (bg : ∀ j ≤ 4, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ N) :
    ∀ j ≤ 4, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j (fun x => f x * g x) s x‖ ≤ 16 * M * N := fun j hj x hx => by
  refine (norm_iteratedFDerivWithin_mul_le (N := 4) cf cg hs hx (by exact_mod_cast hj)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * N := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
        exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i (hi'.trans hj) x hx) (by positivity)) (bg (j - i) (by omega) x hx) (norm_nonneg _) (by positivity)
    _ = 2 ^ j * M * N := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2 ^ 4 * M * N := by gcongr; norm_num
    _ = _ := by norm_num

theorem blend_within_four {χ : ℂ → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (half : Bool) (a h : ℂ → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
    ContDiffOn ℝ 4 a (unitRing half) → (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j a (unitRing half) w‖ ≤ M) →
    ContDiffOn ℝ 4 h (outerRing half) → (∀ j ≤ 4, ∀ w ∈ outerRing half, ‖iteratedFDerivWithin ℝ j h (outerRing half) w‖ ≤ N) →
    ContDiffOn ℝ 4 (fun w => χ w * a w + (1 - χ w) * h w) (unitRing half) ∧
      ∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => χ w * a w + (1 - χ w) * h w) (unitRing half) w‖ ≤ C * (M + N) := by
  obtain ⟨D₁, hD₁, d₁⟩ := smooth_ball sχ 4 2
  obtain ⟨D₂, hD₂, d₂⟩ := smooth_ball (contDiff_const.sub sχ : ContDiff ℝ ∞ fun w => 1 - χ w) 4 2
  refine ⟨16 * D₁ + 16 * D₂, by linarith, fun half a h M N hM hN ca ba ch bh => ?_⟩
  have uR := unitRing_unique half
  have uO := outerRing_unique half
  have cχ {s : Set ℂ} : ContDiffOn ℝ 4 χ s := (contDiff_infty.mp sχ 4).contDiffOn
  have cχ' {s : Set ℂ} : ContDiffOn ℝ 4 (fun w => 1 - χ w) s := contDiffOn_const.sub cχ
  have c1 := cχ.mul ca
  have b1 := within_mul_four uR (by linarith) hM cχ ca (fun j hj w hw => d₁ _ uR j hj w hw hw.2.2.le) ba
  -- the outer part
  let g : ℂ → ℝ := fun w => (1 - χ w) * h w
  have c2 : ContDiffOn ℝ 4 g (outerRing half) := cχ'.mul ch
  have b2 := within_mul_four uO (by linarith) hN cχ' ch (fun j hj w hw => d₂ _ uO j hj w hw hw.2.2.le) bh
  have near (w : ℂ) (hw : ‖w‖ < 6 / 5) : g =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with y hy
    have hy : ‖y‖ < 6 / 5 := hy
    simp only [g, χ1 y hy.le, sub_self, zero_mul]
  have e1 : outerRing half = unitRing half ∩ {w | 11 / 10 < ‖w‖ ∧ ‖w‖ < 2} := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith, h3⟩, h2, h3⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have c3 : ContDiffOn ℝ 4 g (unitRing half) := fun w hw => by
    rcases lt_or_ge ‖w‖ (6 / 5) with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (near w h)).contDiffWithinAt
    · have m : w ∈ outerRing half := ⟨hw.1, by linarith, hw.2.2⟩
      have := c2 w m
      rw [e1] at this
      exact (contDiffWithinAt_inter (outerRing_open.mem_nhds m.2)).mp this
  have b3 : ∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j g (unitRing half) w‖ ≤ 16 * D₂ * N := fun j hj w hw => by
    rcases lt_or_ge ‖w‖ (6 / 5) with h | h
    · rw [((near w h).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq (near w h).self_of_nhds j, iteratedFDerivWithin_fun_zero]
      simp only [Pi.zero_apply, norm_zero]; positivity
    · have m : w ∈ outerRing half := ⟨hw.1, by linarith, hw.2.2⟩
      have := b2 j hj w m
      rwa [e1, iteratedFDerivWithin_inter_open outerRing_open m.2] at this
  refine ⟨c1.add c3, fun j hj w hw => (within_add uR c1 c3 b1 b3 j hj w hw).trans ?_⟩
  have h1 : 0 ≤ D₁ * N := by positivity
  have h2 : 0 ≤ D₂ * M := by positivity
  nlinarith

theorem within_dilate_four {s t : Set ℂ} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {f : ℂ → ℝ} {q N : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hN : 0 ≤ N) (m : MapsTo (fun w : ℂ => q • w) s t)
    (cf : ContDiffOn ℝ 4 f t) (bf : ∀ j ≤ 4, ∀ w ∈ t, ‖iteratedFDerivWithin ℝ j f t w‖ ≤ N) :
    ContDiffOn ℝ 4 (fun w => f (q • w)) s ∧ ∀ j ≤ 4, ∀ w ∈ s, ‖iteratedFDerivWithin ℝ j (fun w => f (q • w)) s w‖ ≤ 24 * N := by
  have cq : ContDiff ℝ 4 fun w : ℂ => q • w := contDiff_id.const_smul q
  refine ⟨cf.comp cq.contDiffOn m, fun j hj w hw => ?_⟩
  have nL : ‖q • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact (mul_le_mul hq1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := 4) cf cq.contDiffOn (by exact_mod_cast hj) ht hs m hw (C := N) (D := 1) (fun a ha => bf a (ha.trans hj) _ (m hw)) (fun a h1 ha => by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (cq.contDiffAt.of_le (by exact_mod_cast ha.trans hj)) hw, one_pow]
    have := affine_jets_one (q • ContinuousLinearMap.id ℝ ℂ) nL 0 w a h1
    simpa only [zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply] using this)
  refine h.trans ?_
  have f6 : (j.factorial : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_right f6 hN

theorem outer_graph_height_four (half : Bool) {r K : ℝ} {M : ℕ → ℝ} (hr : 0 < r) (hM : ∀ n, 0 ≤ M n) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T : V → V) (B f : ℂ → ℝ) (R κ : ℝ), TubeBounds half T r M → MapsTo (fun y => (T y).1) (tube half r) (side half) →
      (∀ y ∈ tube half r, ‖T y‖ ≤ 2 * ‖y‖) → ContDiffOn ℝ ∞ B (side half ∩ ball 0 r) → (∀ j ≤ 5, ∀ x ∈ side half ∩ ball 0 r, ‖iteratedFDerivWithin ℝ j B (side half ∩ ball 0 r) x‖ ≤ K) →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube half (r / 4) → (T (x, 0)).2 = B (T (x, 0)).1) → 0 < R → R ≤ ρ₀ → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 4 f (unitRing half) → (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j f (unitRing half) w‖ ≤ κ) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (Jets.midRing half) ∧
        (∀ p ∈ Jets.midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ C * (R + κ ^ 2 / R) ∧ T (R • (p + ξ p), f (p + ξ p)) = (R • p, B (R • p) + H p) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (T (R • x, f x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 4 H (Jets.midRing half) ∧ (∀ j ≤ 4, ∀ p ∈ interior (Jets.midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 4, ∀ p ∈ Jets.midRing half, ‖iteratedFDerivWithin ℝ j H (Jets.midRing half) p‖ ≤ C * κ := by
  let s := min (r / 4) 1
  have hs : 0 < s := by positivity
  have s4 : s ≤ r / 4 := min_le_left _ _
  have sr : s ≤ r := by linarith
  let D := 1 + M 5
  have D1 : 1 ≤ D := le_add_of_nonneg_right (hM 5)
  let K' := M 5 + (M 5 + 120 * K * D ^ 5)
  have hK' : 0 ≤ K' := by have := hM 5; positivity
  obtain ⟨ρ₀, C, hρ₀, hC, main⟩ := tube_graph_height_four half hs (min_le_right _ _) hK'
  refine ⟨min (min ρ₀ 1) (r / 8), C, by positivity, hC, ?_⟩
  intro T B f R κ hT mT nT sB bB zB hR hRρ hκ hκρ hκR sf bf
  have hTs := hT.mono hs sr
  have us := tube_unique half s
  let S := side half ∩ ball (0 : ℂ) r
  have uS : UniqueDiffOn ℝ S := (side_unique half).inter isOpen_ball
  have mS : MapsTo (fun y => (T y).1) (tube half s) S := fun y hy => by
    have hy' := tube_mono half sr hy
    refine ⟨mT hy', mem_ball_zero_iff.mpr ?_⟩
    have h1 := nT y hy'
    have h2 := mem_ball_zero_iff.mp hy.2
    linarith [norm_fst_le (T y)]
  let G : V → V := fun y => ((T y).1, (T y).2 - B (T y).1)
  have s1 : ContDiffOn ℝ ∞ (fun y => (T y).1) (tube half s) := contDiff_fst.comp_contDiffOn hTs.smooth
  have s2 : ContDiffOn ℝ ∞ (fun y => (T y).2) (tube half s) := contDiff_snd.comp_contDiffOn hTs.smooth
  have s3 : ContDiffOn ℝ ∞ (fun y => B (T y).1) (tube half s) := sB.comp s1 mS
  have sG : ContDiffOn ℝ ∞ G (tube half s) := s1.prodMk (s2.sub s3)
  have b1 (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j (fun y => (T y).1) (tube half s) y‖ ≤ M 5 := by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((hTs.smooth y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) us hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans (hTs.bound 5 j hj y hy)
  have b2 (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j (fun y => (T y).2) (tube half s) y‖ ≤ M 5 := by
    have h := (ContinuousLinearMap.snd ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((hTs.smooth y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) us hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))).trans (hTs.bound 5 j hj y hy)
  have b3 (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j (fun y => B (T y).1) (tube half s) y‖ ≤ 120 * K * D ^ 5 := by
    have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := ∞) sB s1 (by exact_mod_cast le_top) uS us mS hy (C := K) (D := D) (fun a ha => bB a (ha.trans hj) _ (mS hy))
      (fun a h1 ha => ((b1 a (ha.trans hj) y hy).trans (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ D1 (by omega)))
    refine h.trans ?_
    have f : (j.factorial : ℝ) ≤ 120 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
    exact mul_le_mul (mul_le_mul_of_nonneg_right f hK) (pow_le_pow_right₀ D1 hj) (by positivity) (by positivity)
  have bG (j : ℕ) (hj : j ≤ 5) (y) (hy : y ∈ tube half s) : ‖iteratedFDerivWithin ℝ j G (tube half s) y‖ ≤ K' := by
    have cj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e1 : iteratedFDerivWithin ℝ j G (tube half s) y = _ := iteratedFDerivWithin_prodMk ((s1 y hy).of_le cj) (((s2.sub s3) y hy).of_le cj) us hy le_rfl
    have e2 : iteratedFDerivWithin ℝ j (fun y => (T y).2 - B (T y).1) (tube half s) y = _ := iteratedFDerivWithin_sub_apply ((s2 y hy).of_le cj) ((s3 y hy).of_le cj) us hy
    rw [e1, ContinuousMultilinearMap.opNorm_prod]
    have p0 : 0 ≤ 120 * K * D ^ 5 := by positivity
    refine max_le ((b1 j hj y hy).trans (by simp only [K']; linarith [hM 5])) ?_
    change ‖iteratedFDerivWithin ℝ j (fun y => (T y).2 - B (T y).1) (tube half s) y‖ ≤ K'
    rw [e2]
    exact (norm_sub_le _ _).trans ((add_le_add (b2 j hj y hy) (b3 j hj y hy)).trans (by simp only [K']; linarith [hM 5]))
  have m0 : (0 : V) ∈ tube half s := zero_mem_tube half hs
  have G0 : G 0 = 0 := by
    have h := zB 0 (zero_mem_tube half (by positivity))
    have h0 : T ((0 : ℂ), (0 : ℝ)) = 0 := hT.zero
    rw [h0] at h
    simp only [G, hT.zero]
    exact Prod.ext rfl (sub_eq_zero.mpr h)
  have dG : fderivWithin ℝ (fun y => (G y).1) (tube half s) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ := by
    have h : HasFDerivWithinAt T (ContinuousLinearMap.id ℝ V) (tube half s) 0 := by rw [← hTs.deriv]; exact (hTs.smooth.differentiableOn (by simp) 0 m0).hasFDerivWithinAt
    exact h.fst.fderivWithin (us 0 m0)
  have m1 : min (min ρ₀ 1) (r / 8) ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min ρ₀ 1) (r / 8) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have z0 : ∀ w ∈ interior (unitRing half), (G (R • w, (0 : ℝ))).2 = 0 := fun w hw => by
    have h := interior_subset hw
    refine sub_eq_zero.mpr (zB (R • w) ⟨⟨by rw [Complex.real_smul]; exact side_smul hR.le h.1, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt ?_ (by simpa using hr))⟩)
    change ‖R • w‖ < r / 4
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    have h2 := h.2.2
    have h3 := hRρ.trans (min_le_right _ _)
    nlinarith
  obtain ⟨ξ, H, a1, a2, -, -, a5, a6⟩ := main G R κ κ f (fun _ => 0) sG bG G0 dG (fun h y hy h0 => hTs.edge h y hy h0) hR (hRρ.trans m1) hκ.le (hκρ.trans m1)
    (hκR.trans (mul_le_mul_of_nonneg_right m1 hR.le)) hκ (hκρ.trans m2) sf bf contDiffOn_const
    (fun j _ w _ => by
      have : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : ℝ)) w = 0 := by simp
      rw [this, norm_zero]; exact hκ.le)
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      simp only [sub_zero]
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique half) ((sf.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact bf j hj w (interior_subset hw))
    z0
  · refine ⟨ξ, H, a1, fun p hp => ?_, a5, a6⟩
    obtain ⟨c1, -, c3, c4, c5⟩ := a2 p hp
    have e1 : (T (R • (p + ξ p), f (p + ξ p))).1 = R • p := congrArg Prod.fst c4
    have e2 : (T (R • (p + ξ p), f (p + ξ p))).2 - B (T (R • (p + ξ p), f (p + ξ p))).1 = H p := congrArg Prod.snd c4
    rw [e1] at e2
    exact ⟨c1, c3, Prod.ext e1 (by change _ = B (R • p) + H p; linarith), c5⟩

theorem blended_height_four (half : Bool) {χ : ℂ → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) {r r₁ r₂ K : ℝ} {M N : ℕ → ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hM : ∀ n, 0 ≤ M n) (hN : ∀ n, 0 ≤ N n) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T G : V → V) (B a F o g : ℂ → ℝ) (R μ κ : ℝ), TubeBounds half T r M → TubeInverse half T G r₁ r₂ →
      (∀ n, ∀ j ≤ n, ∀ y ∈ tube half r₁, ‖iteratedFDerivWithin ℝ j G (tube half r₁) y‖ ≤ N n) → MapsTo (fun y => (T y).1) (tube half r) (side half) →
      (∀ y ∈ tube half r, ‖T y‖ ≤ 2 * ‖y‖) → ContDiffOn ℝ ∞ B (side half ∩ ball 0 r) → (∀ j ≤ 5, ∀ x ∈ side half ∩ ball 0 r, ‖iteratedFDerivWithin ℝ j B (side half ∩ ball 0 r) x‖ ≤ K) →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube half (r / 4) → (T (x, 0)).2 = B (T (x, 0)).1) → (∀ w ∈ unitRing half, (G (R • w, B (R • w))).2 = 0) →
      0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 4 (fun w => B (R • w)) (unitRing half) → (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => B (R • w)) (unitRing half) w‖ ≤ μ) →
      ContDiffOn ℝ 4 a (unitRing half) → (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j a (unitRing half) w‖ ≤ κ) →
      ContDiffOn ℝ 4 (fun w => F ((5 / 4 * R) • w)) (unitRing half) →
      (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => F ((5 / 4 * R) • w)) (unitRing half) w‖ ≤ κ) →
      (∀ w ∈ outerRing half, ∃ x ∈ side half, ‖x - R • w‖ ≤ R / 10 ∧ T (x, F x) = (R • w, o w)) →
      (∀ w ∈ unitRing half, g w = χ w * (B (R • w) + a w) + (1 - χ w) * o w) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (midRing half) ∧
        (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ C * (R + (μ + κ) ^ 2 / R) ∧ T (R • p, H p) = (R • (p + ξ p), g (p + ξ p)) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (G (R • x, g x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 4 H (midRing half) ∧ (∀ j ≤ 4, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 4, ∀ p ∈ midRing half, ‖iteratedFDerivWithin ℝ j H (midRing half) p‖ ≤ C * κ := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, outer⟩ := outer_graph_height_four half hr hM hK
  obtain ⟨C₂, hC₂, blend⟩ := blend_within_four sχ χ1
  let s := min r₁ 1
  have hs : 0 < s := lt_min hr₁ one_pos
  have s1 : s ≤ r₁ := min_le_left _ _
  obtain ⟨ρ₂, C₃, hρ₂, hC₃, height⟩ := tube_graph_height_four half hs (min_le_right _ _) (hN 5)
  -- the constant for the difference to the base
  let L := C₂ * (1 + 24 * C₁)
  have hL : 1 ≤ L := by
    have : 1 ≤ 1 + 24 * C₁ := by linarith
    exact one_le_mul_of_one_le_of_one_le hC₂ this
  let ρ₀ := min (ρ₁ / 2) (min (ρ₂ / (4 * L ^ 2)) (1 / (4 * L ^ 2)))
  refine ⟨ρ₀, C₃ * L ^ 2, by positivity, by positivity, ?_⟩
  intro T G B a F o g R μ κ hT hG bG mT nT sB bB zB zG hR hRρ hμ hμρ hμR hκ hκρ hκR cb bb ca ba cF bF ho hg
  have L2 : L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
  have p1 : ρ₀ ≤ ρ₁ / 2 := min_le_left _ _
  have p2 : ρ₀ ≤ ρ₂ / (4 * L ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have p3 : ρ₀ ≤ 1 / (4 * L ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have q2 : 4 * L ^ 2 * ρ₀ ≤ ρ₂ := by rw [le_div_iff₀ (by positivity)] at p2; linarith
  have q3 : 4 * L ^ 2 * ρ₀ ≤ 1 := by rw [le_div_iff₀ (by positivity)] at p3; linarith
  have ρ0 : 0 < ρ₀ := by positivity
  have R1 : 0 < 5 / 4 * R := by positivity
  obtain ⟨ξ₁, H₁, -, d2, d3, -, d5⟩ := outer T B (fun w => F ((5 / 4 * R) • w)) (5 / 4 * R) κ hT mT nT sB bB zB R1 (by linarith) hκ (by linarith) (by nlinarith) cF bF
  -- the outer graph
  let h : ℂ → ℝ := fun w => H₁ ((4 / 5 : ℝ) • w)
  have mO : MapsTo (fun w : ℂ => (4 / 5 : ℝ) • w) (outerRing half) (midRing half) := fun w hw => by
    refine ⟨by change (4 / 5 : ℝ) • w ∈ side half; rw [Complex.real_smul]; exact side_smul (by norm_num) hw.1, ?_⟩
    have n : ‖(4 / 5 : ℝ) • w‖ = 4 / 5 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := hw.2.1
    have h2 := hw.2.2
    change 13 / 20 < ‖(4 / 5 : ℝ) • w‖ ∧ ‖(4 / 5 : ℝ) • w‖ < 37 / 20
    rw [n]; constructor <;> linarith
  have oM : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have uM : UniqueDiffOn ℝ (midRing half) := (side_unique half).inter oM
  obtain ⟨ch, bh⟩ := within_dilate_four (outerRing_unique half) uM (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num) (by positivity) mO d3 d5
  have eo (w) (hw : w ∈ outerRing half) : o w = B (R • w) + h w := by
    obtain ⟨x, hx, hd, he⟩ := ho w hw
    obtain ⟨-, -, e1, e2⟩ := d2 _ (mO hw)
    have k1 : (5 / 4 * R) • ((4 / 5 : ℝ) • w) = R • w := by rw [smul_smul]; congr 1; ring
    let y : ℂ := (5 / 4 * R)⁻¹ • x
    have k2 : (5 / 4 * R) • y = x := by simp only [y]; rw [smul_smul, mul_inv_cancel₀ R1.ne', one_smul]
    have hy : y ∈ side half := by simp only [y]; rw [Complex.real_smul]; exact side_smul (by positivity) hx
    have dy : ‖y - (4 / 5 : ℝ) • w‖ ≤ 1 / 10 := by
      have : (5 / 4 * R) • (y - (4 / 5 : ℝ) • w) = x - R • w := by rw [smul_sub, k2, k1]
      have n := congrArg norm this
      rw [norm_smul, Real.norm_of_nonneg R1.le] at n
      have : 5 / 4 * R * ‖y - (4 / 5 : ℝ) • w‖ ≤ R / 10 := by rw [n]; exact hd
      by_contra hc
      have := mul_lt_mul_of_pos_left (not_le.mp hc) R1
      linarith
    have := e2 y hy dy (by rw [k2, he, k1])
    rw [← this] at e1
    simp only [k2, k1, he] at e1
    exact congrArg Prod.snd e1
  obtain ⟨cδ, bδ⟩ := blend half a h κ (24 * (C₁ * κ)) hκ.le (by positivity) ca ba ch bh
  have Lκ : C₂ * (κ + 24 * (C₁ * κ)) = L * κ := by simp only [L]; ring
  rw [Lκ] at bδ
  let δ : ℂ → ℝ := fun w => χ w * a w + (1 - χ w) * h w
  have eg (w) (hw : w ∈ unitRing half) : g w = B (R • w) + δ w := by
    rw [hg w hw]
    rcases le_or_gt ‖w‖ (6 / 5) with h1 | h1
    · simp only [δ, χ1 w h1]; ring
    · rw [eo w ⟨hw.1, by linarith, hw.2.2⟩]; simp only [δ]; ring
  have uR := unitRing_unique half
  have cg : ContDiffOn ℝ 4 g (unitRing half) := (cb.add cδ).congr eg
  have bg : ∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j g (unitRing half) w‖ ≤ μ + L * κ := fun j hj w hw => by
    rw [iteratedFDerivWithin_congr eg hw]
    exact within_add uR cb cδ bb bδ j hj w hw
  have hG' : tube half s ⊆ tube half r₁ := tube_mono half s1
  have e1 : tube half s = tube half r₁ ∩ ball 0 s := by
    rw [tube, tube, inter_assoc, inter_eq_self_of_subset_right (ball_subset_ball s1)]
  have Lκ0 : 0 < L * κ := by positivity
  have t1 : L * κ ≤ L * ρ₀ := mul_le_mul_of_nonneg_left hκρ (by linarith)
  have t2 : L * ρ₀ ≤ L ^ 2 * ρ₀ := mul_le_mul_of_nonneg_right L2 ρ0.le
  have t3 : ρ₀ ≤ L ^ 2 * ρ₀ := le_mul_of_one_le_left ρ0.le (hL.trans L2)
  have sq : (μ + L * κ) ^ 2 ≤ ρ₂ * R := by
    have h1 : (μ + L * κ) ^ 2 ≤ 2 * μ ^ 2 + 2 * L ^ 2 * κ ^ 2 := by nlinarith [sq_nonneg (μ - L * κ)]
    have h2 : 2 * L ^ 2 * κ ^ 2 ≤ 2 * L ^ 2 * (ρ₀ * R) := mul_le_mul_of_nonneg_left hκR (by positivity)
    have h3 : ρ₀ * R ≤ L ^ 2 * ρ₀ * R := mul_le_mul_of_nonneg_right t3 hR.le
    have h4 : 4 * L ^ 2 * ρ₀ * R ≤ ρ₂ * R := mul_le_mul_of_nonneg_right q2 hR.le
    linarith
  obtain ⟨ξ, H, a1, a2, -, -, a5, a6, a7⟩ := height G R (μ + L * κ) (L * κ) g (fun w => B (R • w)) (hG.smooth.mono hG')
    (fun j hj y hy => by rw [e1, iteratedFDerivWithin_inter_open isOpen_ball hy.2]; exact bG 5 j hj y (hG' hy)) hG.zero
    (by rw [e1, fderivWithin_inter (isOpen_ball.mem_nhds (mem_ball_self hs))]; exact hG.deriv) (fun h y hy h0 => hG.edge h y (hG' hy) h0) hR (by linarith) (by positivity) (by linarith) sq Lκ0 (by linarith)
    cg bg (cb.mono interior_subset)
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cb.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact (bb j hj w (interior_subset hw)).trans (by linarith))
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      have ev : (fun w => g w - B (R • w)) =ᶠ[𝓝 w] δ := by
        filter_upwards [hn] with y hy
        rw [eg y hy, add_sub_cancel_left]
      rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds, ← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cδ.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact bδ j hj w (interior_subset hw))
    (fun w hw => zG w (interior_subset hw))
  have c0 : C₃ * (L * κ) ≤ C₃ * L ^ 2 * κ := by
    rw [mul_assoc C₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 hκ.le) hC₃
  refine ⟨ξ, H, a1, fun p hp => ?_, a5, fun j hj p hp => (a6 j hj p hp).trans c0, fun j hj p hp => (a7 j hj p hp).trans c0⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := a2 p hp
  refine ⟨b1, b3.trans ?_, by rw [← b4]; exact (hG.right _ (hG' b2)).2, b5⟩
  rw [mul_assoc C₃]
  refine mul_le_mul_of_nonneg_left ?_ hC₃
  have k1 : (μ + L * κ) ^ 2 ≤ L ^ 2 * (μ + κ) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := le_mul_of_one_le_left hμ hL
    linarith
  have k2 : R ≤ L ^ 2 * R := le_mul_of_one_le_left hR.le (hL.trans L2)
  calc R + (μ + L * κ) ^ 2 / R ≤ L ^ 2 * R + L ^ 2 * (μ + κ) ^ 2 / R := add_le_add k2 (div_le_div_of_nonneg_right k1 hR.le)
    _ = _ := by ring

theorem middle_ring_four {r₀ K R : ℝ} {B : ℝ × ℝ → ℝ} (h : MiddleJets r₀ K B) (hK : 0 ≤ K) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 2 * R ≤ r₀) (half : Bool) :
    ContDiffOn ℝ 4 (fun w => pull B (R • w)) (unitRing half) ∧ ∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => pull B (R • w)) (unitRing half) w‖ ≤ 4 * K * R ^ 2 := by
  have r0 : 0 < r₀ := by linarith
  have nz {w : ℂ} (hw : w ∈ unitRing half) : ‖R • w‖ ≤ 2 * R ∧ ‖R • w‖ < r₀ := by
    have h2 := hw.2.2
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    constructor <;> nlinarith
  have sB {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ContDiffAt ℝ ∞ B x := h.smooth.contDiffAt (isOpen_ball.mem_nhds hx)
  have slope {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ‖fderiv ℝ B x‖ ≤ K * ‖x‖ := by
    have h := (convex_ball (0 : ℝ × ℝ) r₀).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ B) (C := K)
      (fun y hy => ((sB hy).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))).differentiableAt (by simp))
      (fun y hy => by have := h.jets 2 (by norm_num) y hy; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this) (mem_ball_self r0) hx
    rwa [‹MiddleJets r₀ K B›.slope, sub_zero, sub_zero] at h
  have value {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ‖B x‖ ≤ K * ‖x‖ * ‖x‖ := by
    have sub : closedBall (0 : ℝ × ℝ) ‖x‖ ⊆ ball 0 r₀ := closedBall_subset_ball (mem_ball_zero_iff.mp hx)
    have h := (convex_closedBall (0 : ℝ × ℝ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := B) (C := K * ‖x‖)
      (fun y hy => (sB (sub hy)).differentiableAt (by simp)) (fun y hy => (slope (sub hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hK))
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    rwa [‹MiddleJets r₀ K B›.value, sub_zero, sub_zero] at h
  have sg (w : ℂ) (hw : w ∈ unitRing half) : ContDiffAt ℝ ∞ (fun w : ℂ => pull B (R • w)) w :=
    ContDiffAt.comp w (g := pull B) (f := fun w : ℂ => R • w) (h.pull_at (nz hw).2) (contDiffAt_id.const_smul R)
  have three : (4 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤)
  refine ⟨fun w hw => ((sg w hw).of_le three).contDiffWithinAt, fun j hj w hw => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique half) ((sg w hw).of_le (by exact_mod_cast le_top)) hw]
  refine (dilate_jet_apply (pull B) w hR j).trans ((mul_le_mul_of_nonneg_left (pull_jet B (R • w) j) (by positivity)).trans ?_)
  have nx := (plane_norm (R • w)).trans (nz hw).1
  have hx : ((R • w).re, (R • w).im) ∈ ball (0 : ℝ × ℝ) r₀ := mem_ball_zero_iff.mpr ((plane_norm _).trans_lt (nz hw).2)
  have base : 0 ≤ K * R ^ 2 := by positivity
  rcases j with _ | _ | j
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    refine (value hx).trans ?_
    calc _ ≤ K * (2 * R) * (2 * R) := by gcongr
      _ = _ := by ring
  · rw [zero_add, pow_one, norm_iteratedFDeriv_one]
    calc _ ≤ R * (K * (2 * R)) := mul_le_mul_of_nonneg_left ((slope hx).trans (mul_le_mul_of_nonneg_left nx hK)) hR.le
      _ ≤ _ := by nlinarith
  · calc _ ≤ R ^ 2 * K := mul_le_mul (pow_le_pow_of_le_one hR.le hR1 (by omega)) (h.jets _ (by omega) _ hx) (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith

theorem centre_height_four (half : Bool) {χ : ℂ → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) {r r₀ r₁ r₂ K : ℝ} {M N : ℕ → ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hM : ∀ n, 0 ≤ M n) (hN : ∀ n, 0 ≤ N n) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T G : V → V) (B : ℝ × ℝ → ℝ) (a F : ℂ → ℝ) (R κ : ℝ), TubeBounds half T r M → TubeInverse half T G r₁ r₂ →
      (∀ n, ∀ j ≤ n, ∀ y ∈ tube half r₁, ‖iteratedFDerivWithin ℝ j G (tube half r₁) y‖ ≤ N n) → MapsTo (fun y => (T y).1) (tube half r) (side half) → MiddleJets r₀ K B →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube half r → ‖(T (x, 0)).1‖ < r₀ → (T (x, 0)).2 = pull B (T (x, 0)).1) → 0 < R → R ≤ ρ₀ → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 4 a (unitRing half) → (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j a (unitRing half) w‖ ≤ κ) →
      ContDiffOn ℝ 4 (fun w => F ((5 / 4 * R) • w)) (unitRing half) →
      (∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => F ((5 / 4 * R) • w)) (unitRing half) w‖ ≤ κ) →
      ∃ (o : ℂ → ℝ) (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContDiffOn ℝ 4 o (outerRing half) ∧
        (∀ w ∈ outerRing half, (∃ x ∈ side half, ‖x - R • w‖ ≤ R / 10 ∧ T (x, F x) = (R • w, o w)) ∧
          ∀ x ∈ side half, ‖x - R • w‖ ≤ R / 10 → (T (x, F x)).1 = R • w → (T (x, F x)).2 = o w) ∧
        let g := fun w => χ w * (pull B (R • w) + a w) + (1 - χ w) * o w
        ContinuousOn ξ (midRing half) ∧
        (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ C * (R + κ ^ 2 / R) ∧ T (R • p, H p) = (R • (p + ξ p), g (p + ξ p)) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (G (R • x, g x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 4 H (midRing half) ∧ (∀ j ≤ 4, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 4, ∀ p ∈ midRing half, ‖iteratedFDerivWithin ℝ j H (midRing half) p‖ ≤ C * κ := by
  -- the common radius
  let q := min (min r r₀) (min 1 (1 / (M 2 + 1)))
  have M2 := hM 2
  have hq : 0 < q := by positivity
  have q1 : q ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : q ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : q ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have q4 : M 2 * q ≤ 1 := by
    have h : q ≤ 1 / (M 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, outer⟩ := outer_graph_height_four half hq hM hK
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, blend⟩ := blended_height_four half sχ χ1 (r₂ := r₂) hq hr₁ hM hN hK
  let m := min ρ₁ 1
  have hm : 0 < m := lt_min hρ₁ one_pos
  let ρ₀ := min (min (min (ρ₁ / 2) (ρ₂ / (4 * K + 1) ^ 2)) (min (q / 32) (r₂ / 8))) (min (min ρ₂ (1 / 2)) (1 / (50 * (C₁ + 1))))
  have hρ₀ : 0 < ρ₀ := by positivity
  refine ⟨ρ₀, C₂ * (2 * (4 * K) ^ 2 + 2), hρ₀, by positivity, ?_⟩
  intro T G B a F R κ hT hG bG mT hB base hR hRρ hκ hκρ hκR ca ba cF bF
  have l := le_refl ρ₀
  simp only [ρ₀, le_min_iff] at l
  change (((ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ (ρ₀ ≤ _ ∧ ρ₀ ≤ _) ∧ ρ₀ ≤ _) at l
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7⟩ := l
  have hT' := hT.mono hq q1
  have mT' : MapsTo (fun y => (T y).1) (tube half q) (side half) := fun y hy => mT (tube_mono half q1 hy)
  have nT (y) (hy : y ∈ tube half q) : ‖T y‖ ≤ 2 * ‖y‖ := by
    have h1 := tube_second hT' hq M2 hy
    have h2 : M 2 * ‖y‖ ^ 2 ≤ ‖y‖ := by
      have : M 2 * ‖y‖ ≤ 1 := (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy.2).le M2).trans q4
      calc M 2 * ‖y‖ ^ 2 = M 2 * ‖y‖ * ‖y‖ := by ring
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := one_mul _
    have h3 := norm_le_norm_add_norm_sub y (T y)
    rw [norm_sub_rev] at h3
    linarith
  have zero_norm (x : ℂ) : ‖((x, 0) : V)‖ = ‖x‖ := by rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
  have zB (x : ℂ) (hx : (x, (0 : ℝ)) ∈ tube half (q / 4)) : (T (x, 0)).2 = pull B (T (x, 0)).1 := by
    have hx' : (x, (0 : ℝ)) ∈ tube half q := tube_mono half (by linarith) hx
    refine base x (tube_mono half q1 hx') ?_
    have := (norm_fst_le _).trans (nT _ hx')
    have h2 := mem_ball_zero_iff.mp hx.2
    linarith
  obtain ⟨sB, bB⟩ := hB.within q2 half
  -- the points of the base over the ring
  have zG (w) (hw : w ∈ unitRing half) : (G (R • w, pull B (R • w))).2 = 0 := by
    have w1 := hw.2.1
    have w2 := hw.2.2
    have hR₂ : 0 < ‖w‖ * R := by have : 0 < ‖w‖ := by linarith
                                 positivity
    have R₂1 : ‖w‖ * R ≤ 2 * R := mul_le_mul_of_nonneg_right w2.le hR.le
    have m1 : m ≤ 1 := min_le_right _ _
    have m2 : m ≤ ρ₁ := min_le_left _ _
    let κ₂ := ‖w‖ * R * m
    have hκ₂ : 0 < κ₂ := by positivity
    have k1 : κ₂ ≤ m := mul_le_of_le_one_left hm.le (by linarith)
    have k2 : κ₂ ^ 2 ≤ ρ₁ * (‖w‖ * R) := by
      calc κ₂ ^ 2 = κ₂ * m * (‖w‖ * R) := by simp only [κ₂]; ring
        _ ≤ ρ₁ * (‖w‖ * R) := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hm.le (k1.trans m1)).trans m2) hR₂.le
    obtain ⟨ξ, H, -, h2, -⟩ := outer T (pull B) (fun _ => 0) (‖w‖ * R) κ₂ hT' mT' nT sB bB zB hR₂ (by linarith) hκ₂ (k1.trans m2) k2 contDiffOn_const fun j _ y _ => by
      rw [iteratedFDerivWithin_fun_zero]; simp only [Pi.zero_apply, norm_zero]; exact hκ₂.le
    let p : ℂ := ‖w‖⁻¹ • w
    have np : ‖p‖ = 1 := by simp only [p]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have hp : p ∈ midRing half := ⟨by simp only [p]; rw [Complex.real_smul]; exact side_smul (by positivity) hw.1, by rw [np]; norm_num, by rw [np]; norm_num⟩
    have ep : (‖w‖ * R) • p = R • w := by simp only [p]; rw [smul_smul]; congr 1; field_simp
    obtain ⟨u1, -, u3, -⟩ := h2 p hp
    rw [ep] at u3
    have nx : ‖(‖w‖ * R) • (p + ξ p)‖ < 4 * R := by
      rw [norm_smul, Real.norm_of_nonneg hR₂.le]
      calc _ < ‖w‖ * R * 2 := mul_lt_mul_of_pos_left u1.2.2 hR₂
        _ ≤ _ := by linarith
    have sx : (‖w‖ * R) • (p + ξ p) ∈ side half := by rw [Complex.real_smul]; exact side_smul hR₂.le u1.1
    have t1 : (((‖w‖ * R) • (p + ξ p), 0) : V) ∈ tube half (q / 4) := ⟨⟨sx, mem_univ _⟩, mem_ball_zero_iff.mpr (by rw [zero_norm]; linarith)⟩
    have t2 : (((‖w‖ * R) • (p + ξ p), 0) : V) ∈ tube half r₂ := ⟨⟨sx, mem_univ _⟩, mem_ball_zero_iff.mpr (by rw [zero_norm]; linarith)⟩
    have e1 := zB _ t1
    have e2 : T ((‖w‖ * R) • (p + ξ p), 0) = (R • w, pull B (R • w)) := by
      have f1 : (T ((‖w‖ * R) • (p + ξ p), 0)).1 = R • w := congrArg Prod.fst u3
      rw [f1] at e1
      exact Prod.ext f1 e1
    rw [← e2, (hG.left _ t2).2.1]
  -- the outer sheet
  have R1 : 0 < 5 / 4 * R := by positivity
  obtain ⟨ξ₁, H₁, -, d2, d3, -⟩ := outer T (pull B) (fun w => F ((5 / 4 * R) • w)) (5 / 4 * R) κ hT' mT' nT sB bB zB R1 (by linarith) hκ (by linarith) (by nlinarith) cF bF
  have mO (w) (hw : w ∈ outerRing half) : (4 / 5 : ℝ) • w ∈ midRing half := by
    refine ⟨by rw [Complex.real_smul]; exact side_smul (by norm_num) hw.1, ?_⟩
    have n : ‖(4 / 5 : ℝ) • w‖ = 4 / 5 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := hw.2.1
    have h2 := hw.2.2
    change 13 / 20 < ‖(4 / 5 : ℝ) • w‖ ∧ ‖(4 / 5 : ℝ) • w‖ < 37 / 20
    rw [n]; constructor <;> linarith
  have k1 (w : ℂ) : (5 / 4 * R) • ((4 / 5 : ℝ) • w) = R • w := by rw [smul_smul]; congr 1; ring
  let o : ℂ → ℝ := fun w => pull B (R • w) + H₁ ((4 / 5 : ℝ) • w)
  have small : C₁ * (5 / 4 * R + κ ^ 2 / (5 / 4 * R)) ≤ 2 / 25 := by
    have h1 : κ ^ 2 / (5 / 4 * R) ≤ ρ₀ := by rw [div_le_iff₀ R1]; nlinarith
    have h2 : 50 * (C₁ + 1) * ρ₀ ≤ 1 := by rw [le_div_iff₀ (by positivity)] at l7; linarith
    have h3 : C₁ * (5 / 4 * R + κ ^ 2 / (5 / 4 * R)) ≤ C₁ * (9 / 4 * ρ₀) := mul_le_mul_of_nonneg_left (by linarith) hC₁
    nlinarith
  have ho (w) (hw : w ∈ outerRing half) : (∃ x ∈ side half, ‖x - R • w‖ ≤ R / 10 ∧ T (x, F x) = (R • w, o w)) ∧
      ∀ x ∈ side half, ‖x - R • w‖ ≤ R / 10 → (T (x, F x)).1 = R • w → (T (x, F x)).2 = o w := by
    obtain ⟨e0, e1, e2, e3⟩ := d2 _ (mO w hw)
    rw [k1] at e2
    refine ⟨⟨_, by rw [Complex.real_smul]; exact side_smul R1.le e0.1, ?_, e2⟩, fun x hx hd he => ?_⟩
    · rw [smul_add, k1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg R1.le]
      calc _ ≤ 5 / 4 * R * (2 / 25) := mul_le_mul_of_nonneg_left (e1.trans small) R1.le
        _ = _ := by ring
    · let y : ℂ := (5 / 4 * R)⁻¹ • x
      have k2 : (5 / 4 * R) • y = x := by simp only [y]; rw [smul_smul, mul_inv_cancel₀ R1.ne', one_smul]
      have hy : y ∈ side half := by simp only [y]; rw [Complex.real_smul]; exact side_smul (by positivity) hx
      have dy : ‖y - (4 / 5 : ℝ) • w‖ ≤ 1 / 10 := by
        have : (5 / 4 * R) • (y - (4 / 5 : ℝ) • w) = x - R • w := by rw [smul_sub, k2, k1]
        have n := congrArg norm this
        rw [norm_smul, Real.norm_of_nonneg R1.le] at n
        have : 5 / 4 * R * ‖y - (4 / 5 : ℝ) • w‖ ≤ R / 10 := by rw [n]; exact hd
        by_contra hc
        have := mul_lt_mul_of_pos_left (not_le.mp hc) R1
        linarith
      have := e3 y hy dy (by rw [k2, he, k1])
      rw [← this, k2] at e2
      exact congrArg Prod.snd e2
  -- the interpolation
  have R11 : R ≤ 1 := by linarith
  obtain ⟨cb, bb⟩ := middle_ring_four hB hK hR R11 (by linarith) half
  let μ := 4 * K * R ^ 2
  have hμ : 0 ≤ μ := by positivity
  have l2' : (4 * K + 1) ^ 2 * ρ₀ ≤ ρ₂ := by rw [le_div_iff₀ (by positivity)] at l2; linarith
  have R2 : R ^ 2 ≤ R := by nlinarith
  have hμ1 : μ ≤ (4 * K + 1) ^ 2 * ρ₀ := by
    calc μ ≤ 4 * K * ρ₀ := mul_le_mul_of_nonneg_left (R2.trans hRρ) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hρ₀.le
  have hμ2 : μ ^ 2 ≤ ρ₂ * R := by
    calc μ ^ 2 = (4 * K) ^ 2 * R ^ 2 * R * R := by simp only [μ]; ring
      _ ≤ (4 * K) ^ 2 * 1 * ρ₀ * R := by gcongr; linarith
      _ ≤ (4 * K + 1) ^ 2 * ρ₀ * R := by rw [mul_one]; gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right l2' hR.le
  obtain ⟨ξ, H, c1, c2, c3, c4, c5⟩ := blend T G (pull B) a F o (fun w => χ w * (pull B (R • w) + a w) + (1 - χ w) * o w) R μ κ hT' hG bG mT' nT sB bB zB zG hR (hRρ.trans l5) hμ (hμ1.trans l2') hμ2
    hκ (hκρ.trans l5) (hκR.trans (mul_le_mul_of_nonneg_right l5 hR.le)) cb bb ca ba cF bF (fun w hw => (ho w hw).1) fun _ _ => rfl
  have cc : C₂ * κ ≤ C₂ * (2 * (4 * K) ^ 2 + 2) * κ := by
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂ ?_) hκ.le
    nlinarith [sq_nonneg (4 * K)]
  have so : ContDiffOn ℝ 4 o (outerRing half) := by
    have m : ContDiffOn ℝ 4 (fun w : ℂ => (4 / 5 : ℝ) • w) (outerRing half) := (contDiff_id.const_smul (4 / 5 : ℝ)).contDiffOn
    exact (cb.mono fun w hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩).add (d3.comp m mO)
  refine ⟨o, ξ, H, so, ho, c1, fun p hp => ?_, c3, fun j hj p hp => (c4 j hj p hp).trans cc, fun j hj p hp => (c5 j hj p hp).trans cc⟩
  obtain ⟨b1, b2, b3, b4⟩ := c2 p hp
  refine ⟨b1, b2.trans ?_, b3, b4⟩
  rw [mul_assoc C₂]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  have k3 : (μ + κ) ^ 2 / R ≤ 2 * (4 * K) ^ 2 * R + 2 * (κ ^ 2 / R) := by
    rw [div_le_iff₀ hR]
    have e : (2 * (4 * K) ^ 2 * R + 2 * (κ ^ 2 / R)) * R = 2 * (4 * K) ^ 2 * R ^ 2 + 2 * κ ^ 2 := by field_simp
    rw [e]
    have h1 : μ ^ 2 ≤ (4 * K) ^ 2 * R ^ 2 := by
      calc μ ^ 2 = (4 * K) ^ 2 * R ^ 2 * R ^ 2 := by simp only [μ]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (R2.trans R11)
    nlinarith [sq_nonneg (μ - κ)]
  have k4 : 0 ≤ κ ^ 2 / R := by positivity
  have k5 : 0 ≤ 2 * (4 * K) ^ 2 * (κ ^ 2 / R) := by positivity
  nlinarith


end Steklov.Realization.Nonlinear
