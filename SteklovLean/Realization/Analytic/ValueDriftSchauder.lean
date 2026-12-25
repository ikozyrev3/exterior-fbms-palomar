module

public import SteklovLean.Realization.Analytic.FilledNativeCorrectionJetEquation

@[expose] public section

/-! For lem:sheet, the height norm of particular solutions. The iterated estimate of `FilledStripSublinearSchauder` assumes
bounds for the gradient; near a hole the gradient of a particular solution is of size `1/r`. Here the gradient is interpolated
between the values and the second derivatives, so that only the values and the source enter. The exponent `α` of the iteration
is replaced by `β = (1 + α)/2`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_9ab6834f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Interpolation of the first derivative at the left end of a unit interval. -/
theorem abs_deriv_le_sqrt {f f' f'' : ℝ → ℝ} {x T K : ℝ} (hT : 0 < T) (hTK : T ≤ K)
    (h1 : ∀ s ∈ Icc x (x + 1), HasDerivWithinAt f (f' s) (Icc x (x + 1)) s)
    (h2 : ∀ s ∈ Icc x (x + 1), HasDerivWithinAt f' (f'' s) (Icc x (x + 1)) s)
    (hf : ∀ s ∈ Icc x (x + 1), |f s| ≤ T) (hf2 : ∀ s ∈ Icc x (x + 1), |f'' s| ≤ K) :
    |f' x| ≤ 3 * (T * (K / T) ^ (1 / 2 : ℝ)) := by
  have hK : 0 < K := hT.trans_le hTK
  set y := (K / T) ^ (1 / 2 : ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow ((one_le_div hT).mpr hTK) (by norm_num)
  have hy0 : 0 < y := by linarith
  have hyy : y * y = K / T := by
    rw [hy, ← Real.rpow_add (by positivity)]
    norm_num
  have hK' : K = T * (y * y) := by rw [hyy]; field_simp
  set h := y⁻¹ with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ hy1
  have hx : x ∈ Icc x (x + h) := ⟨le_rfl, by linarith⟩
  have hsub : Icc x (x + h) ⊆ Icc x (x + 1) := Icc_subset_Icc_right (by linarith)
  have hd (s) (hs : s ∈ Icc x (x + h)) : |f' s - f' x| ≤ K * h := by
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'') (C := K)
      (fun s hs => (h2 s (hsub hs)).mono hsub) (fun s hs => hf2 s (hsub hs)) (convex_Icc x (x + h)) hx hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1 : 0 ≤ s - x)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK.le)
  have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => f s - f' x * s)
    (f' := fun s => f' s - f' x) (C := K * h)
    (fun s hs => ((h1 s (hsub hs)).mono hsub).sub (by simpa using (hasDerivWithinAt_id s _).const_mul (f' x)))
    (fun s hs => hd s hs) (convex_Icc x (x + h)) hx ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh0] at h4
  have h5 := hf x (hsub hx)
  have h6 := hf (x + h) (hsub ⟨by linarith, le_rfl⟩)
  have h7 : |f' x| * h ≤ 2 * T + K * h * h := by
    rw [← abs_of_pos hh0, ← abs_mul, abs_of_pos hh0]
    rw [abs_le] at h4 h5 h6 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  have h8 : K * h * h = T := by
    rw [hK', hh]
    field_simp
  rw [h8] at h7
  have h9 : |f' x| = |f' x| * h * y := by
    rw [mul_assoc, hh, inv_mul_cancel₀ hy0.ne', mul_one]
  rw [h9]
  nlinarith

section
variable {a : ℝ} {α : ℝ≥0}

/-- The gradient at height `x`, from the values and the unit sizes at heights `≥ x`. -/
theorem filled_gradient_interpolation (U : FilledC2HolderJet a α) {T K : ℝ} (hT : 0 < T) (hTK : T ≤ K) (x : Ici a)
    (h0 : ∀ p : FilledCylinder a, x.val ≤ p.1.val → |values (U.val 0) p| ≤ T)
    (hK : ∀ y : Ici a, x.val ≤ y.val → ∀ φ : ℝ, filledUnitC2Size U y φ ≤ K) (θ : AddCircle (2 * Real.pi)) :
    |values (U.val 1) (x, θ)| ≤ 3 * (T * (K / T) ^ (1 / 2 : ℝ)) ∧
    |values (U.val 2) (x, θ)| ≤ 3 * (T * (K / T) ^ (1 / 2 : ℝ)) := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hx : a ≤ x.val := x.property
  have hret : halfLineRetraction a x.val = x := Subtype.ext (halfLineRetraction_eq x.property)
  constructor
  · have hsub : Icc x.val (x.val + 1) ⊆ Ici a := fun s hs => hx.trans hs.1
    have hr (s) (hs : s ∈ Icc x.val (x.val + 1)) : halfLineRetraction a s = (⟨s, hsub hs⟩ : Ici a) :=
      Subtype.ext (halfLineRetraction_eq (hsub hs))
    have h := abs_deriv_le_sqrt (f := fun s => values (U.val 0) (halfLineRetraction a s, (φ : AddCircle (2 * Real.pi))))
      (f' := fun s => values (U.val 1) (halfLineRetraction a s, (φ : AddCircle (2 * Real.pi))))
      (f'' := fun s => values (U.val 3) (halfLineRetraction a s, (φ : AddCircle (2 * Real.pi)))) (x := x.val) hT hTK
      (fun s hs => by
        rw [hr s hs]
        exact (filledC2HolderJet_radial_derivative U 0 ⟨s, hsub hs⟩ φ).mono hsub)
      (fun s hs => by
        rw [hr s hs]
        exact (filledC2HolderJet_radial_derivative U 1 ⟨s, hsub hs⟩ φ).mono hsub)
      (fun s hs => by rw [hr s hs]; exact h0 _ hs.1)
      (fun s hs => by
        rw [hr s hs]
        exact (abs_second_le_filledUnitC2Size U ⟨s, hsub hs⟩ φ).1.trans (hK _ hs.1 φ))
    simp only [hret] at h
    exact h
  · exact abs_deriv_le_sqrt (f := fun s : ℝ => values (U.val 0) (x, (s : AddCircle (2 * Real.pi))))
      (f' := fun s : ℝ => values (U.val 2) (x, (s : AddCircle (2 * Real.pi))))
      (f'' := fun s : ℝ => values (U.val 5) (x, (s : AddCircle (2 * Real.pi)))) (x := φ) hT hTK
      (fun s _ => (filledC2HolderJet_angular_derivative U 0 x s).hasDerivWithinAt)
      (fun s _ => (filledC2HolderJet_angular_derivative U 2 x s).hasDerivWithinAt)
      (fun s _ => h0 _ le_rfl)
      (fun s _ => (abs_second_le_filledUnitC2Size U x s).2.2.trans (hK _ le_rfl s))

/-- One step without a hypothesis on the gradient. -/
theorem filledValue_strip_step (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {a : ℝ} (U : FilledC2HolderJet a α) {T : ℝ}, 0 < T → (∀ p, |values (U.val 0) p| ≤ T) →
      ∀ x : Ici a, a + 2 ≤ x.val →
      ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (filledJetFlatSource U)‖ ≤
        T + B * (‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 0)‖ +
          ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 1)‖ +
          ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 2)‖) →
      ∀ K : ℝ, T ≤ K → (∀ y : Ici a, x.val - 5 ≤ y.val → ∀ φ : ℝ, filledUnitC2Size U y φ ≤ K) →
      ∀ φ : ℝ, filledUnitC2Size U x φ ≤ D * T * (1 + (K / T) ^ ((1 + (α : ℝ)) / 2)) := by
  obtain ⟨C, hC, h⟩ := filledInterior_flat_strip_schauder hα hα1
  refine ⟨max 1 (C * (8 + 26 * B)), le_max_left _ _, ?_⟩
  intro a U T hT h0 x hx hflat K hTK hsize φ
  have hK : 0 ≤ K := hT.le.trans hTK
  set S := filledRadialStrip a (x.val - 5) (x.val + 6) with hS
  have hsec : ∀ p ∈ S, |values (U.val 3) p| ≤ K ∧ |values (U.val 4) p| ≤ K ∧ |values (U.val 5) p| ≤ K := by
    rintro ⟨y, θ⟩ hp
    obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hb := hsize y hp.1 ψ
    have hj := abs_second_le_filledUnitC2Size U y ψ
    exact ⟨hj.1.trans hb, hj.2.1.trans hb, hj.2.2.trans hb⟩
  set y := K / T with hy
  have hy1 : 1 ≤ y := (one_le_div hT).mpr hTK
  have hy0 : 0 < y := by linarith
  set P := 3 * (T * y ^ (1 / 2 : ℝ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hgrad : ∀ p ∈ S, |values (U.val 1) p| ≤ P ∧ |values (U.val 2) p| ≤ P := fun p hp =>
    filled_gradient_interpolation U hT hTK p.1 (fun q _ => h0 q) (fun z hz => hsize z (hp.1.trans hz)) p.2
  set w := y ^ ((1 + (α : ℝ)) / 2) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 (by positivity)
  have h3 {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1) : (3 : ℝ) ^ e ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
  have hPw : P ≤ 3 * (T * w) := by
    have : y ^ (1 / 2 : ℝ) ≤ w := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    rw [hP]
    gcongr
  have hKy : K = T * y := by rw [hy]; field_simp
  have hTT {e : ℝ} : T ^ (1 - e) * T ^ e = T := by
    rw [← Real.rpow_add hT, sub_add_cancel, Real.rpow_one]
  have a0 : T ^ (1 - (α : ℝ)) * P ^ (α : ℝ) ≤ 3 * (T * w) := by
    have e : P ^ (α : ℝ) = 3 ^ (α : ℝ) * (T ^ (α : ℝ) * y ^ (1 / 2 * (α : ℝ))) := by
      rw [hP, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul hy0.le]
    have h5 : y ^ (1 / 2 * (α : ℝ)) ≤ w := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    calc _ = 3 ^ (α : ℝ) * ((T ^ (1 - (α : ℝ)) * T ^ (α : ℝ)) * y ^ (1 / 2 * (α : ℝ))) := by rw [e]; ring
      _ ≤ 3 * (T * w) := by
        rw [hTT]
        have := h3 hα.le hα1.le
        gcongr
  have a1 : P ^ (1 - (α : ℝ)) * K ^ (α : ℝ) ≤ 3 * (T * w) := by
    have e : P ^ (1 - (α : ℝ)) = 3 ^ (1 - (α : ℝ)) * (T ^ (1 - (α : ℝ)) * y ^ (1 / 2 * (1 - (α : ℝ)))) := by
      rw [hP, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul hy0.le]
    have e2 : K ^ (α : ℝ) = T ^ (α : ℝ) * y ^ (α : ℝ) := by rw [hKy, Real.mul_rpow hT.le hy0.le]
    have e3 : y ^ (1 / 2 * (1 - (α : ℝ))) * y ^ (α : ℝ) = w := by
      rw [← Real.rpow_add hy0, hw]
      congr 1
      ring
    calc _ = 3 ^ (1 - (α : ℝ)) * ((T ^ (1 - (α : ℝ)) * T ^ (α : ℝ)) * (y ^ (1 / 2 * (1 - (α : ℝ))) * y ^ (α : ℝ))) := by
          rw [e, e2]; ring
      _ ≤ 3 * (T * w) := by
        rw [hTT, e3]
        have := h3 (e := 1 - (α : ℝ)) (by linarith) (by linarith)
        gcongr
  have e0 : ‖sourceRestriction S (U.val 0)‖ ≤ T + 2 * (T ^ (1 - (α : ℝ)) * P ^ (α : ℝ)) :=
    norm_source_le_interpolation hα1.le _ hT.le hP0 (fun p => h0 p.val) fun p q =>
      filledStrip_lipschitz U 0 hP0 (fun p hp => (hgrad p hp).1) (fun p hp => (hgrad p hp).2) rfl p.property q.property
  have e1 : ‖sourceRestriction S (U.val 1)‖ ≤ P + 2 * (P ^ (1 - (α : ℝ)) * K ^ (α : ℝ)) :=
    norm_source_le_interpolation hα1.le _ hP0 hK (fun p => (hgrad p.val p.property).1) fun p q =>
      filledStrip_lipschitz U 1 hK (fun p hp => (hsec p hp).1) (fun p hp => (hsec p hp).2.1) rfl
        p.property q.property
  have e2 : ‖sourceRestriction S (U.val 2)‖ ≤ P + 2 * (P ^ (1 - (α : ℝ)) * K ^ (α : ℝ)) :=
    norm_source_le_interpolation hα1.le _ hP0 hK (fun p => (hgrad p.val p.property).2) fun p q =>
      filledStrip_lipschitz U 2 hK (fun p hp => (hsec p hp).2.1) (fun p hp => (hsec p hp).2.2) rfl
        p.property q.property
  have hTw : 0 ≤ T * w := by positivity
  have hsum : ‖sourceRestriction S (filledJetFlatSource U)‖ + ‖sourceRestriction S (U.val 0)‖ ≤
      (8 + 26 * B) * (T * (1 + w)) := by
    have hb := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (e0.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left a0 zero_le_two) _)) (e1.trans (add_le_add hPw (mul_le_mul_of_nonneg_left a1 zero_le_two))))
      (e2.trans (add_le_add hPw (mul_le_mul_of_nonneg_left a1 zero_le_two)))) hB
    nlinarith [mul_nonneg hB hTw, mul_nonneg hB hT.le]
  calc filledUnitC2Size U x φ ≤ _ := h x hx U φ
    _ ≤ C * ((8 + 26 * B) * (T * (1 + w))) := mul_le_mul_of_nonneg_left hsum hC.le
    _ = C * (8 + 26 * B) * (T * (1 + w)) := by ring
    _ ≤ max 1 (C * (8 + 26 * B)) * (T * (1 + w)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by ring

/-- **Iterated estimate from the values and the source.** With `β = (1 + α)/2` and `β^k log (K/T) ≤ 1` the unit `C^{2,α}`
size at distance `5k` from the end is at most `Λ T`. -/
theorem filledValue_schauder (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {a : ℝ} (U : FilledC2HolderJet a α) {T K : ℝ}, 0 < T → T ≤ K → (∀ p, |values (U.val 0) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (filledJetFlatSource U)‖ ≤
          T + B * (‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 0)‖ +
            ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 1)‖ +
            ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 2)‖)) →
      (∀ (y : Ici a) (φ : ℝ), filledUnitC2Size U y φ ≤ K) →
      ∀ k : ℕ, ((1 + (α : ℝ)) / 2) ^ k * Real.log (K / T) ≤ 1 → ∀ x : Ici a, a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size U x φ ≤ Λ * T := by
  obtain ⟨D, hD, hstep⟩ := filledValue_strip_step hα hα1 hB
  set β := (1 + (α : ℝ)) / 2 with hβd
  have hβ0 : 0 < β := by positivity
  have hβ : 0 < 1 - β := by linarith
  have h2D : (1 : ℝ) ≤ 2 * D := by linarith
  set Λ := (2 * D) ^ (1 / (1 - β)) with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2D (by positivity)
  have hΛ0 : 0 < Λ := by linarith
  have hΛD : 2 * D * Λ ^ β = Λ := by
    have h : Λ ^ (1 - β) = 2 * D := by
      rw [hΛ, ← Real.rpow_mul (by linarith), one_div_mul_cancel hβ.ne', Real.rpow_one]
    rw [← h, ← Real.rpow_add hΛ0, sub_add_cancel, Real.rpow_one]
  refine ⟨Λ * Real.exp 1, one_le_mul_of_one_le_of_one_le hΛ1 (Real.one_le_exp zero_le_one), ?_⟩
  intro a U T K hT hTK h0 hflat hK k hk x hx φ
  have hκ : 1 ≤ K / T := (one_le_div hT).mpr hTK
  have hκ0 : 0 < K / T := by linarith
  have key : ∀ (k : ℕ) (x : Ici a), a + 5 * k ≤ x.val → ∀ φ : ℝ,
      filledUnitC2Size U x φ ≤ Λ * T * (K / T) ^ (β ^ k) := by
    intro k
    induction k with
    | zero =>
      intro x _ φ
      rw [pow_zero, Real.rpow_one, mul_assoc, mul_div_cancel₀ _ hT.ne']
      exact (hK x φ).trans (le_mul_of_one_le_left (hT.le.trans hTK) hΛ1)
    | succ k ih =>
      intro x hx φ
      push_cast at hx
      have hkn : (0 : ℝ) ≤ k := k.cast_nonneg
      set E := (K / T) ^ (β ^ k) with hE
      have hE1 : 1 ≤ E := Real.one_le_rpow hκ (by positivity)
      have hx2 : a + 2 ≤ x.val := by linarith
      have hΛE : 1 ≤ Λ * E := one_le_mul_of_one_le_of_one_le hΛ1 hE1
      have h := hstep U hT h0 x hx2 (hflat x hx2) (Λ * T * E) (by nlinarith)
        (fun y hy ψ => ih y (by linarith) ψ) φ
      have hq : Λ * T * E / T = Λ * E := by field_simp
      have hEβ : E ^ β = (K / T) ^ (β ^ (k + 1)) := by
        rw [hE, ← Real.rpow_mul hκ0.le, pow_succ]
      rw [hq, Real.mul_rpow hΛ0.le (by linarith)] at h
      have hp : 1 ≤ Λ ^ β * E ^ β :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hΛ1 hβ0.le) (Real.one_le_rpow hE1 hβ0.le)
      rw [← hEβ]
      calc _ ≤ D * T * (1 + Λ ^ β * E ^ β) := h
        _ ≤ D * T * (2 * (Λ ^ β * E ^ β)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * D * Λ ^ β * T * E ^ β := by ring
        _ = _ := by rw [hΛD]
  have he : (K / T) ^ (β ^ k) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hκ0, Real.exp_le_exp, mul_comm]
    exact hk
  calc _ ≤ Λ * T * (K / T) ^ (β ^ k) := key k x hx φ
    _ ≤ Λ * T * Real.exp 1 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end

section
variable {a b : ℝ} {α : ℝ≥0}

/-- **Schauder estimate around a centre from the values and the source**, for a Neumann height with drift and potential:
`filledCentre_schauder` without the bounds for the gradient. -/
theorem filledCentre_value_schauder (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {b : ℝ} (J : FilledC2HolderJet b α)
      (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (β V g : FilledCylinderSource b α),
      ‖β‖ ≤ M → ‖V‖ ≤ M →
      (∀ p, values (J.val 3) p + values (J.val 5) p + values β p * values (J.val 1) p +
        values V p * values (J.val 0) p = values g p) →
      ∀ (s θ : ℝ), b ≤ s → ∀ {a : ℝ} (ha : 0 ≤ a) {T K : ℝ}, 0 < T → T ≤ K → 129600 * ‖J‖ ≤ K →
      (∀ p : FilledCylinder b, p.1.val ≤ s + 1 → |values (J.val 0) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6))
          (sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha g))‖ ≤ T) →
      ∀ k : ℕ, ((1 + (α : ℝ)) / 2) ^ k * Real.log (K / T) ≤ 1 → ∀ x : Ici a, a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB s θ a).jet ha hα1.le) x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := filledValue_schauder hα hα1 (B := 3456 * M) (by positivity)
  refine ⟨Λ, hΛ, ?_⟩
  intro b J hB β V g hβ hV he s θ hs a ha T K hT hTK hK h0 hg k hk x hx φ
  set U := (reflectedDiskJet hα J hB s θ a).jet ha hα1.le with hU
  have u0 : ∀ p, |values (U.val 0) p| ≤ T := by
    rintro ⟨x, ψ⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have h1 := ((reflectedDiskJet hα J hB s θ a).coordinates_real ha hα1.le x φ).1
    change |values ((reflectedDiskJet hα J hB s θ a).coordinates ha hα1.le 0) (x, (φ : AddCircle (2 * Real.pi)))| ≤ T
    rw [h1]
    refine h0 _ ?_
    have hx : a ≤ x.val := x.property
    have h2 := Real.exp_pos (-x.val)
    have h3 : Real.exp (-x.val) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4 : |Real.exp (-x.val) * Real.cos φ| ≤ 1 := by
      rw [abs_mul, abs_of_pos h2]
      exact mul_le_one₀ h3 (abs_nonneg _) (Real.abs_cos_le_one φ)
    change b + |s + Real.exp (-x.val) * Real.cos φ - b| ≤ s + 1
    have h5 := abs_add_le (s - b) (Real.exp (-x.val) * Real.cos φ)
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h5
    rw [show s + Real.exp (-x.val) * Real.cos φ - b = s - b + Real.exp (-x.val) * Real.cos φ by ring]
    linarith
  have hcrude : ∀ (y : Ici a) (φ : ℝ), filledUnitC2Size U y φ ≤ K := fun y φ => by
    have e1 := filledUnitC2Size_le U y φ
    have e2 : ‖U‖ ≤ 7200 * ‖J‖ := norm_reflectedDisk_jet_le hα hα1.le J hB s θ ha
    linarith
  refine h U hT hTK u0 (fun y hy => ?_) hcrude k hk x hx φ
  set S := filledRadialStrip a (y.val - 5) (y.val + 6) with hS
  set Q := sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha (J.val 1)) with hQ
  set W := sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha V) with hW
  have e : sourceRestriction S (filledJetFlatSource U) =
      sourceRestriction S (sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha g)) -
        sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q) -
        sourceRestriction S (sourceProduct W (U.val 0)) := by
    rw [reflectedDisk_flatSource hα hα1.le J hB s θ ha β V g he]
    exact source_ext fun _ => rfl
  have nβ : ‖sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q)‖ ≤
      288 * M * (‖sourceRestriction S (U.val 1)‖ + ‖sourceRestriction S (U.val 2)‖) := by
    have d := norm_centrePull_drift_le hα hα1.le J hB s θ ha (y.val - 5) (y.val + 6)
    have p1 := norm_sourceRestriction_product_le S (centrePull b s θ ha β) Q
    have p2 : ‖centrePull b s θ ha β‖ ≤ 6 * M := (norm_centrePull_le hα1.le s θ ha β).trans (by linarith)
    calc _ ≤ 2 * ‖centrePull b s θ ha β‖ * ‖sourceRestriction S Q‖ := p1
      _ ≤ 2 * (6 * M) * (24 * (‖sourceRestriction S (U.val 1)‖ + ‖sourceRestriction S (U.val 2)‖)) := by gcongr
      _ = _ := by ring
  have nW : ‖sourceRestriction S (sourceProduct W (U.val 0))‖ ≤ 3456 * M * ‖sourceRestriction S (U.val 0)‖ := by
    have p1 := norm_sourceRestriction_product_le S W (U.val 0)
    have p2 : ‖W‖ ≤ 1728 * M := by
      have q1 := norm_logPolarSquare_le (a := a) ha hα1.le
      have q2 : ‖centrePull b s θ ha V‖ ≤ 6 * M := (norm_centrePull_le hα1.le s θ ha V).trans (by linarith)
      calc ‖W‖ ≤ 2 * ‖logPolarSquare ha hα1.le‖ * ‖centrePull b s θ ha V‖ := norm_sourceProduct_le _ _
        _ ≤ 2 * 144 * (6 * M) := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * ‖W‖ * ‖sourceRestriction S (U.val 0)‖ := p1
      _ ≤ 2 * (1728 * M) * ‖sourceRestriction S (U.val 0)‖ := by gcongr
      _ = _ := by ring
  rw [e]
  have t1 := norm_sub_le (sourceRestriction S (sourceProduct (logPolarSquare ha hα1.le)
    (centrePull b s θ ha g)) - sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q))
    (sourceRestriction S (sourceProduct W (U.val 0)))
  have t2 := norm_sub_le (sourceRestriction S (sourceProduct (logPolarSquare ha hα1.le)
    (centrePull b s θ ha g))) (sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q))
  have t3 := hg y hy
  have t4 := mul_nonneg hM (add_nonneg (norm_nonneg (sourceRestriction S (U.val 1)))
    (norm_nonneg (sourceRestriction S (U.val 2))))
  linarith

/-- `nativeCorrection_centre_schauder` without the bounds for the gradient: values of the correction on `t ≤ s + 1` and `r²`
times its source bound the unit `C^{2,α}` size in log-polar coordinates around `(s, θ)`. -/
theorem nativeCorrection_value_schauder (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ)
      (U : FilledC2HolderJet (filledDoublingA d) α)
      (hR : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ = 0),
      let J := filledNativeCorrectionC2Jet hd0 hd hα1.le hδ hδ1 C U
      let hB := filledNativeCorrectionC2Jet_neumann hd0 hd hα1.le hδ hδ1 C U hR
      ∀ (s θ : ℝ), filledDoublingA d ≤ s → ∀ {a : ℝ} (ha : 0 ≤ a) {T K : ℝ}, 0 < T → T ≤ K →
      129600 * ‖J‖ ≤ K →
      (∀ p : FilledCylinder (filledDoublingA d), p.1.val ≤ s + 1 → |values (J.val 0) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6))
          (sourceProduct (logPolarSquare ha hα1.le) (centrePull (filledDoublingA d) s θ ha
            (nativeCorrectionSource hd0 hd hα1.le J)))‖ ≤ T) →
      ∀ k : ℕ, ((1 + (α : ℝ)) / 2) ^ k * Real.log (K / T) ≤ 1 → ∀ x : Ici a, a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB s θ a).jet ha hα1.le) x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := filledCentre_value_schauder hα hα1 nativeCoefficientBound_nonneg
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ hd0 hd hδ hδ1 C U hR J hB s θ hs a ha T K hT hTK hK h0 hg
  exact h J hB (filledDoublingGlobalDriftSource hd0 hd hα1.le)
    (filledDoublingGlobalPotentialSource hd0 hd hα1.le) (nativeCorrectionSource hd0 hd hα1.le J)
    ((norm_filledDoublingGlobalDriftSource_le hd0 hd hα1.le).trans (le_max_left _ _))
    ((norm_filledDoublingGlobalPotentialSource_le hd0 hd hα1.le).trans (le_max_right _ _))
    (fun p => rfl) s θ hs ha hT hTK hK h0 hg


end

end Steklov.Realization.Analytic
