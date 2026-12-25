module

public import SteklovLean.Realization.Analytic.ReferenceTheorem

@[expose] public section

/-! The radial matrix `𝖬̃ = 𝖠 - 𝒢 𝖡` for `𝒢 = -(s/2) Id + O(1)`: it is close to `[𝖴, 𝖵]`, and its inverse has norm at most 2 for `s ≥ s₀`,
where `s₀` depends only on the bounds of the regular parts. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Neck Set Filter

theorem one_sub_tanh_bounds {S : ℝ} (hS : 0 ≤ S) : 0 ≤ Real.tanh S ∧ Real.tanh S ≤ 1 ∧ 1 - Real.tanh S ≤ 2 * Real.exp (-2 * S) := by
  have hc := Real.cosh_pos S
  have h1 : 1 - Real.tanh S = Real.exp (-S) / Real.cosh S := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
  have h2 : 0 ≤ Real.exp (-S) / Real.cosh S := by positivity
  refine ⟨?_, by linarith, ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hS) hc.le
  · rw [h1, div_le_iff₀ hc, Real.cosh_eq]
    have e : Real.exp (-2 * S) * Real.exp S = Real.exp (-S) := by rw [← Real.exp_add]; congr 1; ring
    have := mul_pos (Real.exp_pos (-2 * S)) (Real.exp_pos (-S))
    linarith

/-- The coefficients of `𝖠 + (s/2) 𝖡 - [𝖴, 𝖵]` and of `𝖡`. -/
theorem radial_scalar {s S D τ k : ℝ} (hs : 1 ≤ s) (h : |S - s / 2| ≤ D) (hS0 : 0 ≤ S) (hSs : S ≤ s) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hk : 1 - k ≤ τ) :
    |k + s / 2 * (1 - k ^ 2) - 1| ≤ τ + s * τ ∧
    |(S * k - 1) * s⁻¹ + s / 2 * ((k + S * (1 - k ^ 2)) * s⁻¹) - 1| ≤ (D + 1) * s⁻¹ + 3 / 2 * τ + s * τ ∧
    |1 - k ^ 2| ≤ 2 * τ ∧ |(k + S * (1 - k ^ 2)) * s⁻¹| ≤ s⁻¹ + 2 * τ := by
  have hs0 : 0 < s := by linarith
  have hi : 0 < s⁻¹ := inv_pos.mpr hs0
  have his : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  have hτ : 0 ≤ τ := by linarith
  have hu0 : 0 ≤ 1 - k ^ 2 := by nlinarith
  have hu : 1 - k ^ 2 ≤ 2 * τ := by nlinarith
  have hr0 : 0 ≤ S * s⁻¹ := by positivity
  have hr1 : S * s⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_right hSs hi.le).trans_eq his
  have hrt0 : 0 ≤ S * s⁻¹ * (1 - k) := mul_nonneg hr0 (by linarith)
  have hrt : S * s⁻¹ * (1 - k) ≤ τ := (mul_le_of_le_one_left (by linarith) hr1).trans hk
  have hSu0 : 0 ≤ S * (1 - k ^ 2) := mul_nonneg hS0 hu0
  have hSu : S * (1 - k ^ 2) ≤ s * (2 * τ) := mul_le_mul hSs hu hu0 hs0.le
  have hsu0 : 0 ≤ s * (1 - k ^ 2) := mul_nonneg hs0.le hu0
  have hsu : s * (1 - k ^ 2) ≤ s * (2 * τ) := mul_le_mul_of_nonneg_left hu hs0.le
  have hd : |S * s⁻¹ - 1 / 2| ≤ D * s⁻¹ := by
    have e : S * s⁻¹ - 1 / 2 = (S - s / 2) * s⁻¹ := by linear_combination (1 / 2 : ℝ) * his
    rw [e, abs_mul, abs_of_pos hi]
    exact mul_le_mul_of_nonneg_right h hi.le
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, by rwa [abs_of_nonneg hu0], ?_⟩
  · have e : (S * k - 1) * s⁻¹ + s / 2 * ((k + S * (1 - k ^ 2)) * s⁻¹) - 1 =
        (S * s⁻¹ - 1 / 2) - S * s⁻¹ * (1 - k) - s⁻¹ - (1 - k) / 2 + S * (1 - k ^ 2) / 2 := by
      linear_combination ((k + S * (1 - k ^ 2)) / 2) * his
    rw [e]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have e : (k + S * (1 - k ^ 2)) * s⁻¹ = k * s⁻¹ + S * s⁻¹ * (1 - k ^ 2) := by ring
    have h1 : k * s⁻¹ ≤ s⁻¹ := mul_le_of_le_one_left hi.le hk1
    have h2 : S * s⁻¹ * (1 - k ^ 2) ≤ 2 * τ := (mul_le_of_le_one_left hu0 hr1).trans hu
    rw [e, abs_of_nonneg (by positivity)]
    linarith

variable {EF EH : Type}

theorem incAt_incEnd : ∀ j : (EF × Bool) ⊕ (EH × Bool), incAt (incEnd j) j = j
  | .inl _ => rfl
  | .inr _ => rfl
theorem incEnd_incAt (r : Bool) : ∀ j : (EF × Bool) ⊕ (EH × Bool), incEnd (incAt r j) = r
  | .inl _ => rfl
  | .inr _ => rfl
theorem incAt_incAt (r r' : Bool) : ∀ j : (EF × Bool) ⊕ (EH × Bool), incAt r (incAt r' j) = incAt r j
  | .inl _ => rfl
  | .inr _ => rfl

variable [Fintype EF] [Fintype EH]

/-- `[𝖴, 𝖵]` does not decrease the maximum norm. -/
theorem norm_le_incidence {ξ v : (EF × Bool) ⊕ (EH × Bool) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, |ξ (incAt false j) + endSign (incEnd j) * ξ (incAt true j) - v j| ≤ c) : ‖ξ‖ ≤ ‖v‖ + c := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have h0 := h (incAt false j)
  have h1 := h (incAt true j)
  rw [incAt_incAt, incAt_incAt, incEnd_incAt] at h0 h1
  have v0 := norm_le_pi_norm v (incAt false j)
  have v1 := norm_le_pi_norm v (incAt true j)
  have e0 : endSign false = -1 := rfl
  have e1 : endSign true = 1 := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [Real.norm_eq_abs] at v0 v1
  obtain ⟨a1, a2⟩ := abs_le.mp h0
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  obtain ⟨c1, c2⟩ := abs_le.mp v0
  obtain ⟨d1, d2⟩ := abs_le.mp v1
  have key : ∀ r : Bool, |ξ (incAt r j)| ≤ ‖v‖ + c := by
    intro r
    cases r <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have := key (incEnd j)
  rwa [incAt_incEnd] at this

/-- An endomorphism that is close to `[𝖴, 𝖵]` is invertible, with inverse of norm at most 2. -/
theorem exists_equiv_near_incidence (T : ((EF × Bool) ⊕ (EH × Bool) → ℝ) →ₗ[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ))
    (h : ∀ ξ j, |ξ (incAt false j) + endSign (incEnd j) * ξ (incAt true j) - T ξ j| ≤ 1 / 2 * ‖ξ‖) :
    ∃ M : ((EF × Bool) ⊕ (EH × Bool) → ℝ) ≃L[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ), (∀ ξ, M ξ = T ξ) ∧ ∀ v, ‖M.symm v‖ ≤ 2 * ‖v‖ := by
  have hb (ξ) : ‖ξ‖ ≤ 2 * ‖T ξ‖ := by
    have := norm_le_incidence (by positivity) (h ξ)
    linarith
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun ξ hξ => by
    have := hb ξ
    rw [hξ, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let M := (LinearEquiv.ofInjectiveEndo T hinj).toContinuousLinearEquiv
  have hM (ξ) : M ξ = T ξ := rfl
  refine ⟨M, hM, fun v => ?_⟩
  have := hb (M.symm v)
  rwa [← hM, M.apply_symm_apply] at this

/-- **`𝖬̃ → [𝖴, 𝖵]` for `𝒢 = -(s/2) Id + O(1)`**, with an explicit error, uniformly in the bridges and the matrix. -/
theorem radial_near_incidence {D E0 s : ℝ} (hE : 0 ≤ E0) {SF : EF → ℝ} {SH : EH → ℝ} (hs11 : 1 ≤ s) (h4 : 4 * D ≤ s)
    (hS : ∀ j, |incHeight SF SH j - s / 2| ≤ D) (G : ((EF × Bool) ⊕ (EH × Bool) → ℝ) →ₗ[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ))
    (hG : ∀ v j, |G v j + s / 2 * v j| ≤ E0 * ‖v‖) (ξ j) :
    |ξ (incAt false j) + endSign (incEnd j) * ξ (incAt true j) - (radialValue SF SH s ξ j - G (radialNormal SF SH s ξ) j)| ≤
      ((D + 1 + E0) * s⁻¹ + (5 + 4 * E0) * (s * (2 * Real.exp (-s / 2)))) * ‖ξ‖ := by
  have hs0 : 0 < s := by linarith
  have hi : 0 < s⁻¹ := inv_pos.mpr hs0
  set τ := 2 * Real.exp (-s / 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hsτ : τ ≤ s * τ := le_mul_of_one_le_left hτ0.le hs11
  have hX := norm_nonneg ξ
  have key (j) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hS j)
    have hS0 : 0 ≤ incHeight SF SH j := by linarith
    obtain ⟨k0, k1, k2⟩ := one_sub_tanh_bounds hS0
    have k3 : 2 * Real.exp (-2 * incHeight SF SH j) ≤ τ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    exact radial_scalar hs11 (hS j) hS0 (by linarith) k0 k1 (k2.trans k3)
  have hx0 (j) : |ξ (incAt false j)| ≤ ‖ξ‖ := norm_le_pi_norm ξ _
  have hx1 (j) : |endSign (incEnd j) * ξ (incAt true j)| ≤ ‖ξ‖ := by
    rw [abs_mul, abs_endSign, one_mul]
    exact norm_le_pi_norm ξ _
  have hlin {a b x y A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hx : |x| ≤ ‖ξ‖) (hy : |y| ≤ ‖ξ‖) : |a * x + b * y| ≤ (A + B) * ‖ξ‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)) (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb))
  set k := fun j => Real.tanh (incHeight SF SH j) with hk
  set S := incHeight SF SH with hSdef
  have eA (j) : radialValue SF SH s ξ j = k j * ξ (incAt false j) + (S j * k j - 1) * s⁻¹ * (endSign (incEnd j) * ξ (incAt true j)) := by
    change k j * ξ (incAt false j) + (endSign (incEnd j) * ((S j * k j - 1) * s⁻¹)) * ξ (incAt true j) = _
    ring
  have eB (j) : radialNormal SF SH s ξ j = (1 - k j ^ 2) * ξ (incAt false j) +
      (k j + S j * (1 - k j ^ 2)) * s⁻¹ * (endSign (incEnd j) * ξ (incAt true j)) := by
    change (1 - k j ^ 2) * ξ (incAt false j) + (endSign (incEnd j) * ((k j + S j * (1 - k j ^ 2)) * s⁻¹)) * ξ (incAt true j) = _
    ring
  have hB : ‖radialNormal SF SH s ξ‖ ≤ (2 * τ + (s⁻¹ + 2 * τ)) * ‖ξ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
    rw [eB, Real.norm_eq_abs]
    exact hlin (key j).2.2.1 (key j).2.2.2 (hx0 j) (hx1 j)
  have hGn := (hG (radialNormal SF SH s ξ) j).trans (mul_le_mul_of_nonneg_left hB hE)
  have hA := hlin (key j).1 (key j).2.1 (hx0 j) (hx1 j)
  have e : ξ (incAt false j) + endSign (incEnd j) * ξ (incAt true j) -
      (radialValue SF SH s ξ j - G (radialNormal SF SH s ξ) j) =
      (G (radialNormal SF SH s ξ) j + s / 2 * radialNormal SF SH s ξ j) -
        ((k j + s / 2 * (1 - k j ^ 2) - 1) * ξ (incAt false j) +
          ((S j * k j - 1) * s⁻¹ + s / 2 * ((k j + S j * (1 - k j ^ 2)) * s⁻¹) - 1) * (endSign (incEnd j) * ξ (incAt true j))) := by
    rw [eA, eB]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have hc : E0 * (2 * τ + (s⁻¹ + 2 * τ)) + (τ + s * τ + ((D + 1) * s⁻¹ + 3 / 2 * τ + s * τ)) ≤
      (D + 1 + E0) * s⁻¹ + (5 + 4 * E0) * (s * τ) := by
    have h1 : E0 * τ ≤ E0 * (s * τ) := mul_le_mul_of_nonneg_left hsτ hE
    linarith
  have := mul_le_mul_of_nonneg_right hc hX
  linarith

/-- The error of `radial_near_incidence` tends to zero. -/
theorem eventually_radial_error_le (D : ℝ) {E0 ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, (D + 1 + E0) * s⁻¹ + (5 + 4 * E0) * (s * (2 * Real.exp (-s / 2))) ≤ ε := by
  have h1 : Tendsto (fun s : ℝ => (D + 1 + E0) * s⁻¹) atTop (𝓝 ((D + 1 + E0) * 0)) := tendsto_inv_atTop_zero.const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (Iic_mem_nhds (half_pos hε)), eventually_coupling_small (4 * (5 + 4 * E0) / ε) 1] with s a1 a2
  have a1 : (D + 1 + E0) * s⁻¹ ≤ ε / 2 := a1
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hε] at a2
  linarith

/-- **`𝖬̃⁻¹` for `𝒢 = -(s/2) Id + O(1)`**: norm at most 2 for `s ≥ s₀(D, E₀)`. -/
theorem exists_radial_inverse {D E0 : ℝ} (hE : 0 ≤ E0) :
    ∃ s0 : ℝ, 1 ≤ s0 ∧ ∀ {EF EH : Type} [Fintype EF] [Fintype EH] {SF : EF → ℝ} {SH : EH → ℝ} {s : ℝ}, s0 ≤ s →
      (∀ j, |incHeight SF SH j - s / 2| ≤ D) →
      ∀ G : ((EF × Bool) ⊕ (EH × Bool) → ℝ) →ₗ[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ), (∀ v j, |G v j + s / 2 * v j| ≤ E0 * ‖v‖) →
      ∃ M : ((EF × Bool) ⊕ (EH × Bool) → ℝ) ≃L[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ),
        (∀ ξ, M ξ = radialValue SF SH s ξ - G (radialNormal SF SH s ξ)) ∧ ∀ v, ‖M.symm v‖ ≤ 2 * ‖v‖ := by
  obtain ⟨s1, hs1⟩ := eventually_atTop.mp (eventually_radial_error_le D (E0 := E0) one_half_pos)
  refine ⟨max 1 (max (4 * D) s1), le_max_left _ _, ?_⟩
  intro EF EH _ _ SF SH s hs hS G hG
  have h1 : 1 ≤ s := (le_max_left _ _).trans hs
  have h4 : 4 * D ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  exact exists_equiv_near_incidence ((radialValue SF SH s).toLinearMap - G ∘ₗ (radialNormal SF SH s).toLinearMap) fun ξ j =>
    (radial_near_incidence hE h1 h4 hS G hG ξ j).trans
      (mul_le_mul_of_nonneg_right (hs1 s (((le_max_right _ _).trans (le_max_right _ _)).trans hs)) (norm_nonneg ξ))

/-- The direct sum of the sheet matrices is close to `L Id` if every sheet matrix is. -/
theorem sheetSum_near_scalar {κF κH I : Type} [Fintype κF] [Fintype κH] {γ β : I → ℕ} (eF : κF ≃ Σ i, Fin (γ i)) (eH : κH ≃ Σ i, Fin (β i))
    (T : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) →ₗ[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)) {L E0 : ℝ} (hE : 0 ≤ E0)
    (h : ∀ i b j, |T i b j + L * b j| ≤ E0 * ‖b‖) (v : κF ⊕ κH → ℝ) (j) : |sheetSum eF eH T v j + L * v j| ≤ E0 * ‖v‖ := by
  have h1 := h (incSheet eF eH j).1 (fun k => v (sheetInc eF eH _ k)) (incSheet eF eH j).2
  simp only [sheetInc_incSheet] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k => norm_le_pi_norm v _) hE)


end Steklov.Realization.Analytic
