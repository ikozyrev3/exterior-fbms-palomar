module

public import SteklovLean.Realization.Analytic.DoublingReferenceCouplingScale
public import SteklovLean.Realization.Analytic.RadialMatrixInverse

@[expose] public section

/-! **thm:reference for the doubling.** Both sheets are the same sheet with the matrix `𝒢`, and `𝒢/s → L`. In the common and difference components
of the two incidences at each centre the limit of `𝖬̃` is `diag(Id, ½ Id - L)`; this gives the bound of `𝖬̃⁻¹`. The cases `γ ≥ 1` (`L = 𝖪₀/Γ - ½`)
and `γ = 0` are both instances of `doubling_reference_core`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface

section incidences
variable (γ β : ℕ)

/-- The incidences of `n` centres on the two sheets; `false` is the lower sheet. -/
def doublingEquiv (n : ℕ) : Fin n × Bool ≃ Σ _ : Bool, Fin n := (Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd Bool (Fin n)).symm

/-- The incidence of the centre `x` on the sheet `r`. -/
def doublingInc {γ β : ℕ} (r : Bool) : Fin γ ⊕ Fin β → (Fin γ × Bool) ⊕ (Fin β × Bool)
  | .inl k => .inl (k, r)
  | .inr k => .inr (k, r)

variable {γ β}
theorem doublingInc_surjective : ∀ j : (Fin γ × Bool) ⊕ (Fin β × Bool), ∃ r x, doublingInc r x = j
  | .inl p => ⟨p.2, .inl p.1, rfl⟩
  | .inr p => ⟨p.2, .inr p.1, rfl⟩
theorem sheetInc_doubling (r : Bool) : ∀ x : Fin γ ⊕ Fin β,
    sheetInc (γ := fun _ : Bool => γ) (β := fun _ : Bool => β) (doublingEquiv γ) (doublingEquiv β) r x = doublingInc r x
  | .inl _ => rfl
  | .inr _ => rfl
theorem incAt_doubling (r r' : Bool) : ∀ x : Fin γ ⊕ Fin β, incAt r' (doublingInc r x) = doublingInc r' x
  | .inl _ => rfl
  | .inr _ => rfl
theorem incEnd_doubling (r : Bool) : ∀ x : Fin γ ⊕ Fin β, incEnd (doublingInc r x) = r
  | .inl _ => rfl
  | .inr _ => rfl

/-- The direct sum of the two equal sheet matrices. -/
def doublingSum (G : (Fin γ ⊕ Fin β → ℝ) →ₗ[ℝ] (Fin γ ⊕ Fin β → ℝ)) :
    ((Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ) →ₗ[ℝ] ((Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ) :=
  sheetSum (γ := fun _ : Bool => γ) (β := fun _ : Bool => β) (doublingEquiv γ) (doublingEquiv β) fun _ => G

theorem doublingSum_apply (G : (Fin γ ⊕ Fin β → ℝ) →ₗ[ℝ] (Fin γ ⊕ Fin β → ℝ)) (v : (Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ) (r : Bool)
    (x : Fin γ ⊕ Fin β) : doublingSum G v (doublingInc r x) = G (fun y => v (doublingInc r y)) x := by
  have h := sheetSum_apply (γ := fun _ : Bool => γ) (β := fun _ : Bool => β) (doublingEquiv γ) (doublingEquiv β) (fun _ => G) v r x
  have e : (fun k => v (sheetInc (γ := fun _ : Bool => γ) (β := fun _ : Bool => β) (doublingEquiv γ) (doublingEquiv β) r k)) =
      fun y => v (doublingInc r y) := funext fun k => congrArg v (sheetInc_doubling r k)
  rw [sheetInc_doubling, e] at h
  exact h
end incidences

theorem doubling_scalar {s S D τ k : ℝ} (hs : 1 ≤ s) (h : |S - s / 2| ≤ D) (hS0 : 0 ≤ S) (hSs : S ≤ s) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hk : 1 - k ≤ τ) : |k - 1| ≤ τ ∧ |(S * k - 1) * s⁻¹ - 1 / 2| ≤ (D + 1) * s⁻¹ + τ ∧ |s * (1 - k ^ 2)| ≤ 2 * (s * τ) ∧
      |s * ((k + S * (1 - k ^ 2)) * s⁻¹) - 1| ≤ τ + 2 * (s * τ) := by
  have hs0 : 0 < s := by linarith
  have hi : 0 < s⁻¹ := inv_pos.mpr hs0
  have his : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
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
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  · have e : (S * k - 1) * s⁻¹ - 1 / 2 = (S * s⁻¹ - 1 / 2) - S * s⁻¹ * (1 - k) - s⁻¹ := by ring
    rw [e]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have e : s * ((k + S * (1 - k ^ 2)) * s⁻¹) - 1 = (k - 1) + S * (1 - k ^ 2) := by linear_combination (k + S * (1 - k ^ 2)) * his
    rw [e]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {γ β : ℕ}

/-- The common and difference components `c`, `y` of `ξ`, and the limit `c ± (½ y - L y)` of `𝖬̃`. -/
def doublingLimit (L : (Fin γ ⊕ Fin β → ℝ) →ₗ[ℝ] (Fin γ ⊕ Fin β → ℝ)) (ξ : (Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ) (r : Bool)
    (x : Fin γ ⊕ Fin β) : ℝ :=
  ξ (doublingInc false x) + endSign r * (1 / 2 * ξ (doublingInc true x) - L (fun y => ξ (doublingInc true y)) x)

/-- **The limit of `𝖬̃` for the doubling**, with an explicit error. -/
theorem doubling_near_limit {L G : (Fin γ ⊕ Fin β → ℝ) →ₗ[ℝ] (Fin γ ⊕ Fin β → ℝ)} {D l e s : ℝ} (hs : 1 ≤ s) (h4 : 4 * D ≤ s) (hl0 : 0 ≤ l)
    (he0 : 0 ≤ e) {SF : Fin γ → ℝ} {SH : Fin β → ℝ} (hS : ∀ j, |incHeight SF SH j - s / 2| ≤ D) (hL : ∀ v x, |L v x| ≤ l * ‖v‖)
    (hG : ∀ v x, |G v x - s * L v x| ≤ s * e * ‖v‖) (ξ) (r x) :
    |radialValue SF SH s ξ (doublingInc r x) - doublingSum G (radialNormal SF SH s ξ) (doublingInc r x) - doublingLimit L ξ r x| ≤
      ((D + 1) * s⁻¹ + 2 * (2 * Real.exp (-s / 2)) + e + (l + e) * (5 * (s * (2 * Real.exp (-s / 2))))) * ‖ξ‖ := by
  have hs0 : 0 < s := by linarith
  set τ := 2 * Real.exp (-s / 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hsτ : τ ≤ s * τ := le_mul_of_one_le_left hτ0.le hs
  have hX := norm_nonneg ξ
  have key (j) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hS j)
    have hS0 : 0 ≤ incHeight SF SH j := by linarith
    obtain ⟨k0, k1, k2⟩ := one_sub_tanh_bounds hS0
    have k3 : 2 * Real.exp (-2 * incHeight SF SH j) ≤ τ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    exact doubling_scalar hs (hS j) hS0 (by linarith) k0 k1 (k2.trans k3)
  set k := fun j => Real.tanh (incHeight SF SH j) with hk
  set S := incHeight SF SH with hSdef
  have hx (r' y) : |ξ (doublingInc r' y)| ≤ ‖ξ‖ := norm_le_pi_norm ξ _
  have hxs (y) : |endSign r * ξ (doublingInc true y)| ≤ ‖ξ‖ := by
    rw [abs_mul, abs_endSign, one_mul]
    exact hx _ _
  have hlin {a b x y A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hx : |x| ≤ ‖ξ‖) (hy : |y| ≤ ‖ξ‖) : |a * x + b * y| ≤ (A + B) * ‖ξ‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)) (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb))
  set Y : Fin γ ⊕ Fin β → ℝ := fun y => ξ (doublingInc true y) with hY
  set n : Fin γ ⊕ Fin β → ℝ := fun y => radialNormal SF SH s ξ (doublingInc r y) with hn
  have eA : radialValue SF SH s ξ (doublingInc r x) = k (doublingInc r x) * ξ (doublingInc false x) +
      (S (doublingInc r x) * k (doublingInc r x) - 1) * s⁻¹ * (endSign r * ξ (doublingInc true x)) := by
    change k (doublingInc r x) * ξ (incAt false (doublingInc r x)) + (endSign (incEnd (doublingInc r x)) *
      ((S (doublingInc r x) * k (doublingInc r x) - 1) * s⁻¹)) * ξ (incAt true (doublingInc r x)) = _
    rw [incAt_doubling, incAt_doubling, incEnd_doubling]
    ring
  have eB (y) : n y = (1 - k (doublingInc r y) ^ 2) * ξ (doublingInc false y) +
      (k (doublingInc r y) + S (doublingInc r y) * (1 - k (doublingInc r y) ^ 2)) * s⁻¹ * (endSign r * ξ (doublingInc true y)) := by
    change (1 - k (doublingInc r y) ^ 2) * ξ (incAt false (doublingInc r y)) + (endSign (incEnd (doublingInc r y)) *
      ((k (doublingInc r y) + S (doublingInc r y) * (1 - k (doublingInc r y) ^ 2)) * s⁻¹)) * ξ (incAt true (doublingInc r y)) = _
    rw [incAt_doubling, incAt_doubling, incEnd_doubling]
    ring
  set w : Fin γ ⊕ Fin β → ℝ := s • n - endSign r • Y with hw
  have hwn : ‖w‖ ≤ 5 * (s * τ) * ‖ξ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun y => ?_
    have e1 : w y = s * (1 - k (doublingInc r y) ^ 2) * ξ (doublingInc false y) +
        (s * ((k (doublingInc r y) + S (doublingInc r y) * (1 - k (doublingInc r y) ^ 2)) * s⁻¹) - 1) *
          (endSign r * ξ (doublingInc true y)) := by
      change s * n y - endSign r * ξ (doublingInc true y) = _
      rw [eB]
      ring
    rw [e1, Real.norm_eq_abs]
    refine (hlin (key _).2.2.1 (key _).2.2.2 (hx _ _) (hxs _)).trans (mul_le_mul_of_nonneg_right ?_ hX)
    linarith
  have hYn : ‖Y‖ ≤ ‖ξ‖ := (pi_norm_le_iff_of_nonneg hX).mpr fun y => hx _ _
  have esn : s • n = w + endSign r • Y := by rw [hw]; abel
  have hnn : s * ‖n‖ ≤ (5 * (s * τ) + 1) * ‖ξ‖ := by
    have h1 : ‖s • n‖ = s * ‖n‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have h2 : ‖endSign r • Y‖ = ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_endSign, one_mul]
    rw [← h1, esn]
    refine (norm_add_le _ _).trans ?_
    rw [h2]
    linarith
  have hE : |G n x - s * L n x| ≤ e * ((5 * (s * τ) + 1) * ‖ξ‖) :=
    (hG n x).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hnn he0))
  have eL : s * L n x = L w x + endSign r * L Y x := by
    have h := congrFun (congrArg L esn) x
    rw [map_smul, map_add, map_smul] at h
    exact h
  have hLw : |L w x| ≤ l * (5 * (s * τ) * ‖ξ‖) := (hL w x).trans (mul_le_mul_of_nonneg_left hwn hl0)
  have hA := hlin (key (doublingInc r x)).1 (key (doublingInc r x)).2.1 (hx false x) (hxs x)
  have ef : radialValue SF SH s ξ (doublingInc r x) - doublingSum G (radialNormal SF SH s ξ) (doublingInc r x) - doublingLimit L ξ r x =
      ((k (doublingInc r x) - 1) * ξ (doublingInc false x) +
        ((S (doublingInc r x) * k (doublingInc r x) - 1) * s⁻¹ - 1 / 2) * (endSign r * ξ (doublingInc true x))) -
        (G n x - s * L n x) - L w x := by
    rw [doublingSum_apply, eA, eL]
    change _ - G n x - (ξ (doublingInc false x) + endSign r * (1 / 2 * ξ (doublingInc true x) - L Y x)) = _
    ring
  rw [ef]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  linarith

/-- The inverse from the limit: `T` inverts `½ - L` with bound `t ≥ 1`. -/
theorem exists_doubling_inverse {L T : (Fin γ ⊕ Fin β → ℝ) →ₗ[ℝ] (Fin γ ⊕ Fin β → ℝ)} {t η : ℝ} (ht : 1 ≤ t)
    (hT : ∀ y, T ((1 / 2 : ℝ) • y - L y) = y) (hTn : ∀ v x, |T v x| ≤ t * ‖v‖) (hη : t * η ≤ 1 / 2)
    (N : ((Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ) →ₗ[ℝ] ((Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ)) (hη0 : 0 ≤ η)
    (h : ∀ ξ r x, |N ξ (doublingInc r x) - doublingLimit L ξ r x| ≤ η * ‖ξ‖) :
    ∃ M : ((Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ) ≃L[ℝ] ((Fin γ × Bool) ⊕ (Fin β × Bool) → ℝ),
      (∀ ξ, M ξ = N ξ) ∧ ∀ v, ‖M.symm v‖ ≤ 2 * t * ‖v‖ := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hb (ξ) : ‖ξ‖ ≤ 2 * t * ‖N ξ‖ := by
    have hX := norm_nonneg ξ
    set q := ‖N ξ‖ + η * ‖ξ‖ with hq
    have hq0 : 0 ≤ q := by positivity
    set Y : Fin γ ⊕ Fin β → ℝ := fun y => ξ (doublingInc true y) with hY
    have comp (x) : |ξ (doublingInc false x)| ≤ q ∧ |1 / 2 * Y x - L Y x| ≤ q := by
      have h0 := h ξ false x
      have h1 := h ξ true x
      have n0 := norm_le_pi_norm (N ξ) (doublingInc false x)
      have n1 := norm_le_pi_norm (N ξ) (doublingInc true x)
      rw [Real.norm_eq_abs] at n0 n1
      have l0 : doublingLimit L ξ false x = ξ (doublingInc false x) - (1 / 2 * Y x - L Y x) := by
        change _ + (-1) * _ = _
        ring
      have l1 : doublingLimit L ξ true x = ξ (doublingInc false x) + (1 / 2 * Y x - L Y x) := by
        change _ + 1 * _ = _
        ring
      rw [l0] at h0
      rw [l1] at h1
      obtain ⟨a1, a2⟩ := abs_le.mp h0
      obtain ⟨b1, b2⟩ := abs_le.mp h1
      obtain ⟨c1, c2⟩ := abs_le.mp n0
      obtain ⟨d1, d2⟩ := abs_le.mp n1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hz : ‖(1 / 2 : ℝ) • Y - L Y‖ ≤ q := (pi_norm_le_iff_of_nonneg hq0).mpr fun x => (comp x).2
    have hYb (x) : |Y x| ≤ t * q := by
      have := hTn ((1 / 2 : ℝ) • Y - L Y) x
      rw [hT] at this
      exact this.trans (mul_le_mul_of_nonneg_left hz ht0)
    have hall : ‖ξ‖ ≤ t * q := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      obtain ⟨r, x, rfl⟩ := doublingInc_surjective j
      cases r
      · exact (comp x).1.trans (le_mul_of_one_le_left hq0 ht)
      · exact hYb x
    have h2 : t * η * ‖ξ‖ ≤ 1 / 2 * ‖ξ‖ := mul_le_mul_of_nonneg_right hη hX
    rw [hq] at hall
    linarith
  have hinj : Function.Injective N := (injective_iff_map_eq_zero N).mpr fun ξ hξ => by
    have := hb ξ
    rw [hξ, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let M := (LinearEquiv.ofInjectiveEndo N hinj).toContinuousLinearEquiv
  have hM (ξ) : M ξ = N ξ := rfl
  refine ⟨M, hM, fun v => ?_⟩
  have := hb (M.symm v)
  rwa [← hM, M.apply_symm_apply] at this

/-- The sum of the absolute values of the entries bounds the action on the maximum norm. -/
def entrySum {X : Type} [Fintype X] (M : Matrix X X ℝ) : ℝ := ∑ i, ∑ j, |M i j|
theorem entrySum_nonneg {X : Type} [Fintype X] (M : Matrix X X ℝ) : 0 ≤ entrySum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem abs_mulVec_le_entrySum {X : Type} [Fintype X] (M : Matrix X X ℝ) (v : X → ℝ) (x : X) : |M.mulVec v x| ≤ entrySum M * ‖v‖ := by
  have h1 : |M.mulVec v x| ≤ (∑ j, |M x j|) * ‖v‖ := by
    change |∑ j, M x j * v j| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)) (norm_nonneg v))

/-- Full centres are high above the boundary. -/
theorem eventually_centre_far (data : ExactDoublingCentreOffsets (Fin γ)) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ j, filledDoublingA d + 1 ≤ articleDoublingFullCentreHeight data d j := by
  have h1 : Tendsto (fun d : ℝ => data.C * (d * Real.log (1 / d))) (𝓝[>] (0 : ℝ)) (𝓝 (data.C * 0)) :=
    tendsto_article_d_log_inv_d_zero.const_mul _
  rw [mul_zero] at h1
  have h2 : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < Real.exp (-1) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.exp_pos _))
  filter_upwards [data.shift_bound, h1.eventually (Iic_mem_nhds zero_lt_one), h2, self_mem_nhdsWithin] with d a1 a2 a3 a4 j
  have a4 : 0 < d := a4
  have h3 : 1 ≤ Real.log (1 / d) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log a4 a3
    rw [Real.log_exp] at this
    linarith
  have a2 : data.C * (d * Real.log (1 / d)) ≤ 1 := a2
  have h4 := (abs_le.mp ((a1 j).trans a2)).1
  unfold articleDoublingFullCentreHeight filledDoublingT
  linarith

variable {α : ℝ≥0}

/-- A sheet of the doubling. -/
def doublingSheetData {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ)
    (G : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ) : ReferenceSheetData := ⟨γ, β, d, FilledPole.of_pos hd0, hd, tF, θF, θH, G⟩

/-- The waist ratios of the doubling lie between `1/4` and `2`. -/
theorem eventually_waist_ratio {X : Type} [Finite X] (W : ExactDoublingBridgeWaists X) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ e, 1 / 4 ≤ W.ratio d e ∧ W.ratio d e ≤ 2 := by
  refine eventually_all.mpr fun e => ?_
  have h1 : 1 / 4 < exactDoublingWaistRatioLimit (W.kind e) ∧ exactDoublingWaistRatioLimit (W.kind e) < 2 := by
    cases W.kind e with
    | full => constructor <;> norm_num [exactDoublingWaistRatioLimit]
    | half =>
      constructor
      · exact Real.lt_sqrt_of_sq_lt (by norm_num)
      · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  filter_upwards [(W.ratio_tendsto e).eventually (Ioo_mem_nhds h1.1 h1.2)] with d hd
  exact ⟨hd.1.le, hd.2.le⟩

set_option maxHeartbeats 1600000 in
/-- **The limit of `𝖬̃` for the doubling**: if `𝒢/s → L`, then `𝖬̃ ξ → c ± (½ y - L y)` in the operator norm. -/
theorem doubling_matrix_limit (data : ExactDoublingCentreOffsets (Fin γ)) (W : ExactDoublingBridgeWaists (Fin γ ⊕ Fin β))
    (K : ℝ → Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ) (Lm : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ)
    (hG : ∀ i j, Tendsto (fun d => articleDoublingNormalizedGreenMatrix data K d i j) (𝓝[>] (0 : ℝ)) (𝓝 (Lm i j))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ (ξ) (r : Bool) (x : Fin γ ⊕ Fin β),
      |radialValue (fun e => articleDoublingReferenceNeckLength data W d (.inl e)) (fun e => articleDoublingReferenceNeckLength data W d (.inr e))
          (articleDoublingReferenceLogScale data d) ξ (doublingInc r x) -
        doublingSum (articleDoublingGreenMatrix data K d).mulVecLin
          (radialNormal (fun e => articleDoublingReferenceNeckLength data W d (.inl e))
            (fun e => articleDoublingReferenceNeckLength data W d (.inr e)) (articleDoublingReferenceLogScale data d) ξ) (doublingInc r x) -
        doublingLimit Lm.mulVecLin ξ r x| ≤ ε * ‖ξ‖ := by
  set D := max |Real.log (5 / (2 * (1 / 4 : ℝ)))| |Real.log (5 / (2 * (2 : ℝ)))| + Real.log 2 with hDdef
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD1 : 0 ≤ max |Real.log (5 / (2 * (1 / 4 : ℝ)))| |Real.log (5 / (2 * (2 : ℝ)))| := (abs_nonneg _).trans (le_max_left _ _)
  have hD : 0 ≤ D := by positivity
  set l := entrySum Lm with hl
  have hl0 : 0 ≤ l := entrySum_nonneg _
  have h8 : 0 < ε / 4 := by positivity
  set E : ℝ → ℝ := fun d => entrySum (fun i j => articleDoublingNormalizedGreenMatrix data K d i j - Lm i j) with hEdef
  have hE : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin γ ⊕ Fin β, ∑ j : Fin γ ⊕ Fin β, |Lm i j - Lm i j|)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((hG i j).sub_const _).abs
    simpa using h1
  have hsT := articleDoublingReferenceLogScale_tendsto_atTop data
  have h1T : ∀ᶠ s : ℝ in atTop, (D + 1) * s⁻¹ ≤ ε / 4 := by
    have h1 : Tendsto (fun s : ℝ => (D + 1) * s⁻¹) atTop (𝓝 ((D + 1) * 0)) := tendsto_inv_atTop_zero.const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (Iic_mem_nhds h8)
  filter_upwards [hE.eventually (Iic_mem_nhds (lt_min one_pos h8)), eventually_waist_ratio W,
    hsT.eventually (eventually_ge_atTop (max 1 (4 * D))), hsT.eventually h1T,
    hsT.eventually (eventually_coupling_small (8 * (2 + 5 * (l + 1)) / ε) 1)] with d hEd hWd hsd hsd1 hsd2
  set s := articleDoublingReferenceLogScale data d with hs
  have t1 : 1 ≤ s := (le_max_left _ _).trans hsd
  have t4 : 4 * D ≤ s := (le_max_right _ _).trans hsd
  have hs00 : 0 < s := by linarith
  have hS : ∀ j, |incHeight (fun e => articleDoublingReferenceNeckLength data W d (.inl e))
      (fun e => articleDoublingReferenceNeckLength data W d (.inr e)) j - s / 2| ≤ D
    | .inl p => stackingCutLength_offset_bound (by norm_num) (hWd _) (by linarith)
    | .inr p => stackingCutLength_offset_bound (by norm_num) (hWd _) (by linarith)
  have hEd : E d ≤ min 1 (ε / 4) := hEd
  have hE1 : E d ≤ 1 := hEd.trans (min_le_left _ _)
  have hE2 : E d ≤ ε / 4 := hEd.trans (min_le_right _ _)
  have hE0 : 0 ≤ E d := entrySum_nonneg _
  have habs : |Real.log (data.waistScale d)| = s := by
    have h1 : Real.log (data.waistScale d) = -s := by rw [hs, articleDoublingReferenceLogScale, neg_neg]
    rw [h1, abs_neg, abs_of_pos hs00]
  have hGd (v x) : |(articleDoublingGreenMatrix data K d).mulVecLin v x - s * Lm.mulVecLin v x| ≤ s * E d * ‖v‖ := by
    have h1 := abs_mulVec_le_entrySum (fun i j => articleDoublingNormalizedGreenMatrix data K d i j - Lm i j) v x
    have h2 : (articleDoublingGreenMatrix data K d).mulVecLin v x - s * Lm.mulVecLin v x =
        s * Matrix.mulVec (fun i j => articleDoublingNormalizedGreenMatrix data K d i j - Lm i j) v x := by
      change (∑ j, articleDoublingGreenMatrix data K d x j * v j) - s * (∑ j, Lm x j * v j) =
        s * ∑ j, (articleDoublingGreenMatrix data K d x j / |Real.log (data.waistScale d)| - Lm x j) * v j
      rw [habs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [h2, abs_mul, abs_of_pos hs00, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hs00.le
  have hexp := Real.exp_pos (-s / 2)
  intro ξ r x
  refine (doubling_near_limit t1 t4 hl0 hE0 hS (fun v x => abs_mulVec_le_entrySum Lm v x) hGd ξ r x).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ξ))
  rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hε] at hsd2
  have a1 : (l + E d) * (5 * (s * (2 * Real.exp (-s / 2)))) ≤ (l + 1) * (5 * (s * (2 * Real.exp (-s / 2)))) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a2 : 2 * (2 * Real.exp (-s / 2)) ≤ 2 * (s * (2 * Real.exp (-s / 2))) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) t1) zero_le_two
  linarith

set_option maxHeartbeats 3200000 in
/-- **thm:reference for the doubling, from lem:sheet and the limit of `𝒢/s`.** -/
theorem doubling_reference_core (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (δ : ℝ) {B C K1 Λ0 c0 : ℝ} (n N0 : ℕ)
    (hB : 0 ≤ B) (hC : 0 < C) (data : ExactDoublingCentreOffsets (Fin γ)) (W : ExactDoublingBridgeWaists (Fin γ ⊕ Fin β))
    (K : ℝ → Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ) (Lm Tm : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ)
    (hT : Tm * ((1 / 2 : ℝ) • 1 - Lm) = 1)
    (hG : ∀ i j, Tendsto (fun d => articleDoublingNormalizedGreenMatrix data K d i j) (𝓝[>] (0 : ℝ)) (𝓝 (Lm i j)))
    (Cond : ∀ d : ℝ, (Fin γ → Ici (filledDoublingA d)) → (Fin γ → ℝ) → (Fin β → ℝ) → Prop)
    (hfar : ∀ d tF θF θH, Cond d tF θF θH → ∀ j, (tF j).val = articleDoublingFullCentreHeight data d j)
    (hsheet : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2), 0 < articleDoublingCutRadius data d ∧
      articleDoublingCutRadius data d < 1 ∧ ∀ tF θF θH, Cond d tF θF θH →
        SheetLemmaRadial hα hα1 δ (FilledPole.of_pos hd0) hd (articleDoublingCutRadius data d) tF θF θH
          (articleDoublingGreenMatrix data K d) C K1 Λ0 c0 N0 B n) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength data W d (.inl e))
      (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength data W d (.inr e)),
      ∀ tF θF θH, Cond d tF θF θH →
        HasReferenceInverse χ α δ B C K1 Λ0 c0 n N0 (fun _ : Bool => doublingSheetData hd0 hd tF θF θH (articleDoublingGreenMatrix data K d))
          (articleDoublingCutRadius data d) hF hH (doublingEquiv γ) (doublingEquiv β) (A * articleDoublingReferenceLogScale data d ^ N) := by
  set D := max |Real.log (5 / (2 * (1 / 4 : ℝ)))| |Real.log (5 / (2 * (2 : ℝ)))| + Real.log 2 with hDdef
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD1 : 0 ≤ max |Real.log (5 / (2 * (1 / 4 : ℝ)))| |Real.log (5 / (2 * (2 : ℝ)))| := (abs_nonneg _).trans (le_max_left _ _)
  have hD : 0 ≤ D := by positivity
  set t := max 1 (entrySum Tm) with htdef
  have ht : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := by linarith
  obtain ⟨A, N, s0, hA, href⟩ := reference_theorem χ hα hα1 δ (m := 3) (L := 2 + D) (B := B) (C1 := 2 * t) (C := C) (K1 := K1) (Λ0 := Λ0)
    (c0 := c0) n 0 N0 (by norm_num) (by linarith) hB (by linarith) hC
  refine ⟨A, N, hA, ?_⟩
  have hη : 0 < 1 / (2 * t) := by positivity
  have hsT := articleDoublingReferenceLogScale_tendsto_atTop data
  filter_upwards [hsheet, doubling_matrix_limit data W K Lm hG hη, eventually_waist_ratio W, eventually_centre_far data, data.waistScale_pos,
    hsT.eventually (eventually_ge_atTop (max (max 1 s0) (4 * D + 2 * |neckDNThreshold|)))] with d hsh hlim hWd hfard hτ hsd
  obtain ⟨hd0, hd, hR0, hR1, hsh⟩ := hsh
  set s := articleDoublingReferenceLogScale data d with hs
  have t1 : 1 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hsd
  have t2 : s0 ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hsd
  have t4 : 4 * D + 2 * |neckDNThreshold| ≤ s := (le_max_right _ _).trans hsd
  have hs00 : 0 < s := by linarith
  have hT1 := le_abs_self neckDNThreshold
  have hT0 := abs_nonneg neckDNThreshold
  have hSe (e) : |articleDoublingReferenceNeckLength data W d e - s / 2| ≤ D :=
    stackingCutLength_offset_bound (by norm_num) (hWd e) (by linarith)
  have hS : ∀ j, |incHeight (fun e => articleDoublingReferenceNeckLength data W d (.inl e))
      (fun e => articleDoublingReferenceNeckLength data W d (.inr e)) j - s / 2| ≤ D
    | .inl p => hSe _
    | .inr p => hSe _
  refine ⟨hd0, hd, fun e => by linarith [(abs_le.mp (hSe (.inl e))).1], fun e => by linarith [(abs_le.mp (hSe (.inr e))).1], ?_⟩
  intro tF θF θH hcond
  have hRe : articleDoublingCutRadius data d = 5 / 2 * Real.exp (-s / 2) := articleDoublingReferenceCutRadius_eq_exp data hτ
  have hlR : Real.log (articleDoublingCutRadius data d) = Real.log (5 / 2) - s / 2 := by
    rw [hRe, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hl1 : 0 ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
  have hl2 : Real.log (5 / 2) ≤ 3 / 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hscale : IsReferenceScale (fun e => articleDoublingReferenceNeckLength data W d (.inl e))
      (fun e => articleDoublingReferenceNeckLength data W d (.inr e)) (articleDoublingCutRadius data d) s 3 (2 + D) := by
    refine ⟨hR0, ?_, ?_, fun j => by linarith [(abs_le.mp (hS j)).1], fun j => ?_⟩
    · rw [hRe]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
    · rw [hlR]
      have : |Real.log (5 / 2) - s / 2| ≤ 3 / 2 + s / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have h1 := (abs_le.mp (hS j)).2
      have h2 : D ≤ D * s := le_mul_of_one_le_right hD t1
      linarith
  have hTy (y) : Tm.mulVecLin ((1 / 2 : ℝ) • y - Lm.mulVecLin y) = y := by
    have h1 : (1 / 2 : ℝ) • y - Lm.mulVecLin y = ((1 / 2 : ℝ) • 1 - Lm).mulVec y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [h1]
    change Tm.mulVec _ = _
    rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  obtain ⟨M, hM, hMi⟩ := exists_doubling_inverse (L := Lm.mulVecLin) (T := Tm.mulVecLin) ht hTy
    (fun v x => (abs_mulVec_le_entrySum Tm v x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)))
    (le_of_eq (by field_simp))
    ((radialValue (fun e => articleDoublingReferenceNeckLength data W d (.inl e))
        (fun e => articleDoublingReferenceNeckLength data W d (.inr e)) s).toLinearMap -
      doublingSum (articleDoublingGreenMatrix data K d).mulVecLin ∘ₗ
        (radialNormal (fun e => articleDoublingReferenceNeckLength data W d (.inl e))
          (fun e => articleDoublingReferenceNeckLength data W d (.inr e)) s).toLinearMap) hη.le hlim
  exact href (P := fun _ : Bool => doublingSheetData hd0 hd tF θF θH (articleDoublingGreenMatrix data K d)) t2 hscale _ _
    (doublingEquiv γ) (doublingEquiv β) (fun _ j => (hfard j).trans_eq (hfar d tF θF θH hcond j).symm)
    (fun _ => hsh tF θF θH hcond) M hM (fun v => (hMi v).trans_eq (by rw [pow_zero, mul_one]))

/-- **thm:reference for the doubling with positive genus**, `γ, β ≥ 1`. -/
theorem doubling_reference_theorem (χ : ForceProfileCutoff) (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (P : ExactDoublingFullPoleFieldFamily γ)
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (W : ExactDoublingBridgeWaists (Fin γ ⊕ Fin β))
    (hΓ : P.centres.coupling = doublingModelGamma γ β) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (A B : ℝ) (N n : ℕ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength P.centres W d (.inl e))
      (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength P.centres W d (.inr e)),
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        HasReferenceInverse χ α δ B C K1 Λ0 c0 n N0 (fun _ : Bool => doublingSheetData hd0 hd tF θF θH
            (articleDoublingGreenMatrix P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d))
          (articleDoublingCutRadius P.centres d) hF hH (doublingEquiv γ) (doublingEquiv β)
          (A * articleDoublingReferenceLogScale P.centres d ^ N) := by
  obtain ⟨B, n, hB, hsheet⟩ := doubling_sheet_lemma_radial hγ hβ P Q hΓ hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
  have hT : doublingModelDifferenceLimitInverse γ β * ((1 / 2 : ℝ) • 1 - doublingModelSheetLimit γ β) = 1 := by
    have e : (1 / 2 : ℝ) • 1 - doublingModelSheetLimit γ β = doublingModelDifferenceLimit γ β := by
      unfold doublingModelSheetLimit doublingModelDifferenceLimit
      module
    rw [e]
    exact doublingModelDifferenceLimit_inverse_mul γ β (doublingModelGamma_pos hγ hβ).ne' (doublingModelTheta_sub_gamma_pos hγ).ne'
  obtain ⟨A, N, hA, h⟩ := doubling_reference_core χ hα hα1 δ n N0 hB (by linarith) P.centres W
    (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) (doublingModelSheetLimit γ β) (doublingModelDifferenceLimitInverse γ β) hT
    (articleDoublingNormalizedGreenMatrix_tendsto_of_regularConstant hγ hβ P.centres _ hΓ
      (articleDoublingOmegaConjugatedPoleFieldRegularMatrix_entry_tendsto P Q))
    (fun d tF θF θH => (∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j) ∧
      (∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j) ∧ ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j)
    (fun d tF θF θH h => h.1)
    (hsheet.mono fun d ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, fun tF θF θH h => h5 tF θF θH h.1 h.2.1 h.2.2⟩)
  exact ⟨A, B, N, n, hA, hB, h.mono fun d ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, fun tF θF θH a b c => h5 tF θF θH ⟨a, b, c⟩⟩⟩

/-- **thm:reference for the doubling with genus zero**, `γ = 0`, `β ≥ 1`, on the whole space, without using the symmetry. -/
theorem doubling_reference_theorem_zero (χ : ForceProfileCutoff) (hβ : 1 ≤ β) (offsets : ExactDoublingCentreOffsets (Fin 0))
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (W : ExactDoublingBridgeWaists (Fin 0 ⊕ Fin β))
    (hΓ : offsets.coupling = genusZeroModelGamma0 β) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (A B : ℝ) (N n : ℕ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength offsets W d (.inl e))
      (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength offsets W d (.inr e)),
      ∀ (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ) (θH : Fin β → ℝ),
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        HasReferenceInverse χ α δ B C K1 Λ0 c0 n N0 (fun _ : Bool => doublingSheetData hd0 hd tF θF θH
            (articleDoublingGreenMatrix offsets (halfPoleRegularMatrix Q) d))
          (articleDoublingCutRadius offsets d) hF hH (doublingEquiv 0) (doublingEquiv β)
          (A * articleDoublingReferenceLogScale offsets d ^ N) := by
  obtain ⟨B, n, hB, hsheet⟩ := doubling_sheet_lemma_zero_radial hβ offsets Q hΓ hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
  let e := Equiv.emptySum (Fin 0) (Fin β)
  have hT : (genusZeroModelDifferenceLimitInverse β).submatrix e e * ((1 / 2 : ℝ) • 1 - (genusZeroModelSheetLimit β).submatrix e e) = 1 := by
    have e1 : (1 / 2 : ℝ) • 1 - (genusZeroModelSheetLimit β).submatrix e e = (genusZeroModelDifferenceLimit β).submatrix e e := by
      have e2 : (1 / 2 : ℝ) • 1 - genusZeroModelSheetLimit β = genusZeroModelDifferenceLimit β := by
        unfold genusZeroModelSheetLimit genusZeroModelDifferenceLimit
        module
      rw [← e2, Matrix.submatrix_sub, Matrix.submatrix_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        Matrix.submatrix_one_equiv]
    rw [e1, Matrix.submatrix_mul_equiv, genusZeroModelDifferenceLimit_inverse_mul β (genusZeroModelGamma0_pos hβ).ne',
      Matrix.submatrix_one_equiv]
  have hG : ∀ i j, Tendsto (fun d => articleDoublingNormalizedGreenMatrix offsets (halfPoleRegularMatrix Q) d i j) (𝓝[>] (0 : ℝ))
      (𝓝 ((genusZeroModelSheetLimit β).submatrix e e i j))
    | .inl i, _ => i.elim0
    | _, .inl j => j.elim0
    | .inr i, .inr j => by
      refine (halfNormalizedGreenMatrix_tendsto hβ offsets Q hΓ i j).congr fun d => ?_
      simp [halfNormalizedGreenMatrix, articleDoublingNormalizedGreenMatrix, articleDoublingGreenMatrix, halfPoleRegularMatrix,
        Matrix.one_apply]
  obtain ⟨A, N, hA, h⟩ := doubling_reference_core χ hα hα1 δ n N0 hB (by linarith) offsets W (halfPoleRegularMatrix Q)
    ((genusZeroModelSheetLimit β).submatrix e e) ((genusZeroModelDifferenceLimitInverse β).submatrix e e) hT hG
    (fun d tF θF θH => ∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) (fun d tF θF θH _ j => j.elim0) hsheet
  exact ⟨A, B, N, n, hA, hB, h⟩


end Steklov.Realization.Analytic
