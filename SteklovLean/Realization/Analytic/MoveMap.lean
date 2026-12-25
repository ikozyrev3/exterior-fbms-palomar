module

public import SteklovLean.Realization.Analytic.MovingCentres
public import SteklovLean.Realization.Analytic.StackingSheetChart

@[expose] public section

/-! **prop:operator, lem:continuity: the identification of the sheets for different forces.** `moveMap` moves the centres `(τ_j, c_j)` to `(τ_j, c_j) + Δ_j` and dilates the disks around them by
`1 + μ_j`. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- The displacement of all centres. -/
def moveSum (ρ : ℝ) (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ∑ j, moveField ρ (τ j) (c j) (Δ j) (μ j) p

/-- **The identification**: translation and dilation near every centre, the identity at distance `≥ 2ρ` from the centres. -/
def moveMap (ρ : ℝ) (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := p + moveSum ρ τ c Δ μ p

theorem centred_periodic (t₀ θ₀ : ℝ) (p : ℝ × ℝ) : centred t₀ θ₀ (p.1, p.2 + 2 * Real.pi) = centred t₀ θ₀ p := by
  unfold centred
  rw [show p.2 + 2 * Real.pi - θ₀ = p.2 - θ₀ + 2 * Real.pi by ring, wrap_add]

/-- The identification commutes with the rotation by `2π`. -/
theorem moveMap_periodic (ρ : ℝ) (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) (p : ℝ × ℝ) :
    moveMap ρ τ c Δ μ (p.1, p.2 + 2 * Real.pi) = moveMap ρ τ c Δ μ p + (0, 2 * Real.pi) := by
  unfold moveMap moveSum moveField
  simp only [centred_periodic]
  ext <;> simp <;> ring

section
variable {ρ : ℝ} (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) (τ c : ι → ℝ)
include hρ hπ

/-- **The identification is smooth jointly in the displacements and the point.** -/
theorem moveMap_contDiff : ContDiff ℝ ∞ fun x : ((ι → ℝ × ℝ) × (ι → ℝ)) × (ℝ × ℝ) => moveMap ρ τ c x.1.1 x.1.2 x.2 := by
  unfold moveMap moveSum
  refine contDiff_snd.add (ContDiff.sum fun j _ => ?_)
  exact (moveField_contDiff hρ hπ (τ j) (c j)).comp (g := fun x : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => moveField ρ (τ j) (c j) x.1.1 x.1.2 x.2)
    (f := fun x : ((ι → ℝ × ℝ) × (ι → ℝ)) × (ℝ × ℝ) => ((x.1.1 j, x.1.2 j), x.2)) (by fun_prop)

theorem moveMap_contDiff_point (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) : ContDiff ℝ ∞ (moveMap ρ τ c Δ μ) :=
  (moveMap_contDiff hρ hπ τ c).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((Δ, μ), p))
end

/-- The displacements are small: the map is a perturbation of the identity with Lipschitz constant `1/2`. -/
def SmallMove (ρ : ℝ) (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) : Prop :=
  ∀ p q, ‖moveSum ρ τ c Δ μ p - moveSum ρ τ c Δ μ q‖ ≤ 1 / 2 * ‖p - q‖

/-- Displacements with `∑ (|Δ_j|/ρ + |μ_j|) ≤ κ` are small. -/
theorem exists_smallMove : ∃ κ : ℝ, 0 < κ ∧ ∀ {ι : Type*} [Fintype ι] {ρ : ℝ}, 0 < ρ → 2 * ρ < Real.pi → ∀ (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ),
    ∑ j, (‖Δ j‖ / ρ + |μ j|) ≤ κ → SmallMove ρ τ c Δ μ := by
  obtain ⟨K, hK, flat⟩ := exists_moveFlat_lipschitz
  refine ⟨1 / (2 * K), by positivity, fun {ι} _ {ρ} hρ hπ τ c Δ μ h p q => ?_⟩
  unfold moveSum
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j, K * (‖Δ j‖ / ρ + |μ j|) * ‖p - q‖ := norm_sum_le_of_le _ fun j _ =>
        moveField_lipschitz hρ hπ (τ j) (c j) (by positivity) (Δ j) (μ j) (flat hρ (Δ j) (μ j)) p q
    _ = K * (∑ j, (‖Δ j‖ / ρ + |μ j|)) * ‖p - q‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ K * (1 / (2 * K)) * ‖p - q‖ := by gcongr
    _ = 1 / 2 * ‖p - q‖ := by field_simp

section
variable {ρ : ℝ} {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ} (h : SmallMove ρ τ c Δ μ)
include h

theorem SmallMove.lower (p q : ℝ × ℝ) : 1 / 2 * ‖p - q‖ ≤ ‖moveMap ρ τ c Δ μ p - moveMap ρ τ c Δ μ q‖ := by
  have h1 := h p q
  have h2 := norm_sub_norm_le (p - q) (-(moveSum ρ τ c Δ μ p - moveSum ρ τ c Δ μ q))
  rw [norm_neg, sub_neg_eq_add] at h2
  unfold moveMap
  rw [add_sub_add_comm]
  linarith

theorem SmallMove.upper (p q : ℝ × ℝ) : ‖moveMap ρ τ c Δ μ p - moveMap ρ τ c Δ μ q‖ ≤ 3 / 2 * ‖p - q‖ := by
  unfold moveMap
  rw [add_sub_add_comm]
  linarith [norm_add_le (p - q) (moveSum ρ τ c Δ μ p - moveSum ρ τ c Δ μ q), h p q]

theorem SmallMove.injective : Function.Injective (moveMap ρ τ c Δ μ) := fun p q e => by
  have := h.lower p q
  rw [e, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem SmallMove.surjective : Function.Surjective (moveMap ρ τ c Δ μ) := by
  have ha : ApproximatesLinearOn (moveMap ρ τ c Δ μ) ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) univ (1 / 2) := by
    intro p _ q _
    have e : moveMap ρ τ c Δ μ p - moveMap ρ τ c Δ μ q - ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (p - q) =
        moveSum ρ τ c Δ μ p - moveSum ρ τ c Δ μ q := by
      change p + moveSum ρ τ c Δ μ p - (q + moveSum ρ τ c Δ μ q) - (p - q) = _
      abel
    rw [e]
    exact (h p q).trans (le_of_eq (by norm_num))
  refine ha.surjective (Or.inr ?_)
  have : ‖(((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖₊ = 1 := by
    rw [← NNReal.coe_inj]
    exact ContinuousLinearMap.norm_id
  rw [this, inv_one, ← NNReal.coe_lt_coe]
  norm_num
end

/-- The disks of radius `2ρ` around the centres are disjoint. -/
def MovesApart (ρ : ℝ) (τ c : ι → ℝ) : Prop := ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ 2 * ρ → 2 * ρ ≤ holeDist (τ j) (c j) p

section
variable {ρ : ℝ} (hρ : 0 < ρ) {τ c : ι → ℝ} (Δ : ι → ℝ × ℝ) (μ : ι → ℝ)
include hρ

theorem moveSum_eq_of_near (ha : MovesApart ρ τ c) (j : ι) {p : ℝ × ℝ} (hp : holeDist (τ j) (c j) p ≤ 2 * ρ) : moveSum ρ τ c Δ μ p = moveField ρ (τ j) (c j) (Δ j) (μ j) p :=
  Finset.sum_eq_single j (fun i _ hij => moveField_far hρ _ _ _ _ (ha j i hij.symm p hp)) fun hj => absurd (Finset.mem_univ j) hj

/-- **Near a centre the identification is a translation with a dilation.** -/
theorem moveMap_near (ha : MovesApart ρ τ c) (j : ι) {p : ℝ × ℝ} (hp : holeDist (τ j) (c j) p ≤ ρ) :
    moveMap ρ τ c Δ μ p = p + (Δ j + μ j • centred (τ j) (c j) p) := by
  unfold moveMap
  rw [moveSum_eq_of_near hρ Δ μ ha j (by linarith), moveField_near hρ _ _ _ _ hp]

theorem moveMap_far {p : ℝ × ℝ} (hp : ∀ j, 2 * ρ ≤ holeDist (τ j) (c j) p) : moveMap ρ τ c Δ μ p = p := by
  unfold moveMap moveSum
  rw [Finset.sum_eq_zero fun j _ => moveField_far hρ _ _ _ _ (hp j), add_zero]

/-- The coordinate centred at the new centre. -/
theorem centred_moveMap (ha : MovesApart ρ τ c) (j : ι) {p : ℝ × ℝ} (hp : holeDist (τ j) (c j) p ≤ ρ) (hm : |1 + μ j| * ρ < Real.pi) :
    centred (τ j + (Δ j).1) (c j + (Δ j).2) (moveMap ρ τ c Δ μ p) = (1 + μ j) • centred (τ j) (c j) p := by
  rw [moveMap_near hρ Δ μ ha j hp]
  refine Prod.ext ?_ ?_
  · change p.1 + ((Δ j).1 + μ j * (p.1 - τ j)) - (τ j + (Δ j).1) = (1 + μ j) * (p.1 - τ j)
    ring
  · change wrap (p.2 + ((Δ j).2 + μ j * wrap (p.2 - c j)) - (c j + (Δ j).2)) = (1 + μ j) * wrap (p.2 - c j)
    have h1 : |(1 + μ j) * wrap (p.2 - c j)| < Real.pi := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ((abs_wrap_le_holeDist _ _ _).trans hp) (abs_nonneg _)).trans_lt hm
    have e : wrap (p.2 - c j) + μ j * wrap (p.2 - c j) = (1 + μ j) * wrap (p.2 - c j) := by ring
    rw [show p.2 + ((Δ j).2 + μ j * wrap (p.2 - c j)) - (c j + (Δ j).2) = p.2 - c j + μ j * wrap (p.2 - c j) by ring, wrap_add_of_small (by rw [e]; exact h1), e]

/-- **Holes go to holes**: the distance to the new centre is the old distance times `1 + μ_j`. -/
theorem holeDist_moveMap (ha : MovesApart ρ τ c) (j : ι) {p : ℝ × ℝ} (hp : holeDist (τ j) (c j) p ≤ ρ) (hm : |1 + μ j| * ρ < Real.pi) :
    holeDist (τ j + (Δ j).1) (c j + (Δ j).2) (moveMap ρ τ c Δ μ p) = |1 + μ j| * holeDist (τ j) (c j) p := by
  have h := centred_moveMap hρ Δ μ ha j hp hm
  have e (t θ : ℝ) (p : ℝ × ℝ) : holeDist t θ p = √((centred t θ p).1 ^ 2 + (centred t θ p).2 ^ 2) := rfl
  rw [e, h, e, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  change ((1 + μ j) * (centred (τ j) (c j) p).1) ^ 2 + ((1 + μ j) * (centred (τ j) (c j) p).2) ^ 2 = _
  ring
end

/-- The moves are tangential along the edge `t = a`: a centre lies on the edge and moves along it, or its distance to the edge is greater than `2ρ`. -/
def EdgeMoves (a ρ : ℝ) (τ : ι → ℝ) (Δ : ι → ℝ × ℝ) : Prop := ∀ j, (τ j = a ∧ (Δ j).1 = 0) ∨ a + 2 * ρ < τ j

section
variable {a ρ : ℝ} (hρ : 0 < ρ) {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ} (he : EdgeMoves a ρ τ Δ)
include hρ he

/-- **The edge is preserved.** -/
theorem moveMap_edge (θ : ℝ) : (moveMap ρ τ c Δ μ (a, θ)).1 = a := by
  unfold moveMap moveSum
  rw [Prod.fst_add, Prod.fst_sum, Finset.sum_eq_zero, add_zero]
  intro j _
  rcases he j with ⟨h1, h2⟩ | h
  · change moveCut (ρ⁻¹ • centred (τ j) (c j) (a, θ)) * ((Δ j).1 + μ j * (a - τ j)) = 0
    rw [h1, h2]
    ring
  · rw [moveField_far hρ]
    · rfl
    · refine le_trans ?_ (abs_height_le_holeDist _ _ _)
      rw [abs_sub_comm]
      exact le_trans (by change 2 * ρ ≤ τ j - a; linarith) (le_abs_self _)

theorem SmallMove.edge_lower (h : SmallMove ρ τ c Δ μ) (p : ℝ × ℝ) : |(moveMap ρ τ c Δ μ p).1 - p.1| ≤ 1 / 2 * |p.1 - a| := by
  have h1 := h p (a, p.2)
  have e1 : ‖p - (a, p.2)‖ = |p.1 - a| := by simp [Prod.norm_def]
  have e2 : (moveSum ρ τ c Δ μ (a, p.2)).1 = 0 := by
    have := moveMap_edge (c := c) (μ := μ) hρ he p.2
    unfold moveMap at this
    rw [Prod.fst_add] at this
    linarith
  have h2 := (norm_fst_le _).trans h1
  rw [e1, Prod.fst_sub, e2, sub_zero, Real.norm_eq_abs] at h2
  unfold moveMap
  rw [Prod.fst_add, add_sub_cancel_left]
  exact h2

/-- **The closed sheet `t ≥ a` goes onto itself.** -/
theorem SmallMove.half_plane (h : SmallMove ρ τ c Δ μ) (p : ℝ × ℝ) : a ≤ (moveMap ρ τ c Δ μ p).1 ↔ a ≤ p.1 := by
  have h1 := h.edge_lower hρ he p
  rcases le_total a p.1 with hp | hp
  · rw [abs_of_nonneg (by linarith : 0 ≤ p.1 - a)] at h1
    exact ⟨fun _ => hp, fun _ => by linarith [(abs_le.mp h1).1]⟩
  · rw [abs_of_nonpos (by linarith : p.1 - a ≤ 0)] at h1
    constructor
    · intro h2
      linarith [(abs_le.mp h1).2]
    · intro h2
      linarith [(abs_le.mp h1).1]

/-- **The transverse normal lines of the edge are preserved**: `∂_t` of the angle vanishes on the edge. -/
theorem moveMap_normal (hπ : 2 * ρ < Real.pi) (θ : ℝ) : HasDerivAt (fun t => (moveMap ρ τ c Δ μ (t, θ)).2) 0 a := by
  have hf (j : ι) : HasDerivAt (fun t => (moveField ρ (τ j) (c j) (Δ j) (μ j) (t, θ)).2) 0 a := by
    rcases he j with ⟨h1, -⟩ | h
    · have hc : HasDerivAt (fun t : ℝ => (4 - ((ρ⁻¹ * (t - τ j)) ^ 2 + (ρ⁻¹ * wrap (θ - c j)) ^ 2)) / 3) 0 a := by
        have h2 := ((((((hasDerivAt_id a).sub_const (τ j)).const_mul ρ⁻¹).pow 2).add_const ((ρ⁻¹ * wrap (θ - c j)) ^ 2)).const_sub 4).div_const 3
        refine h2.congr_deriv ?_
        simp [h1]
      have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero ((4 - ((ρ⁻¹ * (a - τ j)) ^ 2 + (ρ⁻¹ * wrap (θ - c j)) ^ 2)) / 3)
      have h3 := (hs.hasDerivAt.comp a hc).mul_const ((Δ j).2 + μ j * wrap (θ - c j))
      rw [mul_zero, zero_mul] at h3
      exact h3
    · have hn : ∀ᶠ t in 𝓝 a, (moveField ρ (τ j) (c j) (Δ j) (μ j) (t, θ)).2 = 0 := by
        have hc : Continuous fun t : ℝ => τ j - t := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 2 * ρ < τ j - a by linarith))] with t ht
        rw [moveField_far hρ]
        · rfl
        · refine le_trans ?_ (abs_height_le_holeDist _ _ _)
          rw [abs_sub_comm]
          exact ht.le.trans (le_abs_self _)
      exact (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hn
  have h := (hasDerivAt_const a θ).add (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hf j)
  rw [Finset.sum_const_zero, add_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  unfold moveMap moveSum
  change θ + (∑ j, moveField ρ (τ j) (c j) (Δ j) (μ j) (t, θ)).2 = θ + ∑ j, (moveField ρ (τ j) (c j) (Δ j) (μ j) (t, θ)).2
  rw [Prod.snd_sum]
end

theorem moveMap_periodic_int (ρ : ℝ) (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) (p : ℝ × ℝ) (n : ℤ) :
    moveMap ρ τ c Δ μ (p + (0, 2 * Real.pi * n)) = moveMap ρ τ c Δ μ p + (0, 2 * Real.pi * n) := by
  have e (j : ι) : centred (τ j) (c j) (p + (0, 2 * Real.pi * n)) = centred (τ j) (c j) p := by
    refine Prod.ext (by simp [centred]) ?_
    change wrap (p.2 + 2 * Real.pi * n - c j) = wrap (p.2 - c j)
    rw [show p.2 + 2 * Real.pi * n - c j = p.2 - c j + 2 * Real.pi * n by ring, wrap_add_int]
  unfold moveMap moveSum moveField
  simp only [e]
  abel

/-- **The domain outside the holes goes onto the domain outside the moved holes.** -/
theorem SmallMove.outside {ρ : ℝ} (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ} (h : SmallMove ρ τ c Δ μ) (ha : MovesApart ρ τ c)
    (hμ : ∀ j, 0 < 1 + μ j) (hm : ∀ j, (1 + μ j) * ρ < Real.pi) (j : ι) {r : ℝ} (hr : r ≤ ρ) (p : ℝ × ℝ) :
    holeDist (τ j + (Δ j).1) (c j + (Δ j).2) (moveMap ρ τ c Δ μ p) ≤ (1 + μ j) * r ↔ holeDist (τ j) (c j) p ≤ r := by
  have hm' : |1 + μ j| * ρ < Real.pi := by rw [abs_of_pos (hμ j)]; exact hm j
  constructor
  · intro hq
    let z' := centred (τ j + (Δ j).1) (c j + (Δ j).2) (moveMap ρ τ c Δ μ p)
    let z : ℝ × ℝ := (1 + μ j)⁻¹ • z'
    have ez : (1 + μ j) • z = z' := by simp only [z]; rw [smul_smul, mul_inv_cancel₀ (hμ j).ne', one_smul]
    have hz : √(z.1 ^ 2 + z.2 ^ 2) ≤ r := by
      have e : √(z'.1 ^ 2 + z'.2 ^ 2) = (1 + μ j) * √(z.1 ^ 2 + z.2 ^ 2) := by
        rw [← ez, ← Real.sqrt_sq (hμ j).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hμ j).le]
        congr 1
        change ((1 + μ j) * z.1) ^ 2 + ((1 + μ j) * z.2) ^ 2 = _
        ring
      have hq : √(z'.1 ^ 2 + z'.2 ^ 2) ≤ (1 + μ j) * r := hq
      rw [e] at hq
      exact le_of_mul_le_mul_left hq (hμ j)
    have z2 : |z.2| < Real.pi := by linarith [abs_snd_le_radius z]
    let q₀ : ℝ × ℝ := (τ j + z.1, c j + z.2)
    have cq : centred (τ j) (c j) q₀ = z := by
      refine Prod.ext (by simp [centred, q₀]) ?_
      change wrap (c j + z.2 - c j) = z.2
      rw [add_sub_cancel_left, wrap_of_abs_lt z2]
    have dq : holeDist (τ j) (c j) q₀ = √(z.1 ^ 2 + z.2 ^ 2) := by
      change √((centred (τ j) (c j) q₀).1 ^ 2 + (centred (τ j) (c j) q₀).2 ^ 2) = _
      rw [cq]
    have Dq : moveMap ρ τ c Δ μ q₀ = (τ j + (Δ j).1, c j + (Δ j).2) + z' := by
      rw [moveMap_near hρ Δ μ ha j (by rw [dq]; linarith), cq, ← ez]
      refine Prod.ext ?_ ?_
      · change τ j + z.1 + ((Δ j).1 + μ j * z.1) = τ j + (Δ j).1 + (1 + μ j) * z.1
        ring
      · change c j + z.2 + ((Δ j).2 + μ j * z.2) = c j + (Δ j).2 + (1 + μ j) * z.2
        ring
    let n : ℤ := round (((moveMap ρ τ c Δ μ p).2 - (c j + (Δ j).2)) / (2 * Real.pi))
    have Dp : moveMap ρ τ c Δ μ p = moveMap ρ τ c Δ μ (q₀ + (0, 2 * Real.pi * n)) := by
      rw [moveMap_periodic_int, Dq]
      refine Prod.ext ?_ ?_
      · change _ = τ j + (Δ j).1 + ((moveMap ρ τ c Δ μ p).1 - (τ j + (Δ j).1)) + 0
        ring
      · change _ = c j + (Δ j).2 + wrap ((moveMap ρ τ c Δ μ p).2 - (c j + (Δ j).2)) + 2 * Real.pi * n
        unfold wrap
        ring
    rw [h.injective Dp]
    have e : q₀ + (0, 2 * Real.pi * n) = (q₀.1, q₀.2 + n * (2 * Real.pi)) := Prod.ext (add_zero _) (by change q₀.2 + 2 * Real.pi * n = _; ring)
    rw [e, holeDist_shift]
    exact dq.trans_le hz
  · intro hp
    rw [holeDist_moveMap hρ Δ μ ha j (hp.trans hr) hm', abs_of_pos (hμ j)]
    exact mul_le_mul_of_nonneg_left hp (hμ j).le


end Steklov.Realization.Analytic
