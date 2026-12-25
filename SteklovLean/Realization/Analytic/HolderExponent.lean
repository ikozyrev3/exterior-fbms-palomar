module

public import SteklovLean.Realization.Finite.ArticleForcedHalfData
public import SteklovLean.Realization.Finite.ArticleFullMatchedData

@[expose] public section

/-! **prop:projected, continuity in the force: a smaller Hölder exponent.** On a set of diameter at most `Λ r` the scaled norm with a smaller exponent is at most `Λ` times the norm with the larger one. Hence the bridge data of a doubling with the
exponent `α'` are bridge data with every smaller exponent, on the same surface. -/
noncomputable section
open Set Metric
open scoped ENNReal Topology
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eScaledHolderNorm_exponent {s : Set E} {k : ℕ} {a a' r Λ : ℝ} (ha : a' ≤ a) (ha' : a ≤ a' + 1) (hr : 0 < r) (hΛ : 1 ≤ Λ) (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ Λ * r) (u : E → F) :
    eScaledHolderNorm s k a' r u ≤ ENNReal.ofReal Λ * eScaledHolderNorm s k a r u := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Λ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hΛ
  rw [eScaledHolderNorm, eScaledHolderNorm, mul_add]
  refine add_le_add (le_mul_of_one_le_left zero_le h1) ?_
  rw [eHolderSeminormOn, eHolderSeminormOn]
  simp only [ENNReal.mul_iSup]
  refine iSup_mono fun x => iSup_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set f := iteratedFDerivWithin ℝ k u s
  rcases (dist_nonneg (x := (x : E)) (y := y)).eq_or_lt with h | h
  · have e : (x : E) = y := dist_eq_zero.mp h.symm
    rw [e, sub_self, norm_zero, zero_div, zero_div, mul_zero, mul_zero, mul_zero]
  · set t := dist (x : E) y
    have q : (t / r) ^ (a - a') ≤ Λ := by
      have b : t / r ≤ Λ := (div_le_iff₀ hr).mpr (hs x x.2 y y.2)
      calc (t / r) ^ (a - a') ≤ Λ ^ (a - a') := Real.rpow_le_rpow (by positivity) b (by linarith)
        _ ≤ Λ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ (by linarith)
        _ = Λ := Real.rpow_one _
    have e : r ^ ((k : ℝ) + a') * (‖f x - f y‖ / t ^ a') = (t / r) ^ (a - a') * (r ^ ((k : ℝ) + a) * (‖f x - f y‖ / t ^ a)) := by
      rw [Real.div_rpow h.le hr.le, Real.rpow_sub h, Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_add hr]
      have p1 := (Real.rpow_pos_of_pos h a).ne'
      have p2 := (Real.rpow_pos_of_pos h a').ne'
      have p3 := (Real.rpow_pos_of_pos hr a).ne'
      have p4 := (Real.rpow_pos_of_pos hr a').ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right q (by positivity)

/-- **A smaller exponent**: membership and the bound. -/
theorem MemScaledHolder.exponent {s : Set E} {k : ℕ} {a a' r Λ M : ℝ} {u : E → F} (h : MemScaledHolder s k a r u) (hM : scaledHolderNorm s k a r u ≤ M) (h0 : 0 < a') (ha : a' ≤ a) (hΛ : 1 ≤ Λ) (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ Λ * r) :
    MemScaledHolder s k a' r u ∧ scaledHolderNorm s k a' r u ≤ Λ * M := by
  obtain ⟨p, p1, hr, c, fin⟩ := h
  have le := eScaledHolderNorm_exponent (k := k) ha (by linarith) hr hΛ hs u
  have fin' : ENNReal.ofReal Λ * eScaledHolderNorm s k a r u < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  refine ⟨⟨h0, ha.trans_lt p1, hr, c, le.trans_lt fin'⟩, ?_⟩
  refine (ENNReal.toReal_mono fin'.ne le).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  exact mul_le_mul_of_nonneg_left hM (by linarith)

theorem dist_ring {r : ℝ} {x y : ℝ × ℝ} (hx : x ∈ tangentRing r) (hy : y ∈ tangentRing r) : dist x y ≤ 4 * r := by
  have k (x : ℝ × ℝ) (hx : x ∈ tangentRing r) : ‖x‖ ≤ 2 * r := by
    have h : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ 2 * r := hx.2
    refine max_le ?_ ?_
    · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2])).trans h
    · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1])).trans h
  rw [dist_eq_norm]
  linarith [norm_sub_le x y, k x hx, k y hy]

theorem dist_halfAnnulus {r : ℝ} {x y : ℂ} (hx : x ∈ complexHalfAnnulus r (2 * r)) (hy : y ∈ complexHalfAnnulus r (2 * r)) : dist x y ≤ 4 * r := by
  rw [dist_eq_norm]
  linarith [norm_sub_le x y, hx.1.2, hy.1.2]

theorem dist_ball' {E : Type*} [NormedAddCommGroup E] {R : ℝ} {x y : E} (hx : x ∈ ball (0 : E) R) (hy : y ∈ ball (0 : E) R) : dist x y ≤ 4 * R := by
  rw [mem_ball_zero_iff] at hx hy
  rw [dist_eq_norm]
  linarith [norm_sub_le x y, norm_nonneg x]

variable {u : ℝ} {U V : Type} [Fintype U] [Fintype V] {A : FiniteDoublingData u U V} {τ d α α' K : ℝ}

/-- **The data of a half bridge with a smaller exponent.** -/
theorem forcedHalfData_exponent (ht : 0 < τ) (hK : 0 ≤ K) (h0 : 0 < α') (ha : α' ≤ α) {j : V} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ} (h : forcedHalfData A τ d α K j B v) : forcedHalfData A τ d α' (4 * K) j B v := by
  obtain ⟨a0, a1, a2, a3, b1, b2, b3, m, n, g, rest⟩ := h
  have q := MemScaledHolder.exponent m n h0 ha (by norm_num : (1 : ℝ) ≤ 4) fun x hx y hy => dist_ball' hx hy
  have K0 : K ≤ 4 * K := by linarith
  refine ⟨a0, a1.trans (mul_le_mul_of_nonneg_right K0 a0.le), a2.trans (mul_le_mul_of_nonneg_right K0 ht.le), a3.trans (mul_le_mul_of_nonneg_right K0 a0.le), b1, b2, b3, q.1, q.2.trans_eq (mul_assoc _ _ _).symm, fun r hr => ?_, rest⟩
  obtain ⟨g1, g2⟩ := g r hr
  have w := MemScaledHolder.exponent g1 g2 h0 ha (by norm_num : (1 : ℝ) ≤ 4) fun x hx y hy => dist_halfAnnulus hx hy
  exact ⟨w.1, w.2.trans_eq (by ring)⟩

/-- **The data of a full bridge with a smaller exponent.** -/
theorem fullMatchedData_exponent (ht : 0 < τ) (hK : 0 ≤ K) (h0 : 0 < α') (ha : α' ≤ α) {i : U} {B gap : ℝ × ℝ → ℝ} (h : fullMatchedData A τ d α K i B gap) : fullMatchedData A τ d α' (4 * K) i B gap := by
  obtain ⟨a0, a1, a2, b1, b2, b3, m, n, c, g, rest⟩ := h
  have q := MemScaledHolder.exponent m n h0 ha (by norm_num : (1 : ℝ) ≤ 4) fun x hx y hy => dist_ball' hx hy
  have K0 : K ≤ 4 * K := by linarith
  refine ⟨a0, a1.trans (mul_le_mul_of_nonneg_right K0 ht.le), a2.trans (mul_le_mul_of_nonneg_right K0 a0.le), b1, b2, b3, q.1, q.2.trans_eq (mul_assoc _ _ _).symm,
    fun x hx => ⟨(c x hx).1, (c x hx).2.1, (c x hx).2.2.1, (c x hx).2.2.2.trans (mul_le_mul_of_nonneg_right K0 (sq_nonneg _))⟩, fun r hr => ?_, rest⟩
  obtain ⟨g1, g2⟩ := g r hr
  have w := MemScaledHolder.exponent g1 g2 h0 ha (by norm_num : (1 : ℝ) ≤ 4) fun x hx y hy => dist_ring hx hy
  exact ⟨w.1, w.2.trans_eq (by ring)⟩


end Steklov.Realization.Analytic
