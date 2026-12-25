module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SteklovLean.Realization.Analytic.JetCalculus

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The conjugated Jacobi operator and the conormal of an immersion chart, in terms of jets**, for lem:coefficient. A jet of order two on a patch
`D` in the coordinates `(v, φ)` is a family `u 0, …, u 5` = `u, u_v, u_φ, u_vv, u_vφ, u_φφ`; the derivatives are taken inside `D`, so patches with
boundary are allowed. -/
noncomputable section
namespace Steklov.Realization.Analytic.Jets

/-- The families `u 1, …, u 5` are the partial derivatives of `u 0` on the patch `D`. -/
structure IsJet (D : Set (ℝ × ℝ)) (u : Fin 6 → ℝ × ℝ → ℝ) : Prop where
  d1 : ∀ p ∈ D, HasDerivWithinAt (fun t => u 0 (t, p.2)) (u 1 p) {t | (t, p.2) ∈ D} p.1
  d2 : ∀ p ∈ D, HasDerivWithinAt (fun t => u 0 (p.1, t)) (u 2 p) {t | (p.1, t) ∈ D} p.2
  d11 : ∀ p ∈ D, HasDerivWithinAt (fun t => u 1 (t, p.2)) (u 3 p) {t | (t, p.2) ∈ D} p.1
  d12 : ∀ p ∈ D, HasDerivWithinAt (fun t => u 1 (p.1, t)) (u 4 p) {t | (p.1, t) ∈ D} p.2
  d21 : ∀ p ∈ D, HasDerivWithinAt (fun t => u 2 (t, p.2)) (u 4 p) {t | (t, p.2) ∈ D} p.1
  d22 : ∀ p ∈ D, HasDerivWithinAt (fun t => u 2 (p.1, t)) (u 5 p) {t | (p.1, t) ∈ D} p.2

/-- The entries: `inl (k, j)` is the derivative number `j + 1` of the component `k` of the chart (the values of the chart do not enter), `inr j` is
the entry `j` of the jet of the conjugating factor. -/
abbrev Entry := (Fin 3 × Fin 5) ⊕ Fin 6

section Algebra
variable (a : Entry → ℝ)

/-- The scalar product of two derivatives of the chart. -/
def dot (i j : Fin 5) : ℝ := a (.inl (0, i)) * a (.inl (0, j)) + a (.inl (1, i)) * a (.inl (1, j)) + a (.inl (2, i)) * a (.inl (2, j))
/-- The determinant of the induced metric `g = (X_v·X_v, X_v·X_φ; X_v·X_φ, X_φ·X_φ)`. -/
def gdet : ℝ := dot a 0 0 * dot a 1 1 - dot a 0 1 * dot a 0 1
/-- The inverse metric. -/
def i11 : ℝ := dot a 1 1 * (gdet a)⁻¹
def i12 : ℝ := -(dot a 0 1 * (gdet a)⁻¹)
def i22 : ℝ := dot a 0 0 * (gdet a)⁻¹
/-- `X_i · (X_v × X_φ)`. -/
def trip (i : Fin 5) : ℝ :=
  a (.inl (0, i)) * (a (.inl (1, 0)) * a (.inl (2, 1)) - a (.inl (2, 0)) * a (.inl (1, 1))) +
  a (.inl (1, i)) * (a (.inl (2, 0)) * a (.inl (0, 1)) - a (.inl (0, 0)) * a (.inl (2, 1))) +
  a (.inl (2, i)) * (a (.inl (0, 0)) * a (.inl (1, 1)) - a (.inl (1, 0)) * a (.inl (0, 1)))
/-- The second fundamental form `X_ij · ν`, `ν = (X_v × X_φ)/|X_v × X_φ|`, `|X_v × X_φ|² = det g` (`gdet_eq_cross`); `i = 2, 3, 4` for `vv, vφ, φφ`. -/
def sff (i : Fin 5) : ℝ := trip a i * (Real.sqrt (gdet a))⁻¹
/-- `|A|² = tr((g⁻¹h)²)`. -/
def normA : ℝ :=
  (i11 a * sff a 2 + i12 a * sff a 3) * (i11 a * sff a 2 + i12 a * sff a 3) +
  2 * ((i11 a * sff a 3 + i12 a * sff a 4) * (i12 a * sff a 2 + i22 a * sff a 3)) +
  (i12 a * sff a 3 + i22 a * sff a 4) * (i12 a * sff a 3 + i22 a * sff a 4)
/-- The Christoffel symbols `Γ^v_i = g^{vl} X_i·X_l` and `Γ^φ_i`, `i = 2, 3, 4` for `vv, vφ, φφ`. -/
def chr1 (i : Fin 5) : ℝ := i11 a * dot a i 0 + i12 a * dot a i 1
def chr2 (i : Fin 5) : ℝ := i12 a * dot a i 0 + i22 a * dot a i 1
/-- `g^{ij} Γ^k_ij`. -/
def drift1 : ℝ := i11 a * chr1 a 2 + 2 * (i12 a * chr1 a 3) + i22 a * chr1 a 4
def drift2 : ℝ := i11 a * chr2 a 2 + 2 * (i12 a * chr2 a 3) + i22 a * chr2 a 4

/-- The Jacobi operator `Δ_g w + |A|² w`, with `Δ_g w = g^{ij}(w_ij - Γ^k_ij w_k)`, on the jet `w`. -/
def jacobi (w : Fin 6 → ℝ) : ℝ :=
  i11 a * (w 3 - chr1 a 2 * w 1 - chr2 a 2 * w 2) + 2 * (i12 a * (w 4 - chr1 a 3 * w 1 - chr2 a 3 * w 2)) +
    i22 a * (w 5 - chr1 a 4 * w 1 - chr2 a 4 * w 2) + normA a * w 0

/-- The jet of `1/ω`. -/
def recip : Fin 6 → ℝ :=
  let q := (a (.inr 0))⁻¹
  ![q, -(a (.inr 1) * (q * q)), -(a (.inr 2) * (q * q)),
    2 * (a (.inr 1) * a (.inr 1) * (q * (q * q))) - a (.inr 3) * (q * q),
    2 * (a (.inr 1) * a (.inr 2) * (q * (q * q))) - a (.inr 4) * (q * q),
    2 * (a (.inr 2) * a (.inr 2) * (q * (q * q))) - a (.inr 5) * (q * q)]

/-- The jet of a product. -/
def prodJet (q u : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![q 0 * u 0, q 1 * u 0 + q 0 * u 1, q 2 * u 0 + q 0 * u 2, q 3 * u 0 + 2 * (q 1 * u 1) + q 0 * u 3,
    q 4 * u 0 + q 1 * u 2 + q 2 * u 1 + q 0 * u 4, q 5 * u 0 + 2 * (q 2 * u 2) + q 0 * u 5]

/-- **The conjugated Jacobi operator** `ω (Δ_g + |A|²)(ω⁻¹ u)`. -/
def conjJacobi (u : Fin 6 → ℝ) : ℝ := a (.inr 0) * jacobi a (prodJet (recip a) u)

/-- Its coefficients. -/
def coef : Fin 6 → ℝ :=
  ![a (.inr 0) * jacobi a (recip a),
    a (.inr 0) * (2 * (i11 a * recip a 1) + 2 * (i12 a * recip a 2) - drift1 a * recip a 0),
    a (.inr 0) * (2 * (i22 a * recip a 2) + 2 * (i12 a * recip a 1) - drift2 a * recip a 0),
    a (.inr 0) * (i11 a * recip a 0), a (.inr 0) * (2 * (i12 a * recip a 0)), a (.inr 0) * (i22 a * recip a 0)]

theorem conjJacobi_eq (u : Fin 6 → ℝ) : conjJacobi a u = ∑ m, coef a m * u m := by
  simp only [conjJacobi, jacobi, coef, prodJet, drift1, drift2, Fin.sum_univ_six, Matrix.cons_val]
  ring

/-- The coefficients of the conormal derivative on `{v = const}`: `√g^{vv} ∂_v + g^{vφ}(g^{vv})^{-1/2} ∂_φ`. -/
def con1 : ℝ := Real.sqrt (i11 a)
def con2 : ℝ := i12 a * (Real.sqrt (i11 a))⁻¹

/-- The `φ`-derivatives of the metric, of the determinant and of these coefficients. -/
def dE : ℝ := 2 * dot a 0 3
def dF : ℝ := dot a 3 1 + dot a 0 4
def dG : ℝ := 2 * dot a 1 4
def ddet : ℝ := dE a * dot a 1 1 + dot a 0 0 * dG a - 2 * (dot a 0 1 * dF a)
def di11 : ℝ := dG a * (gdet a)⁻¹ - dot a 1 1 * (ddet a * ((gdet a)⁻¹ * (gdet a)⁻¹))
def di12 : ℝ := -(dF a * (gdet a)⁻¹ - dot a 0 1 * (ddet a * ((gdet a)⁻¹ * (gdet a)⁻¹)))
def dcon1 : ℝ := di11 a * ((1 / 2) * (Real.sqrt (i11 a))⁻¹)
def dcon2 : ℝ := di12 a * (Real.sqrt (i11 a))⁻¹ - i12 a * (dcon1 a * ((Real.sqrt (i11 a))⁻¹ * (Real.sqrt (i11 a))⁻¹))


end Algebra

/-- The domain: `det g ≥ 1/K` and `ω ≥ 1/K`. -/
def Dom (K : ℝ) (a : Entry → ℝ) : Prop := 1 ≤ K * gdet a ∧ 1 ≤ K * a (.inr 0)

theorem below_gdet : Below Dom gdet := ⟨1, 1, le_rfl, fun K _ a _ h => by rw [one_mul, pow_one]; exact h.1⟩
theorem below_factor : Below Dom fun a => a (.inr 0) := ⟨1, 1, le_rfl, fun K _ a _ h => by rw [one_mul, pow_one]; exact h.2⟩

theorem tame_dot (i j : Fin 5) : Tame Dom fun a => dot a i j :=
  (((Tame.entry _).mul (.entry _)).add ((Tame.entry _).mul (.entry _))).add ((Tame.entry _).mul (.entry _))
theorem tame_gdet : Tame Dom gdet := ((tame_dot 0 0).mul (tame_dot 1 1)).sub ((tame_dot 0 1).mul (tame_dot 0 1))
theorem tame_gdet_inv : Tame Dom fun a => (gdet a)⁻¹ := tame_gdet.inv below_gdet
theorem tame_i11 : Tame Dom i11 := (tame_dot 1 1).mul tame_gdet_inv
theorem tame_i12 : Tame Dom i12 := ((tame_dot 0 1).mul tame_gdet_inv).neg
theorem tame_i22 : Tame Dom i22 := (tame_dot 0 0).mul tame_gdet_inv
theorem tame_trip (i : Fin 5) : Tame Dom fun a => trip a i :=
  (((Tame.entry _).mul (((Tame.entry _).mul (.entry _)).sub ((Tame.entry _).mul (.entry _)))).add
    ((Tame.entry _).mul (((Tame.entry _).mul (.entry _)).sub ((Tame.entry _).mul (.entry _))))).add
    ((Tame.entry _).mul (((Tame.entry _).mul (.entry _)).sub ((Tame.entry _).mul (.entry _))))
theorem tame_sff (i : Fin 5) : Tame Dom fun a => sff a i := (tame_trip i).mul ((tame_gdet.sqrt below_gdet).inv below_gdet.sqrt)
theorem tame_normA : Tame Dom normA := by
  have s1 := (tame_i11.mul (tame_sff 2)).add (tame_i12.mul (tame_sff 3))
  have s2 := (tame_i11.mul (tame_sff 3)).add (tame_i12.mul (tame_sff 4))
  have s3 := (tame_i12.mul (tame_sff 2)).add (tame_i22.mul (tame_sff 3))
  have s4 := (tame_i12.mul (tame_sff 3)).add (tame_i22.mul (tame_sff 4))
  exact ((s1.mul s1).add ((Tame.const 2).mul (s2.mul s3))).add (s4.mul s4)
theorem tame_chr1 (i : Fin 5) : Tame Dom fun a => chr1 a i := (tame_i11.mul (tame_dot i 0)).add (tame_i12.mul (tame_dot i 1))
theorem tame_chr2 (i : Fin 5) : Tame Dom fun a => chr2 a i := (tame_i12.mul (tame_dot i 0)).add (tame_i22.mul (tame_dot i 1))
theorem tame_drift1 : Tame Dom drift1 :=
  ((tame_i11.mul (tame_chr1 2)).add ((Tame.const 2).mul (tame_i12.mul (tame_chr1 3)))).add (tame_i22.mul (tame_chr1 4))
theorem tame_drift2 : Tame Dom drift2 :=
  ((tame_i11.mul (tame_chr2 2)).add ((Tame.const 2).mul (tame_i12.mul (tame_chr2 3)))).add (tame_i22.mul (tame_chr2 4))

theorem tame_recip (m : Fin 6) : Tame Dom fun a => recip a m := by
  have q : Tame Dom fun a : Entry → ℝ => (a (.inr 0))⁻¹ := (Tame.entry _).inv below_factor
  have q2 := q.mul q
  have q3 := q.mul q2
  fin_cases m
  · exact q
  · exact ((Tame.entry _).mul q2).neg
  · exact ((Tame.entry _).mul q2).neg
  · exact ((Tame.const 2).mul (((Tame.entry _).mul (.entry _)).mul q3)).sub ((Tame.entry _).mul q2)
  · exact ((Tame.const 2).mul (((Tame.entry _).mul (.entry _)).mul q3)).sub ((Tame.entry _).mul q2)
  · exact ((Tame.const 2).mul (((Tame.entry _).mul (.entry _)).mul q3)).sub ((Tame.entry _).mul q2)

theorem tame_jacobi {w : (Entry → ℝ) → Fin 6 → ℝ} (hw : ∀ m, Tame Dom fun a => w a m) : Tame Dom fun a => jacobi a (w a) :=
  (((tame_i11.mul (((hw 3).sub ((tame_chr1 2).mul (hw 1))).sub ((tame_chr2 2).mul (hw 2)))).add
    ((Tame.const 2).mul (tame_i12.mul (((hw 4).sub ((tame_chr1 3).mul (hw 1))).sub ((tame_chr2 3).mul (hw 2)))))).add
    (tame_i22.mul (((hw 5).sub ((tame_chr1 4).mul (hw 1))).sub ((tame_chr2 4).mul (hw 2))))).add (tame_normA.mul (hw 0))

/-- **The coefficients of the conjugated Jacobi operator are tame functions of the jets.** -/
theorem tame_coef (m : Fin 6) : Tame Dom fun a => coef a m := by
  have q := tame_recip
  have o : Tame Dom fun a : Entry → ℝ => a (.inr 0) := .entry _
  have two : Tame Dom fun _ : Entry → ℝ => (2 : ℝ) := .const 2
  fin_cases m
  · exact o.mul (tame_jacobi q)
  · exact o.mul (((two.mul (tame_i11.mul (q 1))).add (two.mul (tame_i12.mul (q 2)))).sub (tame_drift1.mul (q 0)))
  · exact o.mul (((two.mul (tame_i22.mul (q 2))).add (two.mul (tame_i12.mul (q 1)))).sub (tame_drift2.mul (q 0)))
  · exact o.mul (tame_i11.mul (q 0))
  · exact o.mul (two.mul (tame_i12.mul (q 0)))
  · exact o.mul (tame_i22.mul (q 0))

/-- `g^{vv} ≥ 1/(3K³)`: from `det g ≤ g_vv g_φφ` one gets `g^{vv} = g_φφ/det g ≥ 1/g_vv`. -/
theorem below_i11 : Below Dom i11 := by
  refine ⟨3, 2, by norm_num, fun K hK a ha hP => ?_⟩
  have h0 : 0 < gdet a := pos_of_mul_pos_right (one_pos.trans_le hP.1) (zero_le_one.trans hK)
  have h1 : dot a 0 0 ≤ 3 * K ^ 2 := by
    have b : ∀ i, a i * a i ≤ K ^ 2 := fun i => by
      have := abs_le.mp (ha i)
      nlinarith
    unfold dot
    linarith [b (.inl (0, 0)), b (.inl (1, 0)), b (.inl (2, 0))]
  have h2 : 0 ≤ dot a 1 1 := by unfold dot; nlinarith [mul_self_nonneg (a (.inl (0, 1))), mul_self_nonneg (a (.inl (1, 1))), mul_self_nonneg (a (.inl (2, 1)))]
  have h3 : gdet a ≤ dot a 0 0 * dot a 1 1 := by unfold gdet; nlinarith [mul_self_nonneg (dot a 0 1)]
  have h4 : gdet a ≤ 3 * K ^ 2 * dot a 1 1 := h3.trans (mul_le_mul_of_nonneg_right h1 h2)
  unfold i11
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h0, one_mul]
  exact h4

theorem tame_con1 : Tame Dom con1 := tame_i11.sqrt below_i11
theorem tame_con1_inv : Tame Dom fun a => (Real.sqrt (i11 a))⁻¹ := (tame_i11.sqrt below_i11).inv below_i11.sqrt
theorem tame_con2 : Tame Dom con2 := tame_i12.mul tame_con1_inv
theorem tame_dG : Tame Dom dG := (Tame.const 2).mul (tame_dot 1 4)
theorem tame_dF : Tame Dom dF := (tame_dot 3 1).add (tame_dot 0 4)
theorem tame_ddet : Tame Dom ddet :=
  ((((Tame.const 2).mul (tame_dot 0 3)).mul (tame_dot 1 1)).add ((tame_dot 0 0).mul tame_dG)).sub
    ((Tame.const 2).mul ((tame_dot 0 1).mul tame_dF))
theorem tame_di11 : Tame Dom di11 := (tame_dG.mul tame_gdet_inv).sub ((tame_dot 1 1).mul (tame_ddet.mul (tame_gdet_inv.mul tame_gdet_inv)))
theorem tame_di12 : Tame Dom di12 := ((tame_dF.mul tame_gdet_inv).sub ((tame_dot 0 1).mul (tame_ddet.mul (tame_gdet_inv.mul tame_gdet_inv)))).neg
theorem tame_dcon1 : Tame Dom dcon1 := tame_di11.mul ((Tame.const (1 / 2)).mul tame_con1_inv)
theorem tame_dcon2 : Tame Dom dcon2 := (tame_di12.mul tame_con1_inv).sub (tame_i12.mul (tame_dcon1.mul (tame_con1_inv.mul tame_con1_inv)))
end Steklov.Realization.Analytic.Jets
