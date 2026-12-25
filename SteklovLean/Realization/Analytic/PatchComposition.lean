module

public import SteklovLean.Realization.Analytic.CoefficientComparison
public import SteklovLean.Realization.Analytic.PatchC2Full

@[expose] public section

/-! **The `C^{2,α}` norm of a composition.** If `g` has norm at most `M` on a convex set `E` and `φ : D → E` is Lipschitz with first and second derivatives bounded and Hölder with the constant `B`,
then `g ∘ φ` has norm at most `C(B) M` on `D`. The sets may be closed; the derivatives are those within the sets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Jets
set_option autoImplicit false

/-- The components `φ₁, φ₂` of a map with their derivatives up to the second order on `D`; the derivatives are at most `B` and `α`-Hölder with constant `B`, and the map is `B`-Lipschitz. -/
structure PatchMapBound (α : ℝ≥0) (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ × ℝ) (P Q : Fin 6 → ℝ × ℝ → ℝ) (B : ℝ) : Prop where
  fst : IsPatchJet D (fun z => (φ z).1) P
  snd : IsPatchJet D (fun z => (φ z).2) Q
  bdP : ∀ i : Fin 6, 1 ≤ i.val → HB D (hd α) B (P i)
  bdQ : ∀ i : Fin 6, 1 ≤ i.val → HB D (hd α) B (Q i)
  lip : ∀ z ∈ D, ∀ w ∈ D, dist (φ z) (φ w) ≤ B * dist z w

theorem hasFDerivWithinAt_comp_map {D E : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ × ℝ} {k : ℝ × ℝ → ℝ} {p q a b c d : ℝ} {z : ℝ × ℝ}
    (hk : HasFDerivWithinAt k (realCoordinateDifferential p q) E (φ z)) (h1 : HasFDerivWithinAt (fun z => (φ z).1) (realCoordinateDifferential a b) D z)
    (h2 : HasFDerivWithinAt (fun z => (φ z).2) (realCoordinateDifferential c d) D z) (hD : MapsTo φ D E) :
    HasFDerivWithinAt (fun z => k (φ z)) (realCoordinateDifferential (p * a + q * c) (p * b + q * d)) D z := by
  refine (hk.comp z (h1.prodMk h2) hD).congr_fderiv ?_
  ext <;> simp [realCoordinateDifferential] <;> ring

/-- **The norm of a composition.** -/
theorem PatchC2Bound.comp_map {α : ℝ≥0} {D E : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {M B : ℝ} {φ : ℝ × ℝ → ℝ × ℝ} {P Q : Fin 6 → ℝ × ℝ → ℝ} (hg : PatchC2Bound α E g M) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M)
    (hB : 1 ≤ B) (hE : Convex ℝ E) (h : PatchMapBound α D φ P Q B) (hD : MapsTo φ D E) : PatchC2Bound α D (fun z => g (φ z)) (100 * B ^ 3 * M) := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, bd, hol⟩ := hg.full hα1 hE hM
  obtain ⟨p0, p1, p2, p3⟩ := h.fst
  obtain ⟨q0, q1, q2, q3⟩ := h.snd
  have hB0 : 0 ≤ B := by linarith
  have h0 : ∀ x y : ℝ × ℝ, 0 ≤ hd (α : ℝ) x y := hd_nonneg _
  have hG (i : Fin 6) : HB D (hd α) (2 * M * B) fun z => G i (φ z) := by
    refine ⟨fun z hz => (bd _ (hD hz) i).trans (le_mul_of_one_le_right (by linarith) hB), fun z hz w hw => (hol i _ (hD hz) _ (hD hw)).trans ?_⟩
    rw [mul_assoc (2 * M) B]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Real.rpow_le_rpow dist_nonneg (h.lip z hz w hw) α.coe_nonneg).trans ?_
    rw [Real.mul_rpow hB0 dist_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB hα1
  have hMB : 0 ≤ 2 * M * B := by positivity
  have pr {f f' : ℝ × ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : HB D (hd α) a f) (hf' : HB D (hd α) b f') := hf.mul h0 ha hb hf'
  let N : Fin 6 → ℝ × ℝ → ℝ := ![fun z => G 0 (φ z), fun z => G 1 (φ z) * P 1 z + G 2 (φ z) * Q 1 z, fun z => G 1 (φ z) * P 2 z + G 2 (φ z) * Q 2 z,
    fun z => (G 3 (φ z) * P 1 z + G 4 (φ z) * Q 1 z) * P 1 z + G 1 (φ z) * P 3 z + ((G 4 (φ z) * P 1 z + G 5 (φ z) * Q 1 z) * Q 1 z + G 2 (φ z) * Q 3 z),
    fun z => (G 3 (φ z) * P 2 z + G 4 (φ z) * Q 2 z) * P 1 z + G 1 (φ z) * P 4 z + ((G 4 (φ z) * P 2 z + G 5 (φ z) * Q 2 z) * Q 1 z + G 2 (φ z) * Q 4 z),
    fun z => (G 3 (φ z) * P 2 z + G 4 (φ z) * Q 2 z) * P 2 z + G 1 (φ z) * P 5 z + ((G 4 (φ z) * P 2 z + G 5 (φ z) * Q 2 z) * Q 2 z + G 2 (φ z) * Q 5 z)]
  have f1 {z} (hz : z ∈ D) : HasFDerivWithinAt (fun z => (φ z).1) (realCoordinateDifferential (P 1 z) (P 2 z)) D z := (p1 z hz).congr (fun w hw => (p0 w hw).symm) (p0 z hz).symm
  have f2 {z} (hz : z ∈ D) : HasFDerivWithinAt (fun z => (φ z).2) (realCoordinateDifferential (Q 1 z) (Q 2 z)) D z := (q1 z hz).congr (fun w hw => (q0 w hw).symm) (q0 z hz).symm
  have b1 {k l : Fin 6} (hl : 1 ≤ l.val) : HB D (hd α) (4 * (M * B ^ 2)) (fun z => G k (φ z) * P l z) ∧ HB D (hd α) (4 * (M * B ^ 2)) fun z => G k (φ z) * Q l z :=
    ⟨(pr hMB hB0 (hG k) (h.bdP l hl)).mono h0 (le_of_eq (by ring)), (pr hMB hB0 (hG k) (h.bdQ l hl)).mono h0 (le_of_eq (by ring))⟩
  have h8 : 0 ≤ 8 * (M * B ^ 2) := by positivity
  have b2 {k k' l l' : Fin 6} (hl : 1 ≤ l.val) (hl' : 1 ≤ l'.val) : HB D (hd α) (16 * (M * B ^ 3)) (fun z => (G k (φ z) * P l z + G k' (φ z) * Q l z) * P l' z) ∧
      HB D (hd α) (16 * (M * B ^ 3)) fun z => (G k (φ z) * P l z + G k' (φ z) * Q l z) * Q l' z := by
    have := ((b1 (k := k) hl).1.add (b1 (k := k') hl).2).mono h0 (show _ ≤ 8 * (M * B ^ 2) by linarith)
    exact ⟨(pr h8 hB0 this (h.bdP l' hl')).mono h0 (le_of_eq (by ring)), (pr h8 hB0 this (h.bdQ l' hl')).mono h0 (le_of_eq (by ring))⟩
  have m1 : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
  have m2 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  have n1 := mul_le_mul_of_nonneg_left m1 hM
  have n2 := mul_le_mul_of_nonneg_left m2 hM
  have n3 : 0 ≤ M * B ^ 3 := by positivity
  have hN (i : Fin 6) : HB D (hd α) (100 * B ^ 3 * M) (N i) := by
    have e2 (l l' m : Fin 6) (hl : 1 ≤ l.val) (hl' : 1 ≤ l'.val) (hm : 1 ≤ m.val) :
        HB D (hd α) (100 * B ^ 3 * M) fun z => (G 3 (φ z) * P l z + G 4 (φ z) * Q l z) * P l' z + G 1 (φ z) * P m z + ((G 4 (φ z) * P l z + G 5 (φ z) * Q l z) * Q l' z + G 2 (φ z) * Q m z) :=
      (((b2 hl hl').1.add (b1 hm).1).add ((b2 hl hl').2.add (b1 hm).2)).mono h0 (by linarith)
    fin_cases i
    · exact (hG 0).mono h0 (by linarith)
    · exact ((b1 (k := 1) (l := 1) le_rfl).1.add (b1 (k := 2) (l := 1) le_rfl).2).mono h0 (by linarith)
    · exact ((b1 (k := 1) (l := 2) (by decide)).1.add (b1 (k := 2) (l := 2) (by decide)).2).mono h0 (by linarith)
    · exact e2 1 1 3 (by decide) (by decide) (by decide)
    · exact e2 2 1 4 (by decide) (by decide) (by decide)
    · exact e2 2 2 5 (by decide) (by decide) (by decide)
  refine ⟨N, ⟨fun z hz => g0 _ (hD hz), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, fun z hz i => (hN i).bound z hz, fun i _ z hz w hw => (hN i).incr z hz w hw⟩
  · have := hasFDerivWithinAt_comp_map (g1 _ (hD hz)) (f1 hz) (f2 hz) hD
    exact this
  · refine (((hasFDerivWithinAt_comp_map (g2 _ (hD hz)) (f1 hz) (f2 hz) hD).mul (p2 z hz)).add ((hasFDerivWithinAt_comp_map (g3 _ (hD hz)) (f1 hz) (f2 hz) hD).mul (q2 z hz))).congr_fderiv ?_
    change _ = realCoordinateDifferential ((G 3 (φ z) * P 1 z + G 4 (φ z) * Q 1 z) * P 1 z + G 1 (φ z) * P 3 z + ((G 4 (φ z) * P 1 z + G 5 (φ z) * Q 1 z) * Q 1 z + G 2 (φ z) * Q 3 z))
      ((G 3 (φ z) * P 2 z + G 4 (φ z) * Q 2 z) * P 1 z + G 1 (φ z) * P 4 z + ((G 4 (φ z) * P 2 z + G 5 (φ z) * Q 2 z) * Q 1 z + G 2 (φ z) * Q 4 z))
    ext <;> simp [realCoordinateDifferential] <;> ring
  · refine (((hasFDerivWithinAt_comp_map (g2 _ (hD hz)) (f1 hz) (f2 hz) hD).mul (p3 z hz)).add ((hasFDerivWithinAt_comp_map (g3 _ (hD hz)) (f1 hz) (f2 hz) hD).mul (q3 z hz))).congr_fderiv ?_
    change _ = realCoordinateDifferential ((G 3 (φ z) * P 2 z + G 4 (φ z) * Q 2 z) * P 1 z + G 1 (φ z) * P 4 z + ((G 4 (φ z) * P 2 z + G 5 (φ z) * Q 2 z) * Q 1 z + G 2 (φ z) * Q 4 z))
      ((G 3 (φ z) * P 2 z + G 4 (φ z) * Q 2 z) * P 2 z + G 1 (φ z) * P 5 z + ((G 4 (φ z) * P 2 z + G 5 (φ z) * Q 2 z) * Q 2 z + G 2 (φ z) * Q 5 z))
    ext <;> simp [realCoordinateDifferential] <;> ring


end Steklov.Realization.Analytic
