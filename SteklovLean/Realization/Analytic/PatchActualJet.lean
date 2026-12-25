module

public import SteklovLean.Realization.Analytic.PatchC2Full
public import SteklovLean.Realization.Analytic.StripTraces

@[expose] public section

/-! The jets of the patch norms are the actual derivatives. At points where `g` is `C²` the components of a patch jet on a set with
unique derivatives are the partial derivatives of `g`. In log-polar coordinates around a centre the partial derivatives of `u` of order `k`
are bounded by `4 M / ρᵏ`, and the Laplacian is `ρ⁻²` times the Laplacian in these coordinates. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_6e4d03ee_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem hasFDerivAt_partials {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : DifferentiableAt ℝ g z) :
    HasFDerivAt g (realCoordinateDifferential (partialD (1, 0) g z) (partialD (0, 1) g z)) z := by
  have h1 := h.hasFDerivAt
  rwa [apply_axis_eq (fderiv ℝ g z)] at h1

theorem partialD_of_hasFDerivAt {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {p q : ℝ} (h : HasFDerivAt g (realCoordinateDifferential p q) z) :
    partialD (1, 0) g z = p ∧ partialD (0, 1) g z = q :=
  realCoordinateDifferential_inj ((hasFDerivAt_partials h.differentiableAt).unique h)

section jet
variable {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

theorem partialD_contDiffAt (h : ContDiffAt ℝ 2 g z) (v : ℝ × ℝ) : ContDiffAt ℝ 1 (partialD v g) z :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem partialD_comm_at (h : ContDiffAt ℝ 2 g z) (v w : ℝ × ℝ) : partialD v (partialD w g) z = partialD w (partialD v g) z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) z := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e (v w : ℝ × ℝ) : partialD v (partialD w g) z = fderiv ℝ (fderiv ℝ g) z v w := by
    have h := h1.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    change fderiv ℝ (fun y => fderiv ℝ g y w) z v = _
    rw [h.fderiv]
    simp
  rw [e, e]
  exact (h.isSymmSndFDerivAt (by simp)).eq v w

/-- The derivatives of a `C²` function at a point. -/
theorem smoothJet_hasFDerivAt (h : ContDiffAt ℝ 2 g z) :
    HasFDerivAt g (realCoordinateDifferential (smoothJet g 1 z) (smoothJet g 2 z)) z ∧
    HasFDerivAt (smoothJet g 1) (realCoordinateDifferential (smoothJet g 3 z) (smoothJet g 4 z)) z ∧
    HasFDerivAt (smoothJet g 2) (realCoordinateDifferential (smoothJet g 4 z) (smoothJet g 5 z)) z := by
  have hd (v) : DifferentiableAt ℝ (partialD v g) z := (partialD_contDiffAt h v).differentiableAt (by norm_num)
  refine ⟨hasFDerivAt_partials (h.differentiableAt (by norm_num)), hasFDerivAt_partials (hd (1, 0)), ?_⟩
  have h1 := hasFDerivAt_partials (hd (0, 1))
  rwa [partialD_comm_at h (1, 0) (0, 1)] at h1

theorem smoothJet_continuousAt (h : ContDiffAt ℝ 2 g z) (i : Fin 6) : ContinuousAt (smoothJet g i) z := by
  have h1 (v) := partialD_contDiffAt h v
  have h2 (v w) : ContinuousAt (partialD v (partialD w g)) z :=
    ((h1 w).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  fin_cases i
  · exact h.continuousAt
  · exact (h1 _).continuousAt
  · exact (h1 _).continuousAt
  · exact h2 _ _
  · exact h2 _ _
  · exact h2 _ _

theorem eventually_contDiffAt_two (h : ContDiffAt ℝ 2 g z) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 g y := h.eventually (by simp)

/-- **The components of a patch jet are the partial derivatives** where the function is `C²`. -/
theorem IsPatchJet.eq_smoothJet {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) {G : Fin 6 → ℝ × ℝ → ℝ} (hG : IsPatchJet D g G) (hz : z ∈ D)
    (h : ContDiffAt ℝ 2 g z) (i : Fin 6) : G i z = smoothJet g i z := by
  obtain ⟨g0, g1, g2, g3⟩ := hG
  have k1 (y : ℝ × ℝ) (hy : y ∈ D) (hc : ContDiffAt ℝ 2 g y) : G 1 y = smoothJet g 1 y ∧ G 2 y = smoothJet g 2 y :=
    realCoordinateDifferential_inj ((hD y hy).eq ((g1 y hy).congr (fun w hw => (g0 w hw).symm) (g0 y hy).symm)
      (smoothJet_hasFDerivAt hc).1.hasFDerivWithinAt)
  have hev : ∀ᶠ y in 𝓝[D] z, y ∈ D ∧ ContDiffAt ℝ 2 g y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_contDiffAt_two h)] with y h1 h2 using ⟨h1, h2⟩
  obtain ⟨-, d1, d2⟩ := smoothJet_hasFDerivAt h
  have k3 := realCoordinateDifferential_inj ((hD z hz).eq ((g2 z hz).congr_of_eventuallyEq
    (hev.mono fun y hy => (k1 y hy.1 hy.2).1.symm) (k1 z hz h).1.symm) d1.hasFDerivWithinAt)
  have k5 := realCoordinateDifferential_inj ((hD z hz).eq ((g3 z hz).congr_of_eventuallyEq
    (hev.mono fun y hy => (k1 y hy.1 hy.2).2.symm) (k1 z hz h).2.symm) d2.hasFDerivWithinAt)
  fin_cases i
  · exact g0 z hz
  · exact (k1 z hz h).1
  · exact (k1 z hz h).2
  · exact k3.1
  · exact k3.2
  · exact k5.2
end jet

section polar
variable {a c : ℝ} {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

theorem contDiff_centrePolar (a c : ℝ) : ContDiff ℝ ∞ (centrePolar a c) := by
  unfold centrePolar
  fun_prop

theorem hasFDerivAt_comp_centrePolar {k : ℝ × ℝ → ℝ} {p q : ℝ} (hk : HasFDerivAt k (realCoordinateDifferential p q) (centrePolar a c z)) :
    HasFDerivAt (fun z => k (centrePolar a c z))
      (realCoordinateDifferential (-(polarX z * p + polarY z * q)) (polarX z * q - polarY z * p)) z :=
  hasFDerivWithinAt_univ.mp (hasFDerivWithinAt_comp_centrePolar (hasFDerivWithinAt_univ.mpr hk) (mapsTo_univ _ _))

/-- The derivatives in log-polar coordinates. -/
theorem smoothJet_comp_centrePolar (h : ContDiffAt ℝ 2 u (centrePolar a c z)) :
    let J := fun i => smoothJet u i (centrePolar a c z)
    let G := fun i => smoothJet (fun z => u (centrePolar a c z)) i z
    let X := polarX z
    let Y := polarY z
    G 1 = -(X * J 1 + Y * J 2) ∧ G 2 = X * J 2 - Y * J 1 ∧
    G 3 = X ^ 2 * J 3 + 2 * X * Y * J 4 + Y ^ 2 * J 5 + (X * J 1 + Y * J 2) ∧
    G 4 = X * Y * (J 3 - J 5) - (X ^ 2 - Y ^ 2) * J 4 + (Y * J 1 - X * J 2) ∧
    G 5 = X ^ 2 * J 5 - 2 * X * Y * J 4 + Y ^ 2 * J 3 - (X * J 1 + Y * J 2) := by
  intro J G X Y
  have hc : ContinuousAt (centrePolar a c) z := (contDiff_centrePolar a c).continuous.continuousAt
  have hev := hc.eventually (eventually_contDiffAt_two h)
  have k1 (y : ℝ × ℝ) (hy : ContDiffAt ℝ 2 u (centrePolar a c y)) :=
    partialD_of_hasFDerivAt (hasFDerivAt_comp_centrePolar (smoothJet_hasFDerivAt hy).1)
  obtain ⟨-, d1, d2⟩ := smoothJet_hasFDerivAt h
  have e1 := hasFDerivAt_comp_centrePolar d1
  have e2 := hasFDerivAt_comp_centrePolar d2
  have hX := hasFDerivAt_polarX z
  have hY := hasFDerivAt_polarY z
  have f1 : HasFDerivAt (smoothJet (fun z => u (centrePolar a c z)) 1) (realCoordinateDifferential
      (X ^ 2 * J 3 + 2 * X * Y * J 4 + Y ^ 2 * J 5 + (X * J 1 + Y * J 2)) (X * Y * (J 3 - J 5) - (X ^ 2 - Y ^ 2) * J 4 + (Y * J 1 - X * J 2))) z := by
    refine (((hX.mul e1).add (hY.mul e2)).neg.congr_of_eventuallyEq (hev.mono fun y hy => (k1 y hy).1)).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, J, X, Y] <;> ring
  have f2 : HasFDerivAt (smoothJet (fun z => u (centrePolar a c z)) 2) (realCoordinateDifferential
      (X * Y * (J 3 - J 5) - (X ^ 2 - Y ^ 2) * J 4 + (Y * J 1 - X * J 2)) (X ^ 2 * J 5 - 2 * X * Y * J 4 + Y ^ 2 * J 3 - (X * J 1 + Y * J 2))) z := by
    refine (((hX.mul e2).sub (hY.mul e1)).congr_of_eventuallyEq (hev.mono fun y hy => (k1 y hy).2)).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, J, X, Y] <;> ring
  exact ⟨(k1 z h).1, (k1 z h).2, (partialD_of_hasFDerivAt f1).1, (partialD_of_hasFDerivAt f1).2, (partialD_of_hasFDerivAt f2).2⟩

theorem polar_sq (z : ℝ × ℝ) : polarX z ^ 2 + polarY z ^ 2 = Real.exp (-z.1) ^ 2 := by
  unfold polarX polarY
  linear_combination Real.exp (-z.1) ^ 2 * Real.sin_sq_add_cos_sq z.2

/-- **The Laplacian in log-polar coordinates.** -/
theorem laplacian_centrePolar (h : ContDiffAt ℝ 2 u (centrePolar a c z)) :
    Real.exp (-z.1) ^ 2 * (smoothJet u 3 (centrePolar a c z) + smoothJet u 5 (centrePolar a c z)) =
      smoothJet (fun z => u (centrePolar a c z)) 3 z + smoothJet (fun z => u (centrePolar a c z)) 5 z := by
  obtain ⟨-, -, h3, -, h5⟩ := smoothJet_comp_centrePolar h
  dsimp only at h3 h5
  rw [h3, h5, ← polar_sq]
  ring

theorem polar_combination_bounds {X Y r A B C M : ℝ} (hsq : X ^ 2 + Y ^ 2 = r ^ 2) (hM : 0 ≤ M) (hA : |A| ≤ 2 * M) (hB : |B| ≤ 2 * M)
    (hC : |C| ≤ 2 * M) : |X ^ 2 * A + 2 * (X * Y) * B + Y ^ 2 * C| ≤ r ^ 2 * (4 * M) ∧
      |X * Y * A - (X ^ 2 - Y ^ 2) * B - X * Y * C| ≤ r ^ 2 * (4 * M) ∧
      |Y ^ 2 * A - 2 * (X * Y) * B + X ^ 2 * C| ≤ r ^ 2 * (4 * M) := by
  have hX := sq_nonneg X
  have hY := sq_nonneg Y
  have hXY : 2 * |X * Y| ≤ r ^ 2 := by
    rw [← hsq, abs_mul, ← sq_abs X, ← sq_abs Y]
    linarith [sq_nonneg (|X| - |Y|)]
  have hdiff : |X ^ 2 - Y ^ 2| ≤ r ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have t0 : X ^ 2 * (2 * M) + Y ^ 2 * (2 * M) = r ^ 2 * (2 * M) := by rw [← hsq]; ring
  have t1 : |X ^ 2 * A| ≤ X ^ 2 * (2 * M) := by rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hA hX
  have t2 : |Y ^ 2 * C| ≤ Y ^ 2 * (2 * M) := by rw [abs_mul, abs_of_nonneg hY]; exact mul_le_mul_of_nonneg_left hC hY
  have t3 : |Y ^ 2 * A| ≤ Y ^ 2 * (2 * M) := by rw [abs_mul, abs_of_nonneg hY]; exact mul_le_mul_of_nonneg_left hA hY
  have t4 : |X ^ 2 * C| ≤ X ^ 2 * (2 * M) := by rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left hC hX
  have t5 : |2 * (X * Y) * B| ≤ r ^ 2 * (2 * M) := by
    rw [abs_mul, abs_mul 2, abs_two]
    exact mul_le_mul hXY hB (abs_nonneg _) (sq_nonneg r)
  have t6 : |(X ^ 2 - Y ^ 2) * B| ≤ r ^ 2 * (2 * M) := by rw [abs_mul]; exact mul_le_mul hdiff hB (abs_nonneg _) (sq_nonneg r)
  have t7 : |X * Y * A| ≤ |X * Y| * (2 * M) := by rw [abs_mul (X * Y)]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  have t8 : |X * Y * C| ≤ |X * Y| * (2 * M) := by rw [abs_mul (X * Y)]; exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
  have t9 := mul_le_mul_of_nonneg_right hXY (by linarith : 0 ≤ 2 * M)
  refine ⟨(abs_add_three _ _ _).trans (by linarith), ?_, ?_⟩
  · exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by linarith))
  · exact (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by linarith))

/-- **Bounds of the derivatives from bounds in log-polar coordinates.** -/
theorem smoothJet_bound_of_polar (h : ContDiffAt ℝ 2 u (centrePolar a c z)) {M : ℝ}
    (hb : ∀ i, |smoothJet (fun z => u (centrePolar a c z)) i z| ≤ M) :
    |smoothJet u 0 (centrePolar a c z)| ≤ M ∧
    (∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 2 → Real.exp (-z.1) * |smoothJet u i (centrePolar a c z)| ≤ 2 * M) ∧
    ∀ i : Fin 6, 3 ≤ i.val → Real.exp (-z.1) ^ 2 * |smoothJet u i (centrePolar a c z)| ≤ 4 * M := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := smoothJet_comp_centrePolar h
  have hsq := polar_sq z
  have hr := Real.exp_pos (-z.1)
  dsimp only at h1 h2 h3 h4 h5
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  have b3 := hb 3
  have b4 := hb 4
  have b5 := hb 5
  generalize smoothJet (fun z => u (centrePolar a c z)) 1 z = G1 at *
  generalize smoothJet (fun z => u (centrePolar a c z)) 2 z = G2 at *
  generalize smoothJet (fun z => u (centrePolar a c z)) 3 z = G3 at *
  generalize smoothJet (fun z => u (centrePolar a c z)) 4 z = G4 at *
  generalize smoothJet (fun z => u (centrePolar a c z)) 5 z = G5 at *
  generalize e1 : smoothJet u 1 (centrePolar a c z) = J1 at *
  generalize e2 : smoothJet u 2 (centrePolar a c z) = J2 at *
  generalize e3 : smoothJet u 3 (centrePolar a c z) = J3 at *
  generalize e4 : smoothJet u 4 (centrePolar a c z) = J4 at *
  generalize e5 : smoothJet u 5 (centrePolar a c z) = J5 at *
  generalize Real.exp (-z.1) = r at *
  generalize polarX z = X at *
  generalize polarY z = Y at *
  have hM : 0 ≤ M := (abs_nonneg _).trans b0
  have hX : |X| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Y]) hr.le
  have hY : |Y| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg X]) hr.le
  have mul2 {x y b d : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ d) : |x * y| ≤ b * d := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have first {j x : ℝ} (e : r ^ 2 * j = x) (hx : |x| ≤ r * (2 * M)) : r * |j| ≤ 2 * M := by
    refine le_of_mul_le_mul_left ?_ hr
    rw [← mul_assoc, ← sq, ← abs_of_pos (pow_pos hr 2), ← abs_mul, e]
    exact hx
  have second {j x : ℝ} (e : r ^ 4 * j = x) (hx : |x| ≤ r ^ 2 * (4 * M)) : r ^ 2 * |j| ≤ 4 * M := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hr 2)
    rw [← mul_assoc, ← pow_add, ← abs_of_pos (pow_pos hr (2 + 2)), ← abs_mul, e]
    exact hx
  have hA : |G3 + G1| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  have hB : |G4 + G2| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  have hC : |G5 - G1| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  refine ⟨b0, fun i hi hi' => ?_, fun i hi => ?_⟩
  · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · rw [e1]
      refine first (x := -(X * G1 + Y * G2)) (by rw [← hsq, h1, h2]; ring) ?_
      rw [abs_neg]
      exact (abs_add_le _ _).trans (by linarith [mul2 hX b1, mul2 hY b2])
    · rw [e2]
      refine first (x := X * G2 - Y * G1) (by rw [← hsq, h1, h2]; ring) ?_
      exact (abs_sub _ _).trans (by linarith [mul2 hX b2, mul2 hY b1])
  · obtain ⟨q1, q2, q3⟩ := polar_combination_bounds hsq hM hA hB hC
    have h4' : r ^ 4 = (X ^ 2 + Y ^ 2) ^ 2 := by rw [hsq]; ring
    obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by omega
    · rw [e3]
      exact second (by rw [h4', h1, h2, h3, h4, h5]; ring) q1
    · rw [e4]
      exact second (by rw [h4', h1, h2, h3, h4, h5]; ring) q2
    · rw [e5]
      exact second (by rw [h4', h1, h2, h3, h4, h5]; ring) q3
end polar


end Steklov.Realization.Analytic
