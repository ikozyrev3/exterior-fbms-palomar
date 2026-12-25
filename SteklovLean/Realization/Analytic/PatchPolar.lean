module

public import SteklovLean.Realization.Analytic.HalfLiftHeightNorm

@[expose] public section

/-! For lem:lift: the `C^{2,α}` norm in log-polar coordinates around an arbitrary point of the sheet. This is the
norm at scale `r` around the holes at which no data are placed. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_47afdb85_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {α : ℝ≥0} {D D' E : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {M : ℝ}

/-- The Cartesian components of `e^{-x}(cos φ, sin φ)`. -/
def polarX (z : ℝ × ℝ) : ℝ := Real.exp (-z.1) * Real.cos z.2
def polarY (z : ℝ × ℝ) : ℝ := Real.exp (-z.1) * Real.sin z.2

theorem hasFDerivAt_polarX (z : ℝ × ℝ) :
    HasFDerivAt polarX (realCoordinateDifferential (-polarX z) (-polarY z)) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp (-z.1)) _ z := (hasFDerivAt_fst.neg).exp
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => Real.cos z.2) _ z := hasFDerivAt_snd.cos
  refine (h1.mul h2).congr_fderiv ?_
  ext <;> simp [realCoordinateDifferential, polarX, polarY] <;> ring

theorem hasFDerivAt_polarY (z : ℝ × ℝ) :
    HasFDerivAt polarY (realCoordinateDifferential (-polarY z) (polarX z)) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp (-z.1)) _ z := (hasFDerivAt_fst.neg).exp
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => Real.sin z.2) _ z := hasFDerivAt_snd.sin
  refine (h1.mul h2).congr_fderiv ?_
  ext <;> simp [realCoordinateDifferential, polarX, polarY] <;> ring

theorem abs_polar_le {z : ℝ × ℝ} (hz : 0 ≤ z.1) : |polarX z| ≤ 1 ∧ |polarY z| ≤ 1 := by
  have he : Real.exp (-z.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold polarX polarY
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact ⟨mul_le_one₀ he (abs_nonneg _) (Real.abs_cos_le_one _), mul_le_one₀ he (abs_nonneg _) (Real.abs_sin_le_one _)⟩

theorem norm_realCoordinateDifferential_le (a b : ℝ) : ‖realCoordinateDifferential a b‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : realCoordinateDifferential a b v = a * v.1 + b * v.2 := by
    simp [realCoordinateDifferential, mul_comm]
  rw [e, Real.norm_eq_abs, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _)

theorem convex_rightHalf : Convex ℝ {z : ℝ × ℝ | 0 ≤ z.1} :=
  (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)

/-- Mean value bound for a function with the given partial derivatives on a convex set. -/
theorem abs_sub_le_of_partials (hE : Convex ℝ E) {k p q : ℝ × ℝ → ℝ} {C : ℝ}
    (hk : ∀ z ∈ E, HasFDerivWithinAt k (realCoordinateDifferential (p z) (q z)) E z)
    (hp : ∀ z ∈ E, |p z| ≤ C) (hq : ∀ z ∈ E, |q z| ≤ C) {z w : ℝ × ℝ} (hz : z ∈ E) (hw : w ∈ E) :
    |k z - k w| ≤ 2 * C * dist z w := by
  have h := hE.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 2 * C) hk
    (fun x hx => (norm_realCoordinateDifferential_le _ _).trans (by linarith [hp x hx, hq x hx])) hw hz
  rwa [dist_eq_norm]

theorem abs_polar_sub_le {z w : ℝ × ℝ} (hz : 0 ≤ z.1) (hw : 0 ≤ w.1) :
    |polarX z - polarX w| ≤ 2 * dist z w ∧ |polarY z - polarY w| ≤ 2 * dist z w := by
  have h1 := abs_sub_le_of_partials (C := 1) convex_rightHalf (fun z _ => (hasFDerivAt_polarX z).hasFDerivWithinAt)
    (fun z hz => by rw [abs_neg]; exact (abs_polar_le hz).1) (fun z hz => by rw [abs_neg]; exact (abs_polar_le hz).2)
    (z := z) (w := w) hz hw
  have h2 := abs_sub_le_of_partials (C := 1) convex_rightHalf (fun z _ => (hasFDerivAt_polarY z).hasFDerivWithinAt)
    (fun z hz => by rw [abs_neg]; exact (abs_polar_le hz).2) (fun z hz => (abs_polar_le hz).1)
    (z := z) (w := w) hz hw
  rw [mul_one] at h1 h2
  exact ⟨h1, h2⟩


theorem hasFDerivWithinAt_comp_centrePolar {a θ : ℝ} {z : ℝ × ℝ} {k : ℝ × ℝ → ℝ} {p q : ℝ}
    (hk : HasFDerivWithinAt k (realCoordinateDifferential p q) D (centrePolar a θ z))
    (hD : MapsTo (centrePolar a θ) D' D) :
    HasFDerivWithinAt (fun z => k (centrePolar a θ z))
      (realCoordinateDifferential (-(polarX z * p + polarY z * q)) (polarX z * q - polarY z * p)) D' z := by
  have hA : HasFDerivAt (centrePolar a θ) _ z :=
    ((hasFDerivAt_polarX z).const_add a).prodMk ((hasFDerivAt_polarY z).const_add θ)
  refine (hk.comp z hA.hasFDerivWithinAt hD).congr_fderiv ?_
  ext <;> simp [realCoordinateDifferential] <;> ring

/-- Lipschitz for small distances and bounded for large ones gives Hölder. -/
theorem holder_of_lipschitz {x A B d a : ℝ} (hd : 0 ≤ d) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hA : 0 ≤ A)
    (h1 : x ≤ A * d) (h2 : x ≤ B) (hBA : B ≤ A) : x ≤ A * d ^ a := by
  rcases le_total d 1 with h | h
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA)
    rcases hd.eq_or_lt with rfl | hd'
    · exact Real.rpow_nonneg le_rfl _
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd' h ha
  · exact (h2.trans hBA).trans (le_mul_of_one_le_right hA (Real.one_le_rpow h ha0))

/-- Difference of a product `c·G`. -/
theorem product_difference {c c' G G' M t : ℝ} (hM : 0 ≤ M) (hc : |c| ≤ 1) (hG' : |G'| ≤ M)
    (hdG : |G - G'| ≤ 4 * M * t) (hdc : |c - c'| ≤ 8 * t) : |c * G - c' * G'| ≤ 12 * M * t := by
  rw [show c * G - c' * G' = c * (G - G') + (c - c') * G' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hc hdG (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul hdc hG' (abs_nonneg _) ((abs_nonneg _).trans hdc)
  linarith

/-- **Log-polar coordinates around an arbitrary point.** If `g` has `C^{2,α}` norm at most `M` on a convex set `E`,
then on every set of `(x, φ)`, `x ≥ 0`, that is mapped to `E`, the norm in log-polar coordinates is at most `120 M`. -/
theorem PatchC2Bound.comp_centrePolar (hg : PatchC2Bound α E g M) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M)
    (hE : Convex ℝ E) {a θ : ℝ} (h0 : ∀ z ∈ D', 0 ≤ z.1) (hD : MapsTo (centrePolar a θ) D' E) :
    PatchC2Bound α D' (fun z => g (centrePolar a θ z)) (120 * M) := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, hv, hq⟩ := hg
  let p := centrePolar a θ
  -- differences of the components at image points
  have hdist {z w : ℝ × ℝ} (hz : z ∈ D') (hw : w ∈ D') : dist (p z) (p w) ≤ 2 * dist z w := by
    obtain ⟨h1, h2⟩ := abs_polar_sub_le (h0 z hz) (h0 w hw)
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, show (p z).1 - (p w).1 = polarX z - polarX w from add_sub_add_left_eq_sub _ _ _]; exact h1
    · rw [Real.dist_eq, show (p z).2 - (p w).2 = polarY z - polarY w from add_sub_add_left_eq_sub _ _ _]; exact h2
  have hb {z w : ℝ × ℝ} (hz : z ∈ D') (hw : w ∈ D') (i : Fin 6) : |G i (p z) - G i (p w)| ≤ 2 * M := by
    refine (abs_sub _ _).trans ?_
    linarith [hv _ (hD hz) i, hv _ (hD hw) i]
  have hdG {z w : ℝ × ℝ} (hz : z ∈ D') (hw : w ∈ D') (i : Fin 6) (hi : 1 ≤ i.val) :
      |G i (p z) - G i (p w)| ≤ 4 * M * dist z w ^ (α : ℝ) := by
    have hfirst (h : |G i (p z) - G i (p w)| ≤ 2 * M * dist (p z) (p w)) :
        |G i (p z) - G i (p w)| ≤ 4 * M * dist z w ^ (α : ℝ) := by
      refine holder_of_lipschitz dist_nonneg α.coe_nonneg hα1 (by linarith) ?_ (hb hz hw i) (by linarith)
      have := mul_le_mul_of_nonneg_left (hdist hz hw) (by linarith : 0 ≤ 2 * M)
      linarith
    have hcase : i = 1 ∨ i = 2 ∨ 3 ≤ i.val := by omega
    rcases hcase with rfl | rfl | h3
    · exact hfirst (abs_sub_le_of_partials hE g2 (fun z hz => hv z hz 3) (fun z hz => hv z hz 4) (hD hz) (hD hw))
    · exact hfirst (abs_sub_le_of_partials hE g3 (fun z hz => hv z hz 4) (fun z hz => hv z hz 5) (hD hz) (hD hw))
    · refine (hq i h3 _ (hD hz) _ (hD hw)).trans ?_
      have h1 : dist (p z) (p w) ^ (α : ℝ) ≤ 2 * dist z w ^ (α : ℝ) := by
        refine (Real.rpow_le_rpow dist_nonneg (hdist hz hw) α.coe_nonneg).trans ?_
        rw [Real.mul_rpow (by norm_num) dist_nonneg]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
      have h2 := mul_le_mul_of_nonneg_left h1 hM
      have h3 : 0 ≤ M * dist z w ^ (α : ℝ) := mul_nonneg hM (Real.rpow_nonneg dist_nonneg _)
      linarith
  -- the coefficients
  let c : Fin 6 → ℝ × ℝ → ℝ := ![polarX, polarY, fun z => polarX z ^ 2, fun z => polarX z * polarY z,
    fun z => polarY z ^ 2, fun z => polarY z ^ 2 - polarX z ^ 2]
  have hc1 {z : ℝ × ℝ} (hz : z ∈ D') (i : Fin 6) : |c i z| ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_polar_le (h0 z hz)
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    fin_cases i
    · exact h1
    · exact h2
    · exact abs_le.mpr ⟨by change -1 ≤ polarX z ^ 2; nlinarith, by change polarX z ^ 2 ≤ 1; nlinarith⟩
    · change |polarX z * polarY z| ≤ 1
      rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
    · exact abs_le.mpr ⟨by change -1 ≤ polarY z ^ 2; nlinarith, by change polarY z ^ 2 ≤ 1; nlinarith⟩
    · exact abs_le.mpr ⟨by change -1 ≤ polarY z ^ 2 - polarX z ^ 2; nlinarith,
        by change polarY z ^ 2 - polarX z ^ 2 ≤ 1; nlinarith⟩
  have hdc {z w : ℝ × ℝ} (hz : z ∈ D') (hw : w ∈ D') (i : Fin 6) : |c i z - c i w| ≤ 8 * dist z w ^ (α : ℝ) := by
    refine holder_of_lipschitz (B := 2) dist_nonneg α.coe_nonneg hα1 (by norm_num) ?_
      ((abs_sub _ _).trans (by linarith [hc1 hz i, hc1 hw i])) (by norm_num)
    obtain ⟨h1, h2⟩ := abs_polar_sub_le (h0 z hz) (h0 w hw)
    obtain ⟨x1, y1⟩ := abs_polar_le (h0 z hz)
    obtain ⟨x2, y2⟩ := abs_polar_le (h0 w hw)
    have hd : 0 ≤ dist z w := dist_nonneg
    have hprod {a b a' b' : ℝ} (ha : |a| ≤ 1) (hb : |b'| ≤ 1) (hda : |a - a'| ≤ 2 * dist z w)
        (hdb : |b - b'| ≤ 2 * dist z w) : |a * b - a' * b'| ≤ 4 * dist z w := by
      rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e1 := mul_le_mul ha hdb (abs_nonneg _) zero_le_one
      have e2 := mul_le_mul hda hb (abs_nonneg _) (by linarith)
      linarith
    have hxx := hprod x1 x2 h1 h1
    have hyy := hprod y1 y2 h2 h2
    fin_cases i
    · change |polarX z - polarX w| ≤ _; linarith
    · change |polarY z - polarY w| ≤ _; linarith
    · change |polarX z ^ 2 - polarX w ^ 2| ≤ _; rw [sq, sq]; linarith
    · change |polarX z * polarY z - polarX w * polarY w| ≤ _; linarith [hprod x1 y2 h1 h2]
    · change |polarY z ^ 2 - polarY w ^ 2| ≤ _; rw [sq, sq]; linarith
    · change |polarY z ^ 2 - polarX z ^ 2 - (polarY w ^ 2 - polarX w ^ 2)| ≤ _
      rw [show polarY z ^ 2 - polarX z ^ 2 - (polarY w ^ 2 - polarX w ^ 2) =
        (polarY z * polarY z - polarY w * polarY w) - (polarX z * polarX z - polarX w * polarX w) by ring]
      refine (abs_sub _ _).trans ?_; linarith
  -- bounds and differences of the terms `c i · G j`
  have ht {z : ℝ × ℝ} (hz : z ∈ D') (i j : Fin 6) : |c i z * G j (p z)| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul (hc1 hz i) (hv _ (hD hz) j) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have htd {z w : ℝ × ℝ} (hz : z ∈ D') (hw : w ∈ D') (i j : Fin 6) (hj : 1 ≤ j.val) :
      |c i z * G j (p z) - c i w * G j (p w)| ≤ 12 * M * dist z w ^ (α : ℝ) :=
    product_difference hM (hc1 hz i) (hv _ (hD hw) j) (hdG hz hw j hj) (hdc hz hw i)
  refine ⟨![fun z => G 0 (p z), fun z => -(polarX z * G 1 (p z) + polarY z * G 2 (p z)),
    fun z => polarX z * G 2 (p z) - polarY z * G 1 (p z),
    fun z => polarX z ^ 2 * G 3 (p z) + 2 * (polarX z * polarY z * G 4 (p z)) + polarY z ^ 2 * G 5 (p z) +
      polarX z * G 1 (p z) + polarY z * G 2 (p z),
    fun z => polarX z * polarY z * G 3 (p z) + (polarY z ^ 2 - polarX z ^ 2) * G 4 (p z) -
      polarX z * polarY z * G 5 (p z) + polarY z * G 1 (p z) - polarX z * G 2 (p z),
    fun z => polarY z ^ 2 * G 3 (p z) - 2 * (polarX z * polarY z * G 4 (p z)) + polarX z ^ 2 * G 5 (p z) -
      polarX z * G 1 (p z) - polarY z * G 2 (p z)],
    ⟨fun z hz => g0 _ (hD hz), fun z hz => hasFDerivWithinAt_comp_centrePolar (g1 _ (hD hz)) hD,
      fun z hz => ?_, fun z hz => ?_⟩, fun z hz i => ?_, fun i hi z hz w hw => ?_⟩
  · have e1 := hasFDerivWithinAt_comp_centrePolar (g2 _ (hD hz)) hD
    have e2 := hasFDerivWithinAt_comp_centrePolar (g3 _ (hD hz)) hD
    refine ((((hasFDerivAt_polarX z).hasFDerivWithinAt.mul e1).add
      ((hasFDerivAt_polarY z).hasFDerivWithinAt.mul e2)).neg).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, p] <;> ring
  · have e1 := hasFDerivWithinAt_comp_centrePolar (g2 _ (hD hz)) hD
    have e2 := hasFDerivWithinAt_comp_centrePolar (g3 _ (hD hz)) hD
    refine (((hasFDerivAt_polarX z).hasFDerivWithinAt.mul e2).sub
      ((hasFDerivAt_polarY z).hasFDerivWithinAt.mul e1)).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, p] <;> ring
  · have t1 := abs_le.mp (ht hz 0 1); have t2 := abs_le.mp (ht hz 1 2)
    have t3 := abs_le.mp (ht hz 0 2); have t4 := abs_le.mp (ht hz 1 1)
    have s1 := abs_le.mp (ht hz 2 3); have s2 := abs_le.mp (ht hz 3 4); have s3 := abs_le.mp (ht hz 4 5)
    have s4 := abs_le.mp (ht hz 3 3); have s5 := abs_le.mp (ht hz 5 4); have s6 := abs_le.mp (ht hz 3 5)
    have s7 := abs_le.mp (ht hz 4 3); have s8 := abs_le.mp (ht hz 2 5)
    change _ ≤ polarX z * G 1 (p z) ∧ polarX z * G 1 (p z) ≤ _ at t1
    change _ ≤ polarY z * G 2 (p z) ∧ polarY z * G 2 (p z) ≤ _ at t2
    change _ ≤ polarX z * G 2 (p z) ∧ polarX z * G 2 (p z) ≤ _ at t3
    change _ ≤ polarY z * G 1 (p z) ∧ polarY z * G 1 (p z) ≤ _ at t4
    change _ ≤ polarX z ^ 2 * G 3 (p z) ∧ polarX z ^ 2 * G 3 (p z) ≤ _ at s1
    change _ ≤ polarX z * polarY z * G 4 (p z) ∧ polarX z * polarY z * G 4 (p z) ≤ _ at s2
    change _ ≤ polarY z ^ 2 * G 5 (p z) ∧ polarY z ^ 2 * G 5 (p z) ≤ _ at s3
    change _ ≤ polarX z * polarY z * G 3 (p z) ∧ polarX z * polarY z * G 3 (p z) ≤ _ at s4
    change _ ≤ (polarY z ^ 2 - polarX z ^ 2) * G 4 (p z) ∧ (polarY z ^ 2 - polarX z ^ 2) * G 4 (p z) ≤ _ at s5
    change _ ≤ polarX z * polarY z * G 5 (p z) ∧ polarX z * polarY z * G 5 (p z) ≤ _ at s6
    change _ ≤ polarY z ^ 2 * G 3 (p z) ∧ polarY z ^ 2 * G 3 (p z) ≤ _ at s7
    change _ ≤ polarX z ^ 2 * G 5 (p z) ∧ polarX z ^ 2 * G 5 (p z) ≤ _ at s8
    fin_cases i
    · exact (hv _ (hD hz) 0).trans (by linarith)
    all_goals refine abs_le.mpr ⟨?_, ?_⟩ <;> simp <;> linarith
  · set N := 12 * M * dist z w ^ (α : ℝ) with hN
    have hN0 : 0 ≤ N := by positivity
    have t1 := abs_le.mp (htd hz hw 0 1 (by decide)); have t2 := abs_le.mp (htd hz hw 1 2 (by decide))
    have t3 := abs_le.mp (htd hz hw 0 2 (by decide)); have t4 := abs_le.mp (htd hz hw 1 1 (by decide))
    have s1 := abs_le.mp (htd hz hw 2 3 (by decide)); have s2 := abs_le.mp (htd hz hw 3 4 (by decide))
    have s3 := abs_le.mp (htd hz hw 4 5 (by decide)); have s4 := abs_le.mp (htd hz hw 3 3 (by decide))
    have s5 := abs_le.mp (htd hz hw 5 4 (by decide)); have s6 := abs_le.mp (htd hz hw 3 5 (by decide))
    have s7 := abs_le.mp (htd hz hw 4 3 (by decide)); have s8 := abs_le.mp (htd hz hw 2 5 (by decide))
    have hfin : 120 * M * dist z w ^ (α : ℝ) = 10 * N := by rw [hN]; ring
    rw [hfin]
    simp only [c, Matrix.cons_val] at t1 t2 t3 t4 s1 s2 s3 s4 s5 s6 s7 s8
    have hcase : i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hcase with rfl | rfl | rfl <;> refine abs_le.mpr ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val] <;> linarith

/-- A small half-disk around a point away from the source and its images lies in the compact part. -/
theorem smallDisk_subset_liftCompact {a θ0 k κ S g ϱ t1 θ1 : ℝ} (hk : 0 < k) (hκ : κ ≤ k * g / 2) (hϱ : ϱ ≤ g / 4)
    (hS : t1 + ϱ ≤ S) (hsep : ∀ m : ℤ, g ≤ ‖(⟨t1 - a, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) :
    {p : ℝ × ℝ | a ≤ p.1 ∧ dist p (t1, θ1) ≤ ϱ} ⊆ liftCompact a θ0 k κ S := by
  rintro p ⟨hpa, hpd⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hpd
  obtain ⟨h1, h2⟩ := hpd
  refine ⟨hpa, by linarith [(abs_le.mp h1).2], fun m => ?_⟩
  have e : Complex.equivRealProdCLM.symm (axisAffine (-(k * a), -(k * θ0)) (k, k) p + (0, (m : ℝ) * (2 * Real.pi * k))) =
      (k : ℂ) * ((⟨t1 - a, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ) + ⟨p.1 - t1, p.2 - θ1⟩) := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      change -(k * a) + k * p.1 + 0 = k * (t1 - a + (p.1 - t1)); ring
    · rw [Complex.im_ofReal_mul]
      change -(k * θ0) + k * p.2 + (m : ℝ) * (2 * Real.pi * k) = k * (θ1 - θ0 + m * (2 * Real.pi) + (p.2 - θ1)); ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  have h3 : ‖(⟨p.1 - t1, p.2 - θ1⟩ : ℂ)‖ ≤ 2 * ϱ := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    change |p.1 - t1| + |p.2 - θ1| ≤ _; linarith)
  have h4 := norm_sub_le_norm_add (⟨t1 - a, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ) ⟨p.1 - t1, p.2 - θ1⟩
  have h5 : g / 2 ≤ ‖(⟨t1 - a, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ) + ⟨p.1 - t1, p.2 - θ1⟩‖ := by
    linarith [hsep m]
  calc κ ≤ k * (g / 2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hk.le

/-- **The norm at scale `r` around another centre.** Let `(t₁, θ₁)` be a point of the sheet at distance at least `g`
from the source and its images. In log-polar coordinates around it, on `r ≤ g/4` (`r = e^{-x}`, all the way to
`r = 0`), the norm is at most `120 M`. The point may lie on the boundary `t₁ = a` or inside. -/
theorem LiftHeightBound.at_other_centre {δ a θ0 k R κ S g t1 θ1 : ℝ} {u : ℝ × ℝ → ℝ} (hα1 : (α : ℝ) ≤ 1)
    (h : LiftHeightBound α δ a θ0 k R κ S u M) (hM : 0 ≤ M) (hk : 0 < k) (hκ : κ ≤ k * g / 2) (hg : g ≤ 1)
    (hS : t1 + g / 4 ≤ S) (hsep : ∀ m : ℤ, g ≤ ‖(⟨t1 - a, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) :
    PatchC2Bound α {z | a ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
      (fun z => u (centrePolar t1 θ1 z)) (120 * M) := by
  have hE : Convex ℝ {p : ℝ × ℝ | a ≤ p.1 ∧ dist p (t1, θ1) ≤ g / 4} :=
    ((convex_Ici a).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter (convex_closedBall (t1, θ1) (g / 4))
  refine (h.2.1.restrict (smallDisk_subset_liftCompact hk hκ le_rfl hS hsep)).comp_centrePolar hα1 hM hE
    (fun z hz => ?_) (fun z hz => ⟨hz.1, ?_⟩)
  · have h1 : Real.exp (-z.1) ≤ 1 := hz.2.trans (by linarith)
    linarith [Real.exp_le_one_iff.mp h1]
  · have he := Real.exp_pos (-z.1)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    change max |t1 + _ - t1| |θ1 + _ - θ1| ≤ _
    rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos he]
    exact max_le ((mul_le_of_le_one_right he.le (Real.abs_cos_le_one _)).trans hz.2)
      ((mul_le_of_le_one_right he.le (Real.abs_sin_le_one _)).trans hz.2)

/-- **Height norm on the sheet with all holes** (lem:lift, doubling, one half cut as the source). Fix also a lower
bound `g ≤ 1` for the distances between the centres. The lift has polynomially bounded height norm, and around every
other centre `(t₁, θ₁)`, half or full, also its norm at scale `r` is polynomially bounded, for `r ≤ g/4`. -/
theorem halfLift_height_norm_all_centres (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ L C g : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hL : 11 ≤ L) (hC : 1 ≤ C) (hg0 : 0 < g) (hg : g ≤ 1) :
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 < R0 ∧ ∀ {d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1), R ≤ R0 →
      1 / |d| ≤ C * (1 + |Real.log R|) → ∀ f : CircleMeanZeroC2Jet α,
      (∃ κ : ℝ, R < κ ∧ κ ≤ g / 4 ∧ κ⁻¹ ≤ B * (1 + |Real.log R|) ^ n ∧
        LiftHeightBound α δ (filledDoublingA d) θ0 (filledDoublingScale d t.val) R κ (filledDoublingT d + L)
          (halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f)
          (B * (1 + |Real.log R|) ^ n * ‖f‖)) ∧
      ∀ t1 θ1 : ℝ, t1 + g / 4 ≤ filledDoublingT d + L →
        (∀ m : ℤ, g ≤ ‖(⟨t1 - filledDoublingA d, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) →
        PatchC2Bound α {z | filledDoublingA d ≤ (centrePolar t1 θ1 z).1 ∧ Real.exp (-z.1) ≤ g / 4}
          (fun z => halfBoundaryLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (centrePolar t1 θ1 z))
          (120 * (B * (1 + |Real.log R|) ^ n * ‖f‖)) := by
  have hmain := halfLift_height_norm hα hα1 hδ hδ1 hL hC (κ0 := g / 4) (by linarith)
  obtain ⟨B, n, R0, hR0, hmain⟩ := hmain
  refine ⟨B, n, R0, hR0, ?_⟩
  intro d R hd0 hd t θ0 hcentre hR hR1 hRR hdY f
  have hf := hmain hd0 hd t θ0 hcentre hR hR1 hRR hdY f
  refine ⟨hf, fun t1 θ1 hS hsep => ?_⟩
  obtain ⟨κ, hRκ, hκ, hκinv, h⟩ := hf
  have hk0 := (boundary_scale_bounds hd0 hd t hcentre).1
  have hB : 0 ≤ B * (1 + |Real.log R|) ^ n := (inv_pos.mpr (hR.trans hRκ)).le.trans hκinv
  exact h.at_other_centre hα1.le (mul_nonneg hB (norm_nonneg _)) (by linarith) (by nlinarith) hg hS hsep


end Steklov.Realization.Analytic
