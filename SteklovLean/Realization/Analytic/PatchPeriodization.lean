module

public import SteklovLean.Realization.Analytic.PatchC2Full

@[expose] public section

/-! For the height norm of the monopoles in lem:sheet: the `C^{2,α}` norm of a periodization. The function vanishes for
`|y| ≥ 3` and the period is at least three, so at most four terms are nonzero near every point. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

/-- The shift by `m` periods in the second variable. -/
def periodShift (L : ℝ) (m : ℤ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.2 + (m : ℝ) * L)

/-- The points all of whose shifts are in `D`. -/
def periodCore (L : ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | ∀ m : ℤ, periodShift L m z ∈ D}

/-- The integers of the shifts which can be nonzero near `z`. -/
def periodWindow (L : ℝ) (z : ℝ × ℝ) : Finset ℤ := Finset.Icc (-round (z.2 / L) - 1) (-round (z.2 / L) + 1)

theorem card_periodWindow (L : ℝ) (z : ℝ × ℝ) : (periodWindow L z).card = 3 := by
  unfold periodWindow
  rw [Int.card_Icc]
  omega

/-- Outside the window all points at distance less than one have shifts with `|y| ≥ 3`. -/
theorem three_le_of_notMem_periodWindow {L : ℝ} (hL : 3 ≤ L) {z w : ℝ × ℝ} (hw : dist z w < 1) {m : ℤ}
    (hm : m ∉ periodWindow L z) : 3 ≤ |(periodShift L m w).2| := by
  have hL0 : 0 < L := by linarith
  have h1 : |z.2 / L - round (z.2 / L)| ≤ 1 / 2 := abs_sub_round _
  have h2 : 2 ≤ |(m : ℝ) + round (z.2 / L)| := by
    have h3 : 2 ≤ |m + round (z.2 / L)| := by
      unfold periodWindow at hm
      rw [Finset.mem_Icc] at hm
      rcases le_total 0 (m + round (z.2 / L)) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast h3
  have h3 : 3 / 2 ≤ |z.2 / L + m| := by
    have e : (m : ℝ) + round (z.2 / L) = (z.2 / L + m) - (z.2 / L - round (z.2 / L)) := by ring
    rw [e] at h2
    linarith [abs_sub (z.2 / L + m) (z.2 / L - round (z.2 / L))]
  have h4 : 9 / 2 ≤ |z.2 + m * L| := by
    have e : z.2 + m * L = (z.2 / L + m) * L := by field_simp
    rw [e, abs_mul, abs_of_pos hL0]
    nlinarith
  have h5 : |z.2 - w.2| < 1 := (le_max_right _ _).trans_lt (by rwa [Prod.dist_eq] at hw)
  change 3 ≤ |w.2 + m * L|
  have e : z.2 + m * L = (w.2 + m * L) + (z.2 - w.2) := by ring
  rw [e] at h4
  linarith [abs_add_le (w.2 + m * L) (z.2 - w.2)]

section
variable {α : ℝ≥0} {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {G : Fin 6 → ℝ × ℝ → ℝ} {M L : ℝ}

theorem dist_periodShift (m : ℤ) (z w : ℝ × ℝ) : dist (periodShift L m z) (periodShift L m w) = dist z w := by
  simp [periodShift, Prod.dist_eq]

/-- The periodization near `z` is the sum over the window of `z`. -/
theorem tsum_periodShift_eq {k : ℝ × ℝ → ℝ} (hL : 3 ≤ L) (hk : ∀ z ∈ D, 3 ≤ |z.2| → k z = 0) {z w : ℝ × ℝ}
    (hw : w ∈ periodCore L D) (hzw : dist z w < 1) :
    ∑' m : ℤ, k (periodShift L m w) = ∑ m ∈ periodWindow L z, k (periodShift L m w) :=
  tsum_eq_sum fun m hm => hk _ (hw m) (three_le_of_notMem_periodWindow hL hzw hm)

theorem hasFDerivWithinAt_periodization {k p q : ℝ × ℝ → ℝ} (hL : 3 ≤ L) (hk : ∀ z ∈ D, 3 ≤ |z.2| → k z = 0)
    (hp : ∀ z ∈ D, 3 ≤ |z.2| → p z = 0) (hq : ∀ z ∈ D, 3 ≤ |z.2| → q z = 0)
    (hd : ∀ z ∈ D, HasFDerivWithinAt k (realCoordinateDifferential (p z) (q z)) D z) {z : ℝ × ℝ} (hz : z ∈ periodCore L D) :
    HasFDerivWithinAt (fun z => ∑' m : ℤ, k (periodShift L m z)) (realCoordinateDifferential
      (∑' m : ℤ, p (periodShift L m z)) (∑' m : ℤ, q (periodShift L m z))) (periodCore L D) z := by
  have hself : dist z z < 1 := by rw [dist_self]; exact one_pos
  rw [tsum_periodShift_eq hL hp hz hself, tsum_periodShift_eq hL hq hz hself]
  have hS (m : ℤ) : HasFDerivAt (periodShift L m) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const ((m : ℝ) * L))).congr_fderiv ?_
    ext <;> simp
  have h := HasFDerivWithinAt.fun_sum (u := periodWindow L z) fun m _ =>
    (hd _ (hz m)).comp z (hS m).hasFDerivWithinAt (fun w hw => hw m : MapsTo (periodShift L m) (periodCore L D) D)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_ (tsum_periodShift_eq hL hk hz hself)
  · ext <;> simp [realCoordinateDifferential, ContinuousLinearMap.sum_apply]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z one_pos)] with w hw hzw
    exact tsum_periodShift_eq hL hk hw (by rwa [dist_comm])

/-- **Norm of a periodization.** -/
theorem PatchC2Full.periodization (hL : 3 ≤ L) (hjet : IsPatchJet D g G) (hG : IsFullBound α D G M) (hM : 0 ≤ M)
    (hzero : ∀ i, ∀ z ∈ D, 3 ≤ |z.2| → G i z = 0) :
    PatchC2Full α (periodCore L D) (fun z => ∑' m : ℤ, g (periodShift L m z)) (6 * M) := by
  obtain ⟨g0, g1, g2, g3⟩ := hjet
  have hself (z : ℝ × ℝ) : dist z z < 1 := by rw [dist_self]; exact one_pos
  have hsum {z : ℝ × ℝ} (u : ℤ → ℝ) {X : ℝ} (hu : ∀ m, |u m| ≤ X) : |∑ m ∈ periodWindow L z, u m| ≤ 3 * X := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => hu m).trans_eq ?_)
    rw [Finset.sum_const, card_periodWindow, nsmul_eq_mul]
    norm_num
  have hb {z} (hz : z ∈ periodCore L D) (i) : |∑' m : ℤ, G i (periodShift L m z)| ≤ 3 * M := by
    rw [tsum_periodShift_eq hL (hzero i) hz (hself z)]
    exact hsum _ fun m => hG.1 _ (hz m) i
  refine ⟨fun i z => ∑' m : ℤ, G i (periodShift L m z), ⟨fun z hz => tsum_congr fun m => g0 _ (hz m), fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩, fun z hz i => (hb hz i).trans (by linarith), fun i z hz w hw => ?_⟩
  · exact hasFDerivWithinAt_periodization hL (hzero 0) (hzero 1) (hzero 2) g1 hz
  · exact hasFDerivWithinAt_periodization hL (hzero 1) (hzero 3) (hzero 4) g2 hz
  · exact hasFDerivWithinAt_periodization hL (hzero 2) (hzero 4) (hzero 5) g3 hz
  · rcases lt_or_ge (dist z w) 1 with h | h
    · change |(∑' m : ℤ, G i (periodShift L m z)) - ∑' m : ℤ, G i (periodShift L m w)| ≤ _
      rw [tsum_periodShift_eq hL (hzero i) hz (hself z), tsum_periodShift_eq hL (hzero i) hw h, ← Finset.sum_sub_distrib]
      have hr : 0 ≤ M * dist z w ^ (α : ℝ) := mul_nonneg hM (Real.rpow_nonneg dist_nonneg _)
      refine (hsum (X := M * dist z w ^ (α : ℝ)) _ fun m => ?_).trans (by linarith)
      have h1 := hG.2 i _ (hz m) _ (hw m)
      rwa [dist_periodShift] at h1
    · have h1 := Real.one_le_rpow h α.coe_nonneg
      calc _ ≤ 6 * M := (abs_sub _ _).trans (by linarith [hb hz i, hb hw i])
        _ ≤ _ := le_mul_of_one_le_right (by linarith) h1

end

end Steklov.Realization.Analytic
