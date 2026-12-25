module

public import SteklovLean.Realization.Analytic.AnnulusLaplacian

@[expose] public section

/-! Differences of `u`, `∂_t u` and `Δ u` at two nearby points of one piece of the sheet, at a scale `r`. The three quantities are
collected in `JetClose`, together with all derivatives up to order two with a larger constant; `JetClose` is transitive; this is used to pass from one piece of the height norm to the next. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_40dc85e7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `u`, `r ∂_t u` and `r² Δu` differ by at most `B`; `r ∂_θ u` and `r²` times the second derivatives differ by at most `20 B`. -/
structure JetClose (u : ℝ × ℝ → ℝ) (r B : ℝ) (p p' : ℝ × ℝ) : Prop where
  value : |u p - u p'| ≤ B
  first : r * |smoothJet u 1 p - smoothJet u 1 p'| ≤ B
  laplacian : r ^ 2 * |laplacian2 u p - laplacian2 u p'| ≤ B
  angular : r * |smoothJet u 2 p - smoothJet u 2 p'| ≤ 20 * B
  second : ∀ i : Fin 6, 3 ≤ i.val → r ^ 2 * |smoothJet u i p - smoothJet u i p'| ≤ 20 * B

namespace JetClose
variable {u : ℝ × ℝ → ℝ} {r r' B B' : ℝ} {p q s : ℝ × ℝ}

theorem symm (h : JetClose u r B p q) : JetClose u r B q p :=
  ⟨by rw [abs_sub_comm]; exact h.value, by rw [abs_sub_comm]; exact h.first, by rw [abs_sub_comm]; exact h.laplacian,
    by rw [abs_sub_comm]; exact h.angular, fun i hi => by rw [abs_sub_comm]; exact h.second i hi⟩

theorem mono (h : JetClose u r B p q) (hB : B ≤ B') : JetClose u r B' p q :=
  ⟨h.value.trans hB, h.first.trans hB, h.laplacian.trans hB, h.angular.trans (by linarith), fun i hi => (h.second i hi).trans (by linarith)⟩

theorem scale (h : JetClose u r B p q) (hr' : 0 ≤ r') (hr : r' ≤ r) : JetClose u r' B p q :=
  ⟨h.value, (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans h.first,
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr' hr 2) (abs_nonneg _)).trans h.laplacian,
    (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans h.angular,
    fun i hi => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr' hr 2) (abs_nonneg _)).trans (h.second i hi)⟩

theorem trans (hr : 0 ≤ r) (h : JetClose u r B p q) (h' : JetClose u r B' q s) : JetClose u r (B + B') p s := by
  have key {x y z k B B' : ℝ} (hk : 0 ≤ k) (h1 : k * |x - y| ≤ B) (h2 : k * |y - z| ≤ B') : k * |x - z| ≤ B + B' :=
    (mul_le_mul_of_nonneg_left (abs_sub_le x y z) hk).trans (by rw [mul_add]; exact add_le_add h1 h2)
  refine ⟨?_, key hr h.first h'.first, key (sq_nonneg r) h.laplacian h'.laplacian, ?_, fun i hi => ?_⟩
  rotate_left
  · rw [mul_add]; exact key hr h.angular h'.angular
  · rw [mul_add]; exact key (sq_nonneg r) (h.second i hi) (h'.second i hi)
  have := key (B := B) (B' := B') zero_le_one (by rw [one_mul]; exact h.value) (by rw [one_mul]; exact h'.value)
  rwa [one_mul] at this
end JetClose

section annulus
variable {a c : ℝ} {u : ℝ × ℝ → ℝ} {α : ℝ≥0} {D : Set (ℝ × ℝ)} {M : ℝ}

/-- A sum of three products, at two points. -/
theorem three_products {a a' n n' : Fin 3 → ℝ} {M P : ℝ} (ha : ∀ k, |a k| ≤ 2) (hd : ∀ k, |a k - a' k| ≤ 12 * P)
    (hn' : ∀ k, |n' k| ≤ 2 * M) (hn : ∀ k, |n k - n' k| ≤ 9 * M * P) : |∑ k, a k * n k - ∑ k, a' k * n' k| ≤ 126 * M * P := by
  have k1 (k) : |a k * n k - a' k * n' k| ≤ 42 * M * P := by
    have e : a k * n k - a' k * n' k = a k * (n k - n' k) + (a k - a' k) * n' k := by ring
    have m1 : |a k * (n k - n' k)| ≤ 2 * (9 * M * P) := by rw [abs_mul]; exact mul_le_mul (ha k) (hn k) (abs_nonneg _) zero_le_two
    have m2 : |(a k - a' k) * n' k| ≤ 12 * P * (2 * M) := by
      rw [abs_mul]; exact mul_le_mul (hd k) (hn' k) (abs_nonneg _) ((abs_nonneg _).trans (hd k))
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => k1 k).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **All derivatives at two points near a centre**, in log-polar coordinates. -/
theorem annulus_jet_holder (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D)
    (hb : PatchC2Bound α D (fun z => u (centrePolar a c z)) M) {z z' : ℝ × ℝ} (hz : z ∈ D) (hz' : z' ∈ D)
    (h : ContDiffAt ℝ 2 u (centrePolar a c z)) (h' : ContDiffAt ℝ 2 u (centrePolar a c z')) (hd : dist z z' ≤ 1) :
    Real.exp (-z.1) * |smoothJet u 2 (centrePolar a c z) - smoothJet u 2 (centrePolar a c z')| ≤ 330 * M * dist z z' ^ (α : ℝ) ∧
    ∀ i : Fin 6, 3 ≤ i.val →
      Real.exp (-z.1) ^ 2 * |smoothJet u i (centrePolar a c z) - smoothJet u i (centrePolar a c z')| ≤ 330 * M * dist z z' ^ (α : ℝ) := by
  obtain ⟨G, hG, h1, h2⟩ := hb
  have k (i) := hG.eq_smoothJet hD hz (contDiffAt_comp_centrePolar h) i
  have k' (i) := hG.eq_smoothJet hD hz' (contDiffAt_comp_centrePolar h') i
  have d0 : 0 ≤ dist z z' := dist_nonneg
  have hle := le_rpow_of_le_one d0 hd hα1
  have hlip (i j k : Fin 6) (hk : ∀ z ∈ D, HasFDerivWithinAt (G i) (realCoordinateDifferential (G j z) (G k z)) D z) :
      |G i z - G i z'| ≤ 2 * M * dist z z' :=
    abs_sub_le_of_partials hconv hk (fun z hz => h1 z hz j) (fun z hz => h1 z hz k) hz hz'
  have l1 := hlip 1 3 4 hG.2.2.1
  have l2 := hlip 2 4 5 hG.2.2.2
  have l3 := h2 3 (by decide) z hz z' hz'
  have l4 := h2 4 (by decide) z hz z' hz'
  have l5 := h2 5 (by decide) z hz z' hz'
  have t1 : |z'.1 - z.1| ≤ dist z z' := by rw [abs_sub_comm, ← Real.dist_eq]; exact le_max_left _ _
  have t2 : |z.2 - z'.2| ≤ dist z z' := by rw [← Real.dist_eq]; exact le_max_right _ _
  have hcos : |Real.cos z.2 - Real.cos z'.2| ≤ dist z z' := (Real.abs_cos_sub_cos_le _ _).trans t2
  have hsin : |Real.sin z.2 - Real.sin z'.2| ≤ dist z z' := (Real.abs_sin_sub_sin_le _ _).trans t2
  set d := dist z z'
  set P := d ^ (α : ℝ)
  have hP : 0 ≤ P := d0.trans hle
  have hMP : 0 ≤ M * P := mul_nonneg hM hP
  have hMd := mul_le_mul_of_nonneg_left hle hM
  have c1 := Real.abs_cos_le_one z.2
  have c2 := Real.abs_cos_le_one z'.2
  have s1 := Real.abs_sin_le_one z.2
  have s2 := Real.abs_sin_le_one z'.2
  set C := Real.cos z.2 with hC
  set C' := Real.cos z'.2 with hC'
  set T := Real.sin z.2 with hT
  set T' := Real.sin z'.2 with hT'
  -- products of the sine and the cosine
  have pr {x x' y y' : ℝ} (hx : |x| ≤ 1) (hy' : |y'| ≤ 1) (hxx : |x - x'| ≤ d) (hyy : |y - y'| ≤ d) : |x * y - x' * y'| ≤ 2 * d := by
    rw [show x * y - x' * y' = x * (y - y') + (x - x') * y' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul hx hyy (abs_nonneg _) zero_le_one, mul_le_mul hxx hy' (abs_nonneg _) d0]
  have on {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have pcc := pr c1 c2 hcos hcos
  have pss := pr s1 s2 hsin hsin
  have pcs := pr c1 s2 hcos hsin
  have occ := on c1 c1
  have oss := on s1 s1
  have ocs := on c1 s1
  have two {x y : ℝ} (hx : |x| ≤ y) : |2 * x| ≤ 2 * y := by rw [abs_mul, abs_two]; linarith
  -- the exponential
  have hexp (n : ℕ) (hn : (n : ℝ) ≤ 2) : |1 - Real.exp (n * (z'.1 - z.1))| ≤ 16 * d := by
    set x := (n : ℝ) * (z'.1 - z.1)
    have h5 : |x| ≤ 2 * d := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul hn t1 (abs_nonneg _) zero_le_two
    have h3 : Real.exp |x| - 1 ≤ |x| * Real.exp |x| := by
      have h5 := Real.add_one_le_exp (-|x|)
      have h6 : Real.exp (-|x|) * Real.exp |x| = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos |x|]
    have h4 : |1 - Real.exp x| ≤ Real.exp |x| - 1 := by
      have h5 := Real.exp_le_exp.mpr (le_abs_self x)
      have h6 := Real.exp_le_exp.mpr (neg_abs_le x)
      have h7 := Real.add_one_le_exp (-|x|)
      have h8 := Real.add_one_le_exp |x|
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h6 : Real.exp |x| ≤ 8 := by
      have h7 : Real.exp 2 ≤ 8 := by
        have h8 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h8]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      exact (Real.exp_le_exp.mpr (by linarith)).trans h7
    calc _ ≤ |x| * Real.exp |x| := h4.trans h3
      _ ≤ 2 * d * 8 := mul_le_mul h5 h6 (Real.exp_pos _).le (by linarith)
      _ = 16 * d := by ring
  have hq (n : ℕ) : Real.exp (-z.1) ^ n = Real.exp (n * (z'.1 - z.1)) * Real.exp (-z'.1) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  -- the general component
  have key {x x' : ℝ} (n : ℕ) (hn : (n : ℝ) ≤ 2) (a a' m m' : Fin 3 → ℝ) (e : Real.exp (-z.1) ^ n * x = ∑ k, a k * m k)
      (e' : Real.exp (-z'.1) ^ n * x' = ∑ k, a' k * m' k) (ha : ∀ k, |a k| ≤ 2) (ha' : ∀ k, |a' k| ≤ 2) (hd : ∀ k, |a k - a' k| ≤ 12 * P)
      (hm' : ∀ k, |m' k| ≤ 2 * M) (hm : ∀ k, |m k - m' k| ≤ 9 * M * P) : Real.exp (-z.1) ^ n * |x - x'| ≤ 330 * M * P := by
    have e1 : Real.exp (-z.1) ^ n * (x - x') = (∑ k, a k * m k - ∑ k, a' k * m' k) + (1 - Real.exp (n * (z'.1 - z.1))) * ∑ k, a' k * m' k := by
      rw [mul_sub, e, hq, mul_assoc, e']
      ring
    have h3 : |∑ k, a' k * m' k| ≤ 12 * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 4 * M) fun k _ => ?_).trans (le_of_eq ?_))
      · rw [abs_mul]
        exact (mul_le_mul (ha' k) (hm' k) (abs_nonneg _) zero_le_two).trans (by linarith)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    rw [← abs_of_pos (pow_pos (Real.exp_pos (-z.1)) n), ← abs_mul, e1]
    refine (abs_add_le _ _).trans ?_
    have h4 : |(1 - Real.exp (n * (z'.1 - z.1))) * ∑ k, a' k * m' k| ≤ 16 * d * (12 * M) := by
      rw [abs_mul]
      exact mul_le_mul (hexp n hn) h3 (abs_nonneg _) (by linarith)
    linarith [three_products ha hd hm' hm]
  -- the components of the jet in the polar frame
  let N : ℝ × ℝ → Fin 3 → ℝ := fun z => ![G 3 z + G 1 z, G 4 z + G 2 z, G 5 z - G 1 z]
  have nb (z) (hz : z ∈ D) (k) : |N z k| ≤ 2 * M := by
    fin_cases k
    · exact (abs_add_le _ _).trans (by linarith [h1 z hz 3, h1 z hz 1])
    · exact (abs_add_le _ _).trans (by linarith [h1 z hz 4, h1 z hz 2])
    · exact (abs_sub _ _).trans (by linarith [h1 z hz 5, h1 z hz 1])
  have nd (k) : |N z k - N z' k| ≤ 9 * M * P := by
    fin_cases k
    · change |G 3 z + G 1 z - (G 3 z' + G 1 z')| ≤ _
      rw [show G 3 z + G 1 z - (G 3 z' + G 1 z') = (G 3 z - G 3 z') + (G 1 z - G 1 z') by ring]
      exact (abs_add_le _ _).trans (by linarith)
    · change |G 4 z + G 2 z - (G 4 z' + G 2 z')| ≤ _
      rw [show G 4 z + G 2 z - (G 4 z' + G 2 z') = (G 4 z - G 4 z') + (G 2 z - G 2 z') by ring]
      exact (abs_add_le _ _).trans (by linarith)
    · change |G 5 z - G 1 z - (G 5 z' - G 1 z')| ≤ _
      rw [show G 5 z - G 1 z - (G 5 z' - G 1 z') = (G 5 z - G 5 z') - (G 1 z - G 1 z') by ring]
      exact (abs_sub _ _).trans (by linarith)
  have f {z : ℝ × ℝ} (h : ContDiffAt ℝ 2 u (centrePolar a c z)) (k : ∀ i, G i z = smoothJet (fun z => u (centrePolar a c z)) i z) :
      Real.exp (-z.1) ^ 1 * smoothJet u 2 (centrePolar a c z) = ∑ k, (![Real.cos z.2, -Real.sin z.2, 0] : Fin 3 → ℝ) k * (![G 2 z, G 1 z, 0] : Fin 3 → ℝ) k ∧
      Real.exp (-z.1) ^ 2 * smoothJet u 3 (centrePolar a c z) =
        ∑ k, (![Real.cos z.2 * Real.cos z.2, 2 * (Real.cos z.2 * Real.sin z.2), Real.sin z.2 * Real.sin z.2] : Fin 3 → ℝ) k * N z k ∧
      Real.exp (-z.1) ^ 2 * smoothJet u 4 (centrePolar a c z) =
        ∑ k, (![Real.cos z.2 * Real.sin z.2, Real.sin z.2 * Real.sin z.2 - Real.cos z.2 * Real.cos z.2, -(Real.cos z.2 * Real.sin z.2)] : Fin 3 → ℝ) k * N z k ∧
      Real.exp (-z.1) ^ 2 * smoothJet u 5 (centrePolar a c z) =
        ∑ k, (![Real.sin z.2 * Real.sin z.2, -(2 * (Real.cos z.2 * Real.sin z.2)), Real.cos z.2 * Real.cos z.2] : Fin 3 → ℝ) k * N z k := by
    obtain ⟨e1, e2, e3, e4, e5⟩ := smoothJet_comp_centrePolar h
    dsimp only at e1 e2 e3 e4 e5
    rw [← k 1] at e1
    rw [← k 2] at e2
    rw [← k 3] at e3
    rw [← k 4] at e4
    rw [← k 5] at e5
    have hs : Real.cos z.2 ^ 2 = 1 - Real.sin z.2 ^ 2 := by linarith [Real.sin_sq_add_cos_sq z.2]
    have hs4 : Real.cos z.2 ^ 4 = (1 - Real.sin z.2 ^ 2) ^ 2 := by rw [← hs]; ring
    simp only [Fin.sum_univ_three, N, Matrix.cons_val, e1, e2, e3, e4, e5, polarX, polarY]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp only [hs, hs4] <;> ring
  obtain ⟨f2, f3, f4, f5⟩ := f h k
  obtain ⟨g2, g3, g4, g5⟩ := f h' k'
  have c1' := on c2 c2
  have s1' := on s2 s2
  have cs' := on c2 s2
  have ne {x y : ℝ} (hx : |x| ≤ y) : |-x| ≤ y := by rwa [abs_neg]
  refine ⟨?_, fun i hi => ?_⟩
  · have := key 1 (by norm_num) _ _ _ _ f2 g2 (fun k => by fin_cases k; exacts [c1.trans one_le_two, (ne s1).trans one_le_two, by simp])
      (fun k => by fin_cases k; exacts [c2.trans one_le_two, (ne s2).trans one_le_two, by simp])
      (fun k => by
        fin_cases k
        · exact hcos.trans (by linarith)
        · change |-T - -T'| ≤ _
          rw [show -T - -T' = -(T - T') by ring]
          exact (ne hsin).trans (by linarith)
        · change |(0 : ℝ) - 0| ≤ _
          simp only [sub_zero, abs_zero]; positivity)
      (fun k => by
        fin_cases k
        · exact (h1 z' hz' 2).trans (by linarith)
        · exact (h1 z' hz' 1).trans (by linarith)
        · change |(0 : ℝ)| ≤ _
          simp only [abs_zero]; positivity)
      (fun k => by
        fin_cases k
        · exact l2.trans (by linarith)
        · exact l1.trans (by linarith)
        · change |(0 : ℝ) - 0| ≤ _
          simp only [sub_zero, abs_zero]; positivity)
    rwa [pow_one] at this
  · obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by omega
    · exact key 2 (by norm_num) _ _ _ _ f3 g3 (fun k => by fin_cases k; exacts [occ.trans one_le_two, (two ocs).trans (by norm_num), oss.trans one_le_two])
        (fun k => by fin_cases k; exacts [c1'.trans one_le_two, (two cs').trans (by norm_num), s1'.trans one_le_two])
        (fun k => by
          fin_cases k
          · exact pcc.trans (by linarith)
          · change |2 * (C * T) - 2 * (C' * T')| ≤ _
            rw [← mul_sub]
            exact (two pcs).trans (by linarith)
          · exact pss.trans (by linarith)) (nb z' hz') nd
    · exact key 2 (by norm_num) _ _ _ _ f4 g4
        (fun k => by fin_cases k; exacts [ocs.trans one_le_two, (abs_sub _ _).trans (by linarith), (ne ocs).trans one_le_two])
        (fun k => by fin_cases k; exacts [cs'.trans one_le_two, (abs_sub _ _).trans (by linarith), (ne cs').trans one_le_two])
        (fun k => by
          fin_cases k
          · exact pcs.trans (by linarith)
          · change |T * T - C * C - (T' * T' - C' * C')| ≤ _
            rw [show T * T - C * C - (T' * T' - C' * C') = (T * T - T' * T') - (C * C - C' * C') by ring]
            exact (abs_sub _ _).trans (by linarith)
          · change |-(C * T) - -(C' * T')| ≤ _
            rw [show -(C * T) - -(C' * T') = -(C * T - C' * T') by ring]
            exact (ne pcs).trans (by linarith)) (nb z' hz') nd
    · exact key 2 (by norm_num) _ _ _ _ f5 g5
        (fun k => by fin_cases k; exacts [oss.trans one_le_two, (ne (two ocs)).trans (by norm_num), occ.trans one_le_two])
        (fun k => by fin_cases k; exacts [s1'.trans one_le_two, (ne (two cs')).trans (by norm_num), c1'.trans one_le_two])
        (fun k => by
          fin_cases k
          · exact pss.trans (by linarith)
          · change |-(2 * (C * T)) - -(2 * (C' * T'))| ≤ _
            rw [show -(2 * (C * T)) - -(2 * (C' * T')) = -(2 * (C * T - C' * T')) by ring]
            exact (ne (two pcs)).trans (by linarith)
          · exact pcc.trans (by linarith)) (nb z' hz') nd

/-- **Two points near a centre**, at the scale of the distance to the centre. -/
theorem annulus_jetClose (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D)
    (hb : PatchC2Bound α D (fun z => u (centrePolar a c z)) M) {z p' : ℝ × ℝ} (hz : z ∈ D)
    (h : ContDiffAt ℝ 2 u (centrePolar a c z)) (h' : ContDiffAt ℝ 2 u p') (hd : 4 * dist (centrePolar a c z) p' ≤ Real.exp (-z.1))
    (hD' : ∀ z', centrePolar a c z' = p' → dist z z' ≤ 3 / 4 → z' ∈ D) :
    JetClose u (Real.exp (-z.1)) (102 * M * (dist (centrePolar a c z) p' / Real.exp (-z.1)) ^ (α : ℝ)) (centrePolar a c z) p' := by
  have hr := Real.exp_pos (-z.1)
  have hΔ := annulus_laplacian_holder_of_dist hα1 hM hD hb hz h h' hd hD'
  obtain ⟨z', rfl, h2, h3⟩ := exists_polar_neighbour z p' hd
  have hz' := hD' z' rfl h3
  obtain ⟨hang, hsec⟩ := annulus_jet_holder hα1 hM hD hconv hb hz hz' h h' (h3.trans (by norm_num))
  obtain ⟨G, hG, h1, -⟩ := hb
  have k (i) := hG.eq_smoothJet hD hz (contDiffAt_comp_centrePolar h) i
  have k' (i) := hG.eq_smoothJet hD hz' (contDiffAt_comp_centrePolar h') i
  have hx : dist (centrePolar a c z) (centrePolar a c z') / Real.exp (-z.1) ≤ 1 := by rw [div_le_one hr]; linarith [dist_nonneg (x := centrePolar a c z) (y := centrePolar a c z')]
  have hx0 : 0 ≤ dist (centrePolar a c z) (centrePolar a c z') / Real.exp (-z.1) := div_nonneg dist_nonneg hr.le
  have hle := le_rpow_of_le_one hx0 hx hα1
  have hzz : dist z z' ≤ 3 * (dist (centrePolar a c z) (centrePolar a c z') / Real.exp (-z.1)) := by
    rw [mul_div_assoc', le_div_iff₀ hr]
    linarith
  set X := dist (centrePolar a c z) (centrePolar a c z') / Real.exp (-z.1)
  have hlip (i j k : Fin 6) (hk : ∀ z ∈ D, HasFDerivWithinAt (G i) (realCoordinateDifferential (G j z) (G k z)) D z) :
      |G i z - G i z'| ≤ 6 * M * X := by
    have := abs_sub_le_of_partials hconv hk (fun z hz => h1 z hz j) (fun z hz => h1 z hz k) hz hz'
    nlinarith
  have l0 := hlip 0 1 2 hG.2.1
  have l1 := hlip 1 3 4 hG.2.2.1
  have l2 := hlip 2 4 5 hG.2.2.2
  have hMX := mul_le_mul_of_nonneg_left hle hM
  have hMX0 : 0 ≤ M * X := mul_nonneg hM hx0
  have hpw : 330 * M * dist z z' ^ (α : ℝ) ≤ 20 * (102 * M * X ^ (α : ℝ)) := by
    have h4 := Real.rpow_le_rpow dist_nonneg hzz α.coe_nonneg
    rw [Real.mul_rpow (by norm_num) hx0] at h4
    have h5 : (3 : ℝ) ^ (α : ℝ) ≤ 3 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα1
    have h6 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hx0 _))) hM
    linarith [mul_nonneg hM (Real.rpow_nonneg hx0 (α : ℝ))]
  refine ⟨?_, ?_, hΔ, hang.trans hpw, fun i hi => (hsec i hi).trans hpw⟩
  · have e : |u (centrePolar a c z) - u (centrePolar a c z')| = |G 0 z - G 0 z'| := by rw [k 0, k' 0]; rfl
    rw [e]
    linarith
  · -- `ρ ∂_t u = -(cos z₂ G₁ + sin z₂ G₂)`
    have f {z : ℝ × ℝ} (hz : z ∈ D) (h : ContDiffAt ℝ 2 u (centrePolar a c z)) (k : ∀ i, G i z = smoothJet (fun z => u (centrePolar a c z)) i z) :
        Real.exp (-z.1) * smoothJet u 1 (centrePolar a c z) = -(Real.cos z.2 * G 1 z + Real.sin z.2 * G 2 z) := by
      obtain ⟨e1, e2, -⟩ := smoothJet_comp_centrePolar h
      dsimp only at e1 e2
      rw [k 1, k 2, e1, e2]
      unfold polarX polarY
      linear_combination Real.exp (-z.1) * smoothJet u 1 (centrePolar a c z) * -(Real.sin_sq_add_cos_sq z.2)
    have f1 := f hz h k
    have f2 := f hz' h' k'
    have hcos : |Real.cos z.2 - Real.cos z'.2| ≤ 3 * X :=
      (Real.abs_cos_sub_cos_le _ _).trans ((le_max_right (dist z.1 z'.1) (dist z.2 z'.2)).trans hzz)
    have hsin : |Real.sin z.2 - Real.sin z'.2| ≤ 3 * X :=
      (Real.abs_sin_sub_sin_le _ _).trans ((le_max_right (dist z.1 z'.1) (dist z.2 z'.2)).trans hzz)
    have hexp : |1 - Real.exp (z'.1 - z.1)| ≤ 6 * X := by
      have h4 : |z'.1 - z.1| ≤ dist z z' := by rw [abs_sub_comm, ← Real.dist_eq]; exact le_max_left _ _
      have h5 := Real.abs_exp_sub_one_le (h4.trans (h3.trans (by norm_num)))
      rw [abs_sub_comm]
      linarith
    have hq : Real.exp (-z.1) = Real.exp (z'.1 - z.1) * Real.exp (-z'.1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    set N := Real.cos z.2 * G 1 z + Real.sin z.2 * G 2 z
    set N' := Real.cos z'.2 * G 1 z' + Real.sin z'.2 * G 2 z'
    have e : Real.exp (-z.1) * (smoothJet u 1 (centrePolar a c z) - smoothJet u 1 (centrePolar a c z')) =
        -(N - N') - (1 - Real.exp (z'.1 - z.1)) * N' := by
      rw [mul_sub, f1, hq, mul_assoc, f2]
      ring
    have m {x y b d : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ d) : |x * y| ≤ b * d := by
      rw [abs_mul]
      exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    have hN' : |N'| ≤ 2 * M := (abs_add_le _ _).trans (by
      linarith [m (Real.abs_cos_le_one z'.2) (h1 z' hz' 1), m (Real.abs_sin_le_one z'.2) (h1 z' hz' 2)])
    have hNN : |N - N'| ≤ 18 * (M * X) := by
      have e2 : N - N' = Real.cos z.2 * (G 1 z - G 1 z') + (Real.cos z.2 - Real.cos z'.2) * G 1 z' +
          (Real.sin z.2 * (G 2 z - G 2 z') + (Real.sin z.2 - Real.sin z'.2) * G 2 z') := by
        simp only [N, N']
        ring
      rw [e2]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
      linarith [m (Real.abs_cos_le_one z.2) l1, m (Real.abs_sin_le_one z.2) l2, m hcos (h1 z' hz' 1), m hsin (h1 z' hz' 2)]
    rw [← abs_of_pos hr, ← abs_mul, e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith [m hexp hN']
end annulus

section segment
variable {u : ℝ × ℝ → ℝ} {p p' : ℝ × ℝ}

/-- Mean value estimate for a component of the jet along a segment. -/
theorem jet_segment_le {i j k : Fin 6} {C : ℝ} (hd : ∀ y ∈ segment ℝ p p', HasFDerivAt (smoothJet u i) (realCoordinateDifferential (smoothJet u j y) (smoothJet u k y)) y)
    (hj : ∀ y ∈ segment ℝ p p', |smoothJet u j y| ≤ C) (hk : ∀ y ∈ segment ℝ p p', |smoothJet u k y| ≤ C) :
    |smoothJet u i p - smoothJet u i p'| ≤ 2 * C * dist p p' :=
  abs_sub_le_of_partials (convex_segment p p') (fun y hy => (hd y hy).hasFDerivWithinAt) hj hk (left_mem_segment ℝ p p') (right_mem_segment ℝ p p')
end segment


end Steklov.Realization.Analytic
