module

public import SteklovLean.Realization.Analytic.PatchActualJet

@[expose] public section

/-! Second derivatives of a height near one centre. From a patch bound `M` in log-polar coordinates: the derivatives of order `k` are at
most `4 M / ρᵏ`, and the Laplacian satisfies a Hölder bound at the scale of the distance `ρ` to the centre. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_3263d984_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {a c : ℝ} {u : ℝ × ℝ → ℝ} {α : ℝ≥0} {D : Set (ℝ × ℝ)} {M : ℝ}

theorem contDiffAt_comp_centrePolar {z : ℝ × ℝ} (h : ContDiffAt ℝ 2 u (centrePolar a c z)) :
    ContDiffAt ℝ 2 (fun z => u (centrePolar a c z)) z :=
  h.comp z ((contDiff_centrePolar a c).of_le (by simp)).contDiffAt

/-- The derivatives of `u` near a centre. -/
theorem annulus_size (hD : UniqueDiffOn ℝ D) (hb : PatchC2Bound α D (fun z => u (centrePolar a c z)) M) {z : ℝ × ℝ} (hz : z ∈ D)
    (h : ContDiffAt ℝ 2 u (centrePolar a c z)) : |smoothJet u 0 (centrePolar a c z)| ≤ M ∧
    (∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 2 → Real.exp (-z.1) * |smoothJet u i (centrePolar a c z)| ≤ 2 * M) ∧
    ∀ i : Fin 6, 3 ≤ i.val → Real.exp (-z.1) ^ 2 * |smoothJet u i (centrePolar a c z)| ≤ 4 * M := by
  obtain ⟨G, hG, h1, -⟩ := hb
  refine smoothJet_bound_of_polar h fun i => ?_
  rw [← hG.eq_smoothJet hD hz (contDiffAt_comp_centrePolar h)]
  exact h1 z hz i

/-- The Laplacian. -/
def laplacian2 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := smoothJet u 3 p + smoothJet u 5 p

theorem le_rpow_of_le_one {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hα1 : (α : ℝ) ≤ 1) : d ≤ d ^ (α : ℝ) := by
  rcases hd.eq_or_lt with rfl | h
  · exact Real.rpow_nonneg le_rfl _
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h hd1 hα1

/-- **The Hölder bound of the Laplacian near a centre**, in log-polar coordinates. -/
theorem annulus_laplacian_holder (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hD : UniqueDiffOn ℝ D)
    (hb : PatchC2Bound α D (fun z => u (centrePolar a c z)) M) {z z' : ℝ × ℝ} (hz : z ∈ D) (hz' : z' ∈ D)
    (h : ContDiffAt ℝ 2 u (centrePolar a c z)) (h' : ContDiffAt ℝ 2 u (centrePolar a c z')) (hd : dist z z' ≤ 1) :
    Real.exp (-z.1) ^ 2 * |laplacian2 u (centrePolar a c z) - laplacian2 u (centrePolar a c z')| ≤ 34 * M * dist z z' ^ (α : ℝ) := by
  obtain ⟨G, hG, h1, h2⟩ := hb
  have e := laplacian_centrePolar h
  have e' := laplacian_centrePolar h'
  have k (i) := hG.eq_smoothJet hD hz (contDiffAt_comp_centrePolar h) i
  have k' (i) := hG.eq_smoothJet hD hz' (contDiffAt_comp_centrePolar h') i
  rw [← k 3, ← k 5] at e
  rw [← k' 3, ← k' 5] at e'
  have b3 := h2 3 (by decide) z hz z' hz'
  have b5 := h2 5 (by decide) z hz z' hz'
  have s3 := h1 z' hz' 3
  have s5 := h1 z' hz' 5
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  have hle := le_rpow_of_le_one hd0 hd hα1
  have h1' : |z.1 - z'.1| ≤ dist z z' := by rw [← Real.dist_eq]; exact le_max_left _ _
  set d := dist z z'
  set P := d ^ (α : ℝ)
  change Real.exp (-z.1) ^ 2 * laplacian2 u (centrePolar a c z) = _ at e
  change Real.exp (-z'.1) ^ 2 * laplacian2 u (centrePolar a c z') = _ at e'
  set x := laplacian2 u (centrePolar a c z)
  set x' := laplacian2 u (centrePolar a c z')
  set t := z'.1 - z.1
  have ht : |t| ≤ d := by rw [abs_sub_comm]; exact h1'
  have hq : Real.exp (-z.1) ^ 2 = Real.exp (2 * t) * Real.exp (-z'.1) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    simp only [t]
    push_cast
    ring
  have hexp : |1 - Real.exp (2 * t)| ≤ 16 * d := by
    have h3 : Real.exp (|2 * t|) - 1 ≤ |2 * t| * Real.exp |2 * t| := by
      have h5 := Real.add_one_le_exp (-|2 * t|)
      have h6 : Real.exp (-|2 * t|) * Real.exp |2 * t| = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos |2 * t|]
    have h4 : |1 - Real.exp (2 * t)| ≤ Real.exp |2 * t| - 1 := by
      have h5 := Real.exp_le_exp.mpr (le_abs_self (2 * t))
      have h6 := Real.exp_le_exp.mpr (neg_abs_le (2 * t))
      have h7 := Real.add_one_le_exp (-|2 * t|)
      have h8 := Real.add_one_le_exp (|2 * t|)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h5 : |2 * t| ≤ 2 * d := by rw [abs_mul, abs_two]; linarith
    have h6 : Real.exp |2 * t| ≤ 8 := by
      have h7 : Real.exp 2 ≤ 8 := by
        have h8 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h8]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      exact (Real.exp_le_exp.mpr (by linarith)).trans h7
    calc _ ≤ |2 * t| * Real.exp |2 * t| := h4.trans h3
      _ ≤ 2 * d * 8 := mul_le_mul h5 h6 (Real.exp_pos _).le (by linarith)
      _ = 16 * d := by ring
  have key : Real.exp (-z.1) ^ 2 * (x - x') = (G 3 z - G 3 z') + (G 5 z - G 5 z') + (1 - Real.exp (2 * t)) * (G 3 z' + G 5 z') := by
    rw [mul_sub, e, hq, mul_assoc, e']
    ring
  have hs : |G 3 z' + G 5 z'| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  rw [← abs_of_pos (pow_pos (Real.exp_pos (-z.1)) 2), ← abs_mul, key]
  refine (abs_add_three _ _ _).trans ?_
  have h9 : |(1 - Real.exp (2 * t)) * (G 3 z' + G 5 z')| ≤ 16 * d * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul hexp hs (abs_nonneg _) (by linarith)
  have h10 := mul_le_mul_of_nonneg_left hle hM
  linarith

/-- **Log-polar coordinates of a nearby point**, on the same branch. -/
theorem exists_polar_neighbour (z p' : ℝ × ℝ) (h : 4 * dist (centrePolar a c z) p' ≤ Real.exp (-z.1)) :
    ∃ z', centrePolar a c z' = p' ∧ Real.exp (-z.1) * dist z z' ≤ 3 * dist (centrePolar a c z) p' ∧ dist z z' ≤ 3 / 4 := by
  have hr := Real.exp_pos (-z.1)
  set r := Real.exp (-z.1) with hrd
  set d := dist (centrePolar a c z) p' with hdd
  have hd0 : 0 ≤ d := dist_nonneg
  let w : ℂ := Complex.exp (⟨-z.1, z.2⟩ : ℂ)
  have hw : ‖w‖ = r := Complex.norm_exp _
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hwre : w.re = r * Real.cos z.2 := Complex.exp_re _
  have hwim : w.im = r * Real.sin z.2 := Complex.exp_im _
  let v : ℂ := ⟨p'.1 - a, p'.2 - c⟩
  have hvw : ‖v - w‖ ≤ 2 * d := by
    have h1 : |(v - w).re| ≤ d := by
      have : (v - w).re = p'.1 - (centrePolar a c z).1 := by
        rw [Complex.sub_re, hwre]
        simp only [v, centrePolar]
        ring
      rw [this, abs_sub_comm, ← Real.dist_eq]
      exact le_max_left _ _
    have h2 : |(v - w).im| ≤ d := by
      have : (v - w).im = p'.2 - (centrePolar a c z).2 := by
        rw [Complex.sub_im, hwim]
        simp only [v, centrePolar]
        ring
      rw [this, abs_sub_comm, ← Real.dist_eq]
      exact le_max_right _ _
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  let ε : ℂ := (v - w) / w
  have hε : ‖ε‖ ≤ 2 * d / r := by
    rw [norm_div, hw]
    exact div_le_div_of_nonneg_right hvw hr.le
  have hdr : d / r ≤ 1 / 4 := by rw [div_le_iff₀ hr]; linarith
  have hε2 : ‖ε‖ ≤ 1 / 2 := hε.trans (by rw [mul_div_assoc]; linarith)
  have hlog := Complex.norm_log_one_add_half_le_self hε2
  have hne : 1 + ε ≠ 0 := fun h0 => by
    have h1 : ε = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hε2
    norm_num at hε2
  set L := Complex.log (1 + ε) with hL
  have hLn : ‖L‖ ≤ 3 * (d / r) := hlog.trans (by rw [mul_div_assoc] at hε; linarith)
  have hv : v = Complex.exp (⟨-z.1, z.2⟩ + L) := by
    rw [Complex.exp_add, hL, Complex.exp_log hne]
    change v = w * (1 + (v - w) / w)
    field_simp
    ring
  have hdist : dist z (z.1 - L.re, z.2 + L.im) ≤ ‖L‖ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · rw [sub_sub_cancel]
      exact Complex.abs_re_le_norm L
    · rw [sub_add_cancel_left, abs_neg]
      exact Complex.abs_im_le_norm L
  refine ⟨(z.1 - L.re, z.2 + L.im), ?_, ?_, ?_⟩
  · have e1 : (⟨-z.1, z.2⟩ + L : ℂ).re = -(z.1 - L.re) := by simp; ring
    have e2 : (⟨-z.1, z.2⟩ + L : ℂ).im = z.2 + L.im := by simp
    have h1 := congrArg Complex.re hv
    have h2 := congrArg Complex.im hv
    rw [Complex.exp_re, e1, e2] at h1
    rw [Complex.exp_im, e1, e2] at h2
    change p'.1 - a = _ at h1
    change p'.2 - c = _ at h2
    unfold centrePolar
    exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
  · calc r * dist z (z.1 - L.re, z.2 + L.im) ≤ r * (3 * (d / r)) := mul_le_mul_of_nonneg_left (hdist.trans hLn) hr.le
      _ = 3 * d := by field_simp
  · exact (hdist.trans hLn).trans (by linarith)

/-- **The Hölder bound of the Laplacian near a centre** at the scale of the distance `ρ` to the centre. -/
theorem annulus_laplacian_holder_of_dist (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hD : UniqueDiffOn ℝ D)
    (hb : PatchC2Bound α D (fun z => u (centrePolar a c z)) M) {z p' : ℝ × ℝ} (hz : z ∈ D)
    (h : ContDiffAt ℝ 2 u (centrePolar a c z)) (h' : ContDiffAt ℝ 2 u p') (hd : 4 * dist (centrePolar a c z) p' ≤ Real.exp (-z.1))
    (hD' : ∀ z', centrePolar a c z' = p' → dist z z' ≤ 3 / 4 → z' ∈ D) :
    Real.exp (-z.1) ^ 2 * |laplacian2 u (centrePolar a c z) - laplacian2 u p'| ≤
      102 * M * (dist (centrePolar a c z) p' / Real.exp (-z.1)) ^ (α : ℝ) := by
  obtain ⟨z', rfl, h2, h3⟩ := exists_polar_neighbour z p' hd
  have hr := Real.exp_pos (-z.1)
  refine (annulus_laplacian_holder hα1 hM hD hb hz (hD' z' rfl h3) h h' (by linarith)).trans ?_
  have h4 : dist z z' ≤ 3 * (dist (centrePolar a c z) (centrePolar a c z') / Real.exp (-z.1)) := by
    rw [mul_div_assoc', le_div_iff₀ hr]
    linarith
  have h5 : 0 ≤ dist (centrePolar a c z) (centrePolar a c z') / Real.exp (-z.1) := div_nonneg dist_nonneg hr.le
  have h6 := Real.rpow_le_rpow dist_nonneg h4 α.coe_nonneg
  rw [Real.mul_rpow (by norm_num) h5] at h6
  have h7 : (3 : ℝ) ^ (α : ℝ) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα1
  have h8 := h6.trans (mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg h5 _))
  calc _ ≤ 34 * M * (3 * (dist (centrePolar a c z) (centrePolar a c z') / Real.exp (-z.1)) ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left h8 (by linarith)
    _ = _ := by ring


end Steklov.Realization.Analytic
