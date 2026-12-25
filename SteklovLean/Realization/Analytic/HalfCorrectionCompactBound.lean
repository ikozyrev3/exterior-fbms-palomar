module

public import SteklovLean.Realization.Analytic.FilledPolarInversion
public import SteklovLean.Realization.Analytic.HalfCorrectionEndEstimate
import all SteklovLean.Realization.Analytic.HalfCorrectionEndEstimate

@[expose] public section

/-! For lem:lift: `C^{2,α}` bounds for the correction of the canonical half-centre lift in the coordinates
`(t, θ)` of the sheet, on the compact part away from the half centre. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_24c46592_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {b a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (J : FilledC2HolderJet b α)
  (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (ha : 0 ≤ a)

/-- The log-polar derivatives around `(t + r, θ)` at the two points corresponding to `(t, θ)` and `(t', θ + h)`. -/
theorem polar_values_near (x0 : Ici a) (t : Ici b) (θ : ℝ) {l M : ℝ} (hl : l + 2 ≤ x0.val)
    (hM : ∀ x : Ici a, l ≤ x.val → ∀ φ : ℝ,
      filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-x0.val)) θ a).jet ha hα1) x φ ≤ M)
    {x' : Ici a} {η v : ℝ} (hv : v ≤ 1 / 6) (hx' : |x'.val - x0.val| ≤ 3 * v) (hη : |η| ≤ 3 * v)
    (i : Fin 6) (hi : i ≠ 0) :
    let U := (reflectedDiskJet hα J hB (t.val + Real.exp (-x0.val)) θ a).jet ha hα1
    |values (U.val i) (x', ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi))) -
      values (U.val i) (x0, (Real.pi : AddCircle (2 * Real.pi)))| ≤ 6 * M * v ^ (α : ℝ) := by
  intro U
  have hv0 : 0 ≤ v := by linarith [abs_nonneg η]
  have hvα : v ≤ v ^ (α : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hv0 (by linarith) α.coe_nonneg hα1
  have hxl := (abs_le.mp hx').1
  have hxu := (abs_le.mp hx').2
  have hM0 : 0 ≤ M := (filledUnitC2Size_nonneg U x0 0).trans (hM x0 (by linarith) 0)
  set p : FilledCylinder a := (x', ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi))) with hp
  set q : FilledCylinder a := (x0, (Real.pi : AddCircle (2 * Real.pi))) with hq
  have hd : dist p q ≤ 3 * v := by
    rw [Prod.dist_eq]
    refine max_le (by rw [Subtype.dist_eq, Real.dist_eq]; exact hx') ?_
    change dist ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi)) (Real.pi : AddCircle (2 * Real.pi)) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left]
    exact QuotientAddGroup.norm_mk_le_norm.trans hη
  have hstrip (z : FilledCylinder a) (hz : z ∈ filledRadialStrip a l (x0.val + 1)) (j : Fin 6) (hj : 3 ≤ j.val) :
      |values (U.val j) z| ≤ M := by
    obtain ⟨y, ψ⟩ := z
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    obtain ⟨s3, s4, s5⟩ := abs_second_le_filledUnitC2Size U y φ
    have h := hM y hz.1 φ
    have hcase : j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact s3.trans h
    · exact s4.trans h
    · exact s5.trans h
  have hpS : p ∈ filledRadialStrip a l (x0.val + 1) := by
    change l ≤ x'.val ∧ x'.val ≤ x0.val + 1
    constructor <;> linarith
  have hqS : q ∈ filledRadialStrip a l (x0.val + 1) := by
    change l ≤ x0.val ∧ x0.val ≤ x0.val + 1
    constructor <;> linarith
  have hfirst {y : ℝ} (h : y ≤ 2 * M * dist p q) : y ≤ 6 * M * v ^ (α : ℝ) := by
    refine h.trans ?_
    calc 2 * M * dist p q ≤ 2 * M * (3 * v ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hcase : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have hsecond (j : Fin 6) (hj : j = 3 ∨ j = 4 ∨ j = 5) :
      |values (U.val j) p - values (U.val j) q| ≤ 6 * M * v ^ (α : ℝ) := by
    refine (abs_second_sub_le_filledUnitC2Size U hM p q (by change l + 1 ≤ x'.val; linarith)
      (by linarith) j hj).trans ?_
    have h1 : dist p q ^ (α : ℝ) ≤ 3 * v ^ (α : ℝ) := by
      refine (Real.rpow_le_rpow dist_nonneg hd α.coe_nonneg).trans ?_
      rw [Real.mul_rpow (by norm_num) hv0]
      have h2 : (3 : ℝ) ^ (α : ℝ) ≤ 3 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα1
      gcongr
    have h3 : 0 ≤ v ^ (α : ℝ) := by positivity
    calc M * dist p q ^ (α : ℝ) ≤ M * (3 * v ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h1 hM0
      _ ≤ _ := by nlinarith [mul_nonneg hM0 h3]
  rcases hcase with rfl | rfl | h
  · exact hfirst (filledStrip_lipschitz U 1 hM0 (fun z hz => hstrip z hz 3 (by decide))
      (fun z hz => hstrip z hz 4 (by decide)) rfl hpS hqS)
  · exact hfirst (filledStrip_lipschitz U 2 hM0 (fun z hz => hstrip z hz 4 (by decide))
      (fun z hz => hstrip z hz 5 (by decide)) rfl hpS hqS)
  · exact hsecond i h

/-- Second derivatives of `J` at `(t, θ)` and at a point at distance `≤ r v`, `v ≤ 1/6`, from it. -/
theorem second_derivatives_near (x0 : Ici a) (t t' : Ici b) (θ h : ℝ) {l M v : ℝ} (hal : a ≤ l)
    (hl : l + 2 ≤ x0.val)
    (hM : ∀ x : Ici a, l ≤ x.val → ∀ φ : ℝ,
      filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-x0.val)) θ a).jet ha hα1) x φ ≤ M)
    (hv : v ≤ 1 / 6) (h1 : |t'.val - t.val| ≤ Real.exp (-x0.val) * v)
    (h2 : |h| ≤ Real.exp (-x0.val) * v) (i : Fin 6) (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    Real.exp (-x0.val) ^ 2 * |values (J.val i) (t, (θ : AddCircle (2 * Real.pi)))| ≤ 2 * M ∧
    Real.exp (-x0.val) ^ 2 * |values (J.val i) (t', ((θ + h : ℝ) : AddCircle (2 * Real.pi))) -
      values (J.val i) (t, (θ : AddCircle (2 * Real.pi)))| ≤ 132 * M * v ^ (α : ℝ) := by
  set r := Real.exp (-x0.val) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h2) hr0
  let w := reflectedDiskJet hα J hB (t.val + r) θ a
  let U := w.jet ha hα1
  have hM0 : 0 ≤ M := (filledUnitC2Size_nonneg U x0 0).trans (hM x0 (by linarith) 0)
  obtain ⟨ξ, η, hξ, hη, hz1, hz2⟩ := exists_polar_near hr0 h1 h2 hv
  let x' : Ici a := ⟨x0.val - ξ, by have := (abs_le.mp hξ).2; simp only [mem_Ici]; linarith⟩
  have hx' : |x'.val - x0.val| ≤ 3 * v := by
    change |x0.val - ξ - x0.val| ≤ _
    rw [sub_sub_cancel_left, abs_neg]; exact hξ
  have hrx : Real.exp (-x'.val) = r * Real.exp ξ := by
    rw [hr, ← Real.exp_add]; congr 1; change -(x0.val - ξ) = _; ring
  -- readings of the disk jet at the two points
  have hw' (j : Fin 6) : w.f j (-r + (t'.val - t.val), h) =
      values (J.val j) (t', ((θ + h : ℝ) : AddCircle (2 * Real.pi))) := by
    change values (filledNeumannReflectedCoordinates hα J hB j)
      (t.val + r + (-r + (t'.val - t.val)), ((θ + h : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [show t.val + r + (-r + (t'.val - t.val)) = t'.val by ring]
    exact filledNeumannReflectedCoordinates_restrict hα J hB j t' _
  have hw0 (j : Fin 6) : w.f j (-r, 0) = values (J.val j) (t, (θ : AddCircle (2 * Real.pi))) := by
    change values (filledNeumannReflectedCoordinates hα J hB j)
      (t.val + r + -r, ((θ + 0 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [add_neg_cancel_right, add_zero]
    exact filledNeumannReflectedCoordinates_restrict hα J hB j t _
  have hA := polarSecond_coordinates w ha hα1 x' (Real.pi + η)
  have hZ := polarSecond_coordinates w ha hα1 x0 Real.pi
  dsimp only at hA hZ
  rw [hrx, hz1, hz2, hw', hw', hw'] at hA
  rw [← hr, Real.cos_pi, Real.sin_pi, show ((r * -1, r * 0) : ℝ × ℝ) = (-r, 0) by ext <;> simp,
    hw0, hw0, hw0] at hZ
  -- sizes of the log-polar derivatives
  have hbd (x : Ici a) (hx : l ≤ x.val) (φ : ℝ) (j : Fin 6) (hj : j ≠ 0) :
      |values (U.val j) (x, (φ : AddCircle (2 * Real.pi)))| ≤ M := by
    have h := hM x hx φ
    have hcase : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · exact (abs_first_le_filledUnitC2Size U x φ).1.trans h
    · exact (abs_first_le_filledUnitC2Size U x φ).2.trans h
    · exact (abs_second_le_filledUnitC2Size U x φ).1.trans h
    · exact (abs_second_le_filledUnitC2Size U x φ).2.1.trans h
    · exact (abs_second_le_filledUnitC2Size U x φ).2.2.trans h
  have hx'l : l ≤ x'.val := by have := (abs_le.mp hx').1; linarith
  have b' := hbd x' hx'l (Real.pi + η)
  have b0 := hbd x0 (by linarith) Real.pi
  have e := polar_values_near hα hα1 J hB ha x0 t θ hl hM hv hx' hη
  have hsin : |Real.sin (Real.pi + η)| ≤ 3 * v := by
    rw [add_comm, Real.sin_add_pi, abs_neg]; exact Real.abs_sin_le_abs.trans hη
  have hvα : v ≤ v ^ (α : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hv0 (by linarith) α.coe_nonneg hα1
  have hdiff (n : Fin 3) := (abs_polarSecond_sub_le (Real.cos_sq_add_sin_sq (Real.pi + η))
    (b' 1 (by decide)) (b' 2 (by decide)) (b' 3 (by decide)) (b' 4 (by decide)) (b' 5 (by decide))
    (e 1 (by decide)) (e 2 (by decide)) (e 3 (by decide)) (e 4 (by decide)) (e 5 (by decide)) n).trans
      (show _ ≤ 36 * M * v ^ (α : ℝ) by
        have h3 := mul_le_mul_of_nonneg_left (hsin.trans (by linarith : 3 * v ≤ 3 * v ^ (α : ℝ)))
          (by positivity : 0 ≤ 8 * M)
        linarith)
  have hbase (n : Fin 3) := abs_polarSecond_base_le (b0 1 (by decide)) (b0 2 (by decide)) (b0 3 (by decide))
    (b0 4 (by decide)) (b0 5 (by decide)) n
  have fin (n : Fin 3) {y' y : ℝ} (hy' : polarSecond (Real.cos (Real.pi + η)) (Real.sin (Real.pi + η))
      (values (U.val 1) (x', ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi))))
      (values (U.val 2) (x', ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi))))
      (values (U.val 3) (x', ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi))))
      (values (U.val 4) (x', ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi))))
      (values (U.val 5) (x', ((Real.pi + η : ℝ) : AddCircle (2 * Real.pi)))) n = (r * Real.exp ξ) ^ 2 * y')
      (hy : polarSecond (-1) 0
      (values (U.val 1) (x0, (Real.pi : AddCircle (2 * Real.pi))))
      (values (U.val 2) (x0, (Real.pi : AddCircle (2 * Real.pi))))
      (values (U.val 3) (x0, (Real.pi : AddCircle (2 * Real.pi))))
      (values (U.val 4) (x0, (Real.pi : AddCircle (2 * Real.pi))))
      (values (U.val 5) (x0, (Real.pi : AddCircle (2 * Real.pi)))) n = r ^ 2 * y) :
      r ^ 2 * |y| ≤ 2 * M ∧ r ^ 2 * |y' - y| ≤ 132 * M * v ^ (α : ℝ) := by
    refine ⟨?_, scaled_difference_arithmetic hv0 hv hvα hM0 hξ hy'.symm hy.symm (hdiff n) (hbase n)⟩
    have := hbase n
    rwa [hy, abs_mul, abs_of_nonneg (sq_nonneg r)] at this
  rcases hi with rfl | rfl | rfl
  · exact fin 0 (congrFun hA 0) (congrFun hZ 0)
  · exact fin 1 (congrFun hA 1) (congrFun hZ 1)
  · exact fin 2 (congrFun hA 2) (congrFun hZ 2)

include hB in
/-- Sup and Hölder bounds of the second derivatives of `J` on a set `D`, from unit bounds in log-polar
coordinates around `(t + e^{-x₀}, θ)` for all `(t, θ) ∈ D`. -/
theorem second_derivatives_on_set (x0 : Ici a) {l M : ℝ} (hal : a ≤ l) (hl : l + 2 ≤ x0.val)
    (D : Set (FilledCylinder b)) (hM0 : 0 ≤ M)
    (hM : ∀ (t : Ici b) (θ : ℝ), (t, (θ : AddCircle (2 * Real.pi))) ∈ D → ∀ x : Ici a, l ≤ x.val → ∀ φ : ℝ,
      filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-x0.val)) θ a).jet ha hα1) x φ ≤ M)
    (i : Fin 6) (hi : i = 3 ∨ i = 4 ∨ i = 5) :
    (∀ p ∈ D, |values (J.val i) p| ≤ 2 * M * Real.exp (3 * x0.val)) ∧
    ∀ p ∈ D, ∀ q ∈ D, |values (J.val i) p - values (J.val i) q| ≤
      132 * M * Real.exp (3 * x0.val) * dist p q ^ (α : ℝ) := by
  set r := Real.exp (-x0.val) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE : Real.exp (3 * x0.val) * r ^ 3 = 1 := by
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hE0 := Real.exp_pos (3 * x0.val)
  have cancel {y B : ℝ} (h : r ^ 3 * y ≤ B) : y ≤ B * Real.exp (3 * x0.val) := by
    calc y = Real.exp (3 * x0.val) * (r ^ 3 * y) := by rw [← mul_assoc, hE, one_mul]
      _ ≤ Real.exp (3 * x0.val) * B := mul_le_mul_of_nonneg_left h hE0.le
      _ = _ := mul_comm _ _
  have hsup (p : FilledCylinder b) (hp : p ∈ D) : r ^ 2 * |values (J.val i) p| ≤ 2 * M := by
    obtain ⟨t, ψ⟩ := p
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    exact (second_derivatives_near hα hα1 J hB ha x0 t t θ 0 hal hl (hM t θ hp) (v := 0) (by norm_num)
      (by simp) (by simp) i hi).1
  refine ⟨fun p hp => cancel ?_, fun p hp q hq => ?_⟩
  · have h1 := hsup p hp
    have h2 := abs_nonneg (values (J.val i) p)
    calc r ^ 3 * |values (J.val i) p| = r * (r ^ 2 * |values (J.val i) p|) := by ring
      _ ≤ 1 * (r ^ 2 * |values (J.val i) p|) := mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h1
  · rw [show 132 * M * Real.exp (3 * x0.val) * dist p q ^ (α : ℝ) =
      132 * M * dist p q ^ (α : ℝ) * Real.exp (3 * x0.val) by ring]
    refine cancel ?_
    set δ := dist p q with hδ
    have hδ0 : 0 ≤ δ := dist_nonneg
    have hδα : 0 ≤ δ ^ (α : ℝ) := by positivity
    have hrα : r ≤ r ^ (α : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hr0.le hr1 α.coe_nonneg hα1
    have habs := abs_nonneg (values (J.val i) p - values (J.val i) q)
    rcases le_total (δ / r) (1 / 6) with hv | hv
    · obtain ⟨t', ψ'⟩ := p
      obtain ⟨t, ψ⟩ := q
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
      obtain ⟨h, hh, hhd⟩ := exists_circle_difference_lift ψ' (θ : AddCircle (2 * Real.pi))
      have hψ : ψ' = ((θ + h : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_add, ← hh, sub_add_cancel]
      have hrv : r * (δ / r) = δ := mul_div_cancel₀ _ hr0.ne'
      have h1 : |t'.val - t.val| ≤ r * (δ / r) := by
        rw [hrv, hδ, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have h2 : |h| ≤ r * (δ / r) := by
        rw [hrv, hhd, hδ, Prod.dist_eq]; exact le_max_right _ _
      have h3 := (second_derivatives_near hα hα1 J hB ha x0 t t' θ h hal hl (hM t θ hq) hv h1 h2 i hi).2
      rw [← hψ] at h3
      have h4 : r * (δ / r) ^ (α : ℝ) ≤ δ ^ (α : ℝ) := by
        rw [Real.div_rpow hδ0 hr0.le, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm r]
        exact mul_le_mul_of_nonneg_left hrα hδα
      calc r ^ 3 * |values (J.val i) (t', ψ') - values (J.val i) (t, (θ : AddCircle (2 * Real.pi)))| =
            r * (r ^ 2 * |values (J.val i) (t', ψ') - values (J.val i) (t, (θ : AddCircle (2 * Real.pi)))|) := by
              ring
        _ ≤ r * (132 * M * (δ / r) ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h3 hr0.le
        _ = 132 * M * (r * (δ / r) ^ (α : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    · have h1 : r / 6 ≤ δ := by rw [le_div_iff₀ hr0] at hv; linarith
      have h2 : r / 6 ≤ δ ^ (α : ℝ) := by
        have h3 : r / 6 ≤ (r / 6) ^ (α : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (by positivity) (by linarith) α.coe_nonneg hα1
        exact h3.trans (Real.rpow_le_rpow (by positivity) h1 α.coe_nonneg)
      have h3 : r ^ 2 * |values (J.val i) p - values (J.val i) q| ≤ 4 * M := by
        have h4 := mul_le_mul_of_nonneg_left (abs_sub (values (J.val i) p) (values (J.val i) q)) (sq_nonneg r)
        linarith [hsup p hp, hsup q hq]
      calc r ^ 3 * |values (J.val i) p - values (J.val i) q| =
            r * (r ^ 2 * |values (J.val i) p - values (J.val i) q|) := by ring
        _ ≤ r * (4 * M) := mul_le_mul_of_nonneg_left h3 hr0.le
        _ = 24 * M * (r / 6) := by ring
        _ ≤ 24 * M * δ ^ (α : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg hM0 hδα]

/-- Pointwise and Hölder bounds give the scaled `C^{2,α}` norm at any scale. -/
theorem scaledPatchC2Norm_le_of_bounds (J : FilledC2HolderJet b α) (D : Set (FilledCylinder b)) {h B : ℝ}
    (hh : 0 ≤ h) (hα1 : (α : ℝ) ≤ 1) (hB : 0 ≤ B) (h0 : ∀ p ∈ D, ∀ i, |values (J.val i) p| ≤ B)
    (h1 : ∀ i : Fin 6, i = 3 ∨ i = 4 ∨ i = 5 → ∀ p ∈ D, ∀ q ∈ D,
      |values (J.val i) p - values (J.val i) q| ≤ B * dist p q ^ (α : ℝ)) :
    filledScaledPatchC2Norm h D J ≤ 9 * (max 1 h ^ 3 * B) := by
  set m := max 1 h with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hhm : h ≤ m := le_max_right _ _
  have hV (i : Fin 6) (n : ℕ) (hn : n ≤ 3) : ‖h ^ n • values (sourceRestriction D (J.val i))‖ ≤ m ^ 3 * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh n)]
    exact mul_le_mul ((pow_le_pow_left₀ hh hhm n).trans (pow_le_pow_right₀ hm1 hn))
      ((BoundedContinuousFunction.norm_le hB).mpr fun p => h0 p.val p.property i) (norm_nonneg _)
      (by positivity)
  have hH (i : Fin 6) (hi : i = 3 ∨ i = 4 ∨ i = 5) :
      h ^ 2 * h ^ (α : ℝ) * ‖quotient (sourceRestriction D (J.val i))‖ ≤ m ^ 3 * B := by
    have hhα : h ^ (α : ℝ) ≤ m := (Real.rpow_le_rpow hh hhm α.coe_nonneg).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm1 hα1)
    refine mul_le_mul ?_ (norm_quotient_le_of_holder_bound _ hB fun p q =>
      h1 i hi p.val p.property q.val q.property) (norm_nonneg _) (by positivity)
    calc h ^ 2 * h ^ (α : ℝ) ≤ m ^ 2 * m := by gcongr
      _ = _ := by ring
  unfold filledScaledPatchC2Norm
  dsimp only
  linarith [hV 0 0 (by norm_num), hV 1 1 (by norm_num), hV 2 1 (by norm_num), hV 3 2 (by norm_num),
    hV 4 2 (by norm_num), hV 5 2 (by norm_num), hH 3 (by decide), hH 4 (by decide), hH 5 (by decide)]

end

/-- Assembly on a set `D`: unit sizes `≤ ΛT` around `(t + e^{-x₀}, θ)`, `x₀ = log ρ⁻¹ + 5k + 2`, and first bounds
`≤ T` give the scaled `C^{2,α}` norm. -/
theorem compact_patch_norm_le {b : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (J : FilledC2HolderJet b α) (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) {ρ h Λ T : ℝ} (hρ : 0 < ρ)
    (ha : 0 ≤ Real.log ρ⁻¹) (hh : 0 ≤ h) (hΛ : 1 ≤ Λ) (hT : 0 ≤ T) (k : ℕ) (D : Set (FilledCylinder b))
    (hsize : ∀ (t : Ici b) (θ : ℝ), (t, (θ : AddCircle (2 * Real.pi))) ∈ D →
      ∀ x : Ici (Real.log ρ⁻¹), Real.log ρ⁻¹ + 5 * k ≤ x.val → ∀ φ : ℝ,
      filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2))) θ
        (Real.log ρ⁻¹)).jet ha hα1) x φ ≤ Λ * T)
    (hfirst : ∀ p ∈ D, |values (J.val 0) p| ≤ T ∧ |values (J.val 1) p| ≤ T ∧ |values (J.val 2) p| ≤ T) :
    filledScaledPatchC2Norm h D J ≤
      9 * (132 * Λ * Real.exp 6) * (max 1 h ^ 3 * ((ρ⁻¹) ^ 3 * Real.exp (15 * k) * T)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let x0 : Ici (Real.log ρ⁻¹) := ⟨Real.log ρ⁻¹ + 5 * k + 2, by simp only [mem_Ici]; linarith⟩
  have hΛT : 0 ≤ Λ * T := by positivity
  have hsec := second_derivatives_on_set hα hα1 J hB ha x0 (l := Real.log ρ⁻¹ + 5 * k) (by linarith) le_rfl D
    hΛT hsize
  have hEe : Real.exp (3 * x0.val) = (ρ⁻¹) ^ 3 * Real.exp (15 * k) * Real.exp 6 := by
    have e1 : (ρ⁻¹) ^ 3 = Real.exp (3 * Real.log ρ⁻¹) := by
      rw [show 3 * Real.log ρ⁻¹ = (3 : ℕ) * Real.log ρ⁻¹ by norm_num, Real.exp_nat_mul,
        Real.exp_log (inv_pos.mpr hρ)]
    rw [e1, ← Real.exp_add, ← Real.exp_add]
    congr 1
    change 3 * (Real.log ρ⁻¹ + 5 * (k : ℝ) + 2) = _
    ring
  have hE1 : 1 ≤ Real.exp (3 * x0.val) := Real.one_le_exp (by
    have : Real.log ρ⁻¹ ≤ x0.val := x0.property
    linarith)
  rw [hEe] at hsec hE1
  set E := (ρ⁻¹) ^ 3 * Real.exp (15 * k) * Real.exp 6 with hE
  have hΛTE : 0 ≤ Λ * T * E := mul_nonneg hΛT (by linarith)
  have hTE : T ≤ 132 * (Λ * T) * E := by
    have h1 : T ≤ Λ * T := le_mul_of_one_le_left hT hΛ
    have h2 : Λ * T ≤ Λ * T * E := le_mul_of_one_le_right hΛT hE1
    linarith
  have hbd (p : FilledCylinder b) (hp : p ∈ D) (i : Fin 6) : |values (J.val i) p| ≤ 132 * (Λ * T) * E := by
    by_cases hi : i = 3 ∨ i = 4 ∨ i = 5
    · refine ((hsec i hi).1 p hp).trans ?_
      linarith
    · obtain ⟨f0, f1, f2⟩ := hfirst p hp
      have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcase with rfl | rfl | rfl
      · exact f0.trans hTE
      · exact f1.trans hTE
      · exact f2.trans hTE
  refine (scaledPatchC2Norm_le_of_bounds J D hh hα1 (by linarith) hbd
    (fun i hi => (hsec i hi).2)).trans (le_of_eq ?_)
  rw [hE]; ring

/-- The source hypothesis at height `s ≤ b + 1` follows from the one at the top height. -/
theorem scale_source_monotone_of_le {d s b M ρ T : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (α : ℝ≥0) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hs : filledDoublingA d ≤ s) (hs' : s ≤ b)
    (h : 41472 * (filledDoublingScale d b ^ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T) :
    41472 * (filledDoublingScale d s ^ 2 * (M / (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T := by
  have h1 := (filledDoublingScale_sq_bounds hd0 hd hs hs' hs hs').1
  have h2 : 0 < ρ ^ (α : ℝ) := Real.rpow_pos_of_pos hρ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)).trans h

/-- **The correction of the canonical half-centre lift on the compact part of the sheet.** On the part of
`t ≤ b` at distance `≥ 4ρ` from the half centre the scaled `C^{2,α}` norm of the correction, at any scale `h`,
is at most `Λ max(1, h)³ ρ^{-3} e^{15k} T`, and `Λ` depends only on `α`. `T` bounds the gradient constant at
heights in `[a + 1, b + 2]` and the source, `K` the crude norm, `α^k log (K/T) ≤ 1`. -/
theorem halfCorrection_compact_bound {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L ρ b h : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1),
      t.val ≤ filledDoublingT d + L → 0 < ρ → ρ ≤ 1 → 0 ≤ h → ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ},
      0 < T → T ≤ K →
      (∀ u ∈ Icc (filledDoublingA d + 1) (b + 2),
        4 * holeGlobalNativeStripLogRateConstant α δ L d t.val u ‖f‖ * (1 + |Real.log R|) ^ 2 ≤ T) →
      41472 * (filledDoublingScale d (b + 2) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ /
          (ρ ^ 2 * ρ ^ (α : ℝ)))) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      filledScaledPatchC2Norm h {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ b ∧
          4 * ρ ≤ dist p (t, (θ0 : AddCircle (2 * Real.pi)))}
        (halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) ≤
        Λ * (max 1 h ^ 3 * ((ρ⁻¹) ^ 3 * Real.exp (15 * k) * T)) := by
  obtain ⟨Λ, hΛ, hfar⟩ := halfCorrection_far_schauder hα hα1
  refine ⟨9 * (132 * Λ * Real.exp 6), ?_, ?_⟩
  · nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)]
  intro d δ R L ρ b h hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht hρ hρ1 hh f T K hT hTK hP hS hK k hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha : 0 ≤ Real.log ρ⁻¹ := Real.log_nonneg ((one_le_inv₀ hρ).mpr hρ1)
  have hea : Real.exp (-Real.log ρ⁻¹) = ρ := by
    rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hρ), inv_inv]
  have hr0 := Real.exp_pos (-(Real.log ρ⁻¹ + 5 * k + 2))
  have hrρ : Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) ≤ ρ :=
    (Real.exp_le_exp.mpr (by linarith)).trans hea.le
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)
  refine compact_patch_norm_le hα hα1.le _
    (halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) hρ ha hh hΛ hT.le k _ ?_ ?_
  · intro u θ hp x hx φ
    have hu : filledDoublingA d ≤ u.val := u.property
    have hub : u.val ≤ b := hp.1
    let s : Ici (filledDoublingA d) :=
      ⟨u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)), by simp only [mem_Ici]; linarith⟩
    have hs : s.val + 1 ∈ Icc (filledDoublingA d + 1) (b + 2) := by
      change filledDoublingA d + 1 ≤ u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) + 1 ∧
        u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)) + 1 ≤ b + 2
      constructor <;> linarith
    refine hfar hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht hρ hρ1 ha s θ ?_ f hT hTK (hP _ hs)
      (scale_source_monotone_of_le hd0.le hd α hM0 hρ (by linarith [hs.1]) hs.2 hS) hK k hk x hx φ
    have h1 : dist ((u, (θ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
        (s, (θ : AddCircle (2 * Real.pi))) ≤ ρ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      change |u.val - (u.val + Real.exp (-(Real.log ρ⁻¹ + 5 * k + 2)))| ≤ ρ
      rw [sub_add_cancel_left, abs_neg, abs_of_pos hr0]
      exact hrρ
    have h2 := dist_triangle ((u, (θ : AddCircle (2 * Real.pi))) : FilledCylinder (filledDoublingA d))
      (s, (θ : AddCircle (2 * Real.pi))) (t, (θ0 : AddCircle (2 * Real.pi)))
    rw [hea]
    linarith [hp.2]
  · intro p hp
    have hpb : p.1.val ≤ b := hp.1
    have hpa : filledDoublingA d ≤ p.1.val := p.1.property
    have hb2 := hP (b + 2) ⟨by linarith, le_rfl⟩
    obtain ⟨f0, f1, f2⟩ := halfCorrectionJet_first_bounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 ht f
      (b + 2) p (by linarith)
    exact ⟨f0.trans (value_bound_arithmetic (holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val
      (b + 2) ‖f‖) hR1 (sq_nonneg _) hb2), f1.trans hb2, f2.trans hb2⟩


/-- Choice of the number of excluded strips: `α^k log X ≤ 1` with `e^k ≤ e (1 + log X)^{1/log(1/α)}`. The loss
`e^{mk}` in the estimates is therefore a fixed power, depending only on `α`, of `log (K/T)`. -/
theorem exists_excluded_strips {α X : ℝ} (hα : 0 < α) (hα1 : α < 1) (hX : 1 ≤ X) :
    ∃ k : ℕ, α ^ k * Real.log X ≤ 1 ∧
      Real.exp k ≤ Real.exp 1 * (1 + Real.log X) ^ (1 / Real.log α⁻¹) := by
  have hl : 0 < Real.log α⁻¹ := Real.log_pos ((one_lt_inv₀ hα).mpr hα1)
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hY : 1 ≤ 1 + Real.log X := by linarith
  have hY0 : 0 < 1 + Real.log X := by linarith
  set u := Real.log (1 + Real.log X) / Real.log α⁻¹ with hu
  have hu0 : 0 ≤ u := div_nonneg (Real.log_nonneg hY) hl.le
  refine ⟨⌈u⌉₊, ?_, ?_⟩
  · have h1 : α ^ ⌈u⌉₊ ≤ (1 + Real.log X)⁻¹ := by
      rw [← Real.exp_log (pow_pos hα _), ← Real.exp_log (inv_pos.mpr hY0), Real.log_pow, Real.log_inv]
      refine Real.exp_le_exp.mpr ?_
      have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil u) hl.le
      rw [hu, div_mul_cancel₀ _ hl.ne', ← hu, Real.log_inv] at h2
      linarith
    calc α ^ ⌈u⌉₊ * Real.log X ≤ (1 + Real.log X)⁻¹ * (1 + Real.log X) :=
          mul_le_mul h1 (by linarith) hlX (inv_pos.mpr hY0).le
      _ = 1 := inv_mul_cancel₀ hY0.ne'
  · rw [Real.rpow_def_of_pos hY0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ((Nat.ceil_lt_add_one hu0).le.trans (le_of_eq ?_))
    rw [hu]; ring

end Steklov.Realization.Analytic
