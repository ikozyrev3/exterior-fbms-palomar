module

public import SteklovLean.Realization.Analytic.PoleFlux
public import SteklovLean.Realization.Analytic.PoleTest

@[expose] public section

/-! A field with a unit logarithmic pole on the filled sheet is a multiple of the Green kernel: Green's formula
against the test potentials. -/

noncomputable section
open Filter Set Topology MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder

local instance localInstance_6e0223c7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `u S` are homogeneous fields outside the hole of radius `S` around `(t0, c)`, with a unit pole there, and converge to
`u0` as `S → 0`, uniformly at positive distance from the centre and at bounded height. -/
structure IsPoleFamily {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t0 c : ℝ) (σs : Finset ℝ) (u : ℝ → ℝ × ℝ → ℝ)
    (u0 : ℝ × ℝ → ℝ) : Prop where
  regular : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → S ≤ holeDist t0 c p →
    RegularAt (filledDoublingA d) (u S) p
  equation : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, filledDoublingA d < p.1 → S ≤ holeDist t0 c p →
    filledDoublingNativeGlobalConjugatedJacobi hd0 hd (u S) p = 0
  neumann : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ θ, S ≤ holeDist t0 c (filledDoublingA d, θ) →
    radialD (filledDoublingA d) (u S) (filledDoublingA d, θ) = 0
  periodic : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ t θ, u S (t, θ + 2 * Real.pi) = u S (t, θ)
  bounded : ∃ T, ∀ᶠ S in 𝓝[>] (0 : ℝ), ∃ M, ∀ p : ℝ × ℝ, T ≤ p.1 → |u S p| ≤ M
  pole : ∀ σ ∈ σs, HasUnitPole (filledDoublingA d) t0 c σ u
  limit : ∀ r T ε : ℝ, 0 < r → 0 < ε → ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → p.1 ≤ T →
    r ≤ holeDist t0 c p → |u S p - u0 p| ≤ ε
  limit_periodic : ∀ t θ, u0 (t, θ + 2 * Real.pi) = u0 (t, θ)
  limit_cont : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → 0 < holeDist t0 c p →
    ContinuousWithinAt u0 {q | filledDoublingA d ≤ q.1} p

theorem sheetWeight_eq_omega {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (p : ℝ × ℝ) :
    sheetWeight d p.1 = (filledDoublingArticleOmega d p ^ 2)⁻¹ := by
  rw [filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd, sheetWeight, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
/-- **Duality.** The limit of the family is `(number of sides) π Ω(p) / Ω(t0) · K(t0, p)`, where `k` is the representative of
the Green kernel `K(t0, ·)` that is continuous off the pole; the two agree off the height of the pole. -/
theorem IsPoleFamily.eq_green {d : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} {t0 c S00 : ℝ} {σs : Finset ℝ}
    {u : ℝ → ℝ × ℝ → ℝ} {u0 : ℝ × ℝ → ℝ} (hu : IsPoleFamily hd0.le hd t0 c σs u u0) (ht0 : filledDoublingA d ≤ t0)
    (hσ : IsHoleSides (filledDoublingA d) t0 S00 σs) (hS00 : 0 < S00)
    {k : ℝ × ℝ → ℝ} (hK : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → 0 < holeDist t0 c p →
      ContinuousWithinAt k {q | filledDoublingA d ≤ q.1} p)
    (hkper : ∀ t θ, k (t, θ + 2 * Real.pi) = k (t, θ))
    (hkK : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → p.1 ≠ t0 →
      filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) t0 p.1 (c : AddCircle (2 * Real.pi)) p.2 = k p)
    (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) (hpc : 0 < holeDist t0 c p) :
    u0 p = σs.card * Real.pi * (filledDoublingArticleOmega d (t0, c))⁻¹ * (filledDoublingArticleOmega d p * k p) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set a := filledDoublingA d with ha
  set Ω := filledDoublingArticleOmega d with hΩ
  have hΩp (y : ℝ × ℝ) : 0 < Ω y := filledDoublingArticleOmega_pos hd0.le hd y
  have hΩc : Continuous Ω := (contDiff_filledDoublingArticleOmega hd0.le hd).continuous
  let N : ℝ := σs.card * Real.pi * (Ω (t0, c))⁻¹
  let h : ℝ × ℝ → ℝ := fun y => u0 y - N * (Ω y * k y)
  suffices hh : h p = 0 from sub_eq_zero.mp hh
  have hhper (t : ℝ) : Function.Periodic (fun θ => h (t, θ)) (2 * Real.pi) := fun θ => by
    simp only [h, hΩ]
    rw [hu.limit_periodic, hkper, filledDoublingArticleOmega_angle_independent hd0.le hd t (θ + 2 * Real.pi) θ]
  wlog hθ : p.2 ∈ Icc 0 (2 * Real.pi) generalizing p
  · let n := ⌊p.2 / (2 * Real.pi)⌋
    have e1 := (hhper p.1).int_mul (-n) p.2
    have hm : p.2 / (2 * Real.pi) * (2 * Real.pi) = p.2 := by field_simp
    have h' := this (p.1, p.2 + ((-n : ℤ) : ℝ) * (2 * Real.pi)) (by rw [holeDist_shift]; exact hpc) hp (by
      have h1 := Int.floor_le (p.2 / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (p.2 / (2 * Real.pi))
      push_cast
      constructor
      · nlinarith
      · nlinarith)
    exact e1.symm.trans h'
  by_contra hne
  have hhc (y : ℝ × ℝ) (hy : a ≤ y.1) (hyc : 0 < holeDist t0 c y) : ContinuousWithinAt h {q | a ≤ q.1} y :=
    (hu.limit_cont y hy hyc).sub (continuousWithinAt_const.mul (hΩc.continuousWithinAt.mul (hK y hy hyc)))
  -- a ball where `h` keeps its sign
  let r := holeDist t0 c p / 2
  have hr : 0 < r := by positivity
  have hrp : r < holeDist t0 c p := by simp only [r]; linarith
  have hpos : ∀ᶠ q in 𝓝 p, (a ≤ q.1 → 0 < h p * h q) ∧ r < holeDist t0 c q := by
    refine Eventually.and ?_ ((continuous_holeDist t0 c).continuousAt.eventually (lt_mem_nhds hrp))
    have h1 := (continuousWithinAt_const (b := h p)).mul (hhc p hp hpc) |>.eventually (lt_mem_nhds (mul_self_pos.mpr hne))
    exact eventually_nhdsWithin_iff.mp h1
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hpos
  obtain ⟨P, v, hPc, hP0, hPp, hPs', hPfar, hv, hvK⟩ := exists_test_potential hd0 hd hp hη
  change 0 < P (sheetJetPoint a p) at hPp
  change ∀ y : ℝ × ℝ, a ≤ y.1 → P (sheetJetPoint a y) ≠ 0 → _ at hPs'
  change ∀ y : ℝ × ℝ, p.1 + 8 ≤ y.1 → P (sheetJetPoint a y) = 0 at hPfar
  have hPs (y : ℝ × ℝ) (hy : a ≤ y.1) (hne' : P (sheetJetPoint a y) ≠ 0) : 0 < h p * h y ∧ r < holeDist t0 c y := by
    obtain ⟨n, h1, h2⟩ := hPs' y hy hne'
    have hb := hball (y := (y.1, y.2 + n * (2 * Real.pi))) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt h1 h2)
    have e3 : h (y.1, y.2 + n * (2 * Real.pi)) = h y := (hhper y.1).int_mul n y.2
    refine ⟨?_, ?_⟩
    · have := hb.1 hy
      rwa [e3] at this
    · have := hb.2
      rwa [holeDist_shift] at this
  let g0 : ℝ × ℝ → ℝ := fun y => (filledDoublingScale d y.1) ^ 2 * P (sheetJetPoint a y)
  let g : ℝ × ℝ → ℝ := {y : ℝ × ℝ | a ≤ y.1}.indicator g0
  have hgg (y : ℝ × ℝ) (hy : a ≤ y.1) : g y = g0 y := indicator_of_mem (s := {y : ℝ × ℝ | a ≤ y.1}) hy g0
  have hkc : Continuous (filledDoublingScale d) := by
    unfold filledDoublingScale
    fun_prop
  have hg0c : Continuous g0 := ((hkc.comp continuous_fst).pow 2).mul (hPc.comp (continuous_sheetJetPoint a))
  have hgc (y : ℝ × ℝ) (hy : a ≤ y.1) : ContinuousWithinAt g {q | a ≤ q.1} y := hg0c.continuousWithinAt.congr hgg (hgg y hy)
  have hghole (y : ℝ × ℝ) (hy' : holeDist t0 c y ≤ r) : g y = 0 := by
    by_cases hy : a ≤ y.1
    · by_contra hgy
      rw [hgg y hy] at hgy
      exact absurd (hPs y hy (right_ne_zero_of_mul hgy)).2 (not_lt.mpr hy')
    · exact indicator_of_notMem (s := {y : ℝ × ℝ | a ≤ y.1}) hy g0
  obtain ⟨Tu, hTu⟩ := hu.bounded
  obtain ⟨Tv, Mv, hMv⟩ : ∃ T M : ℝ, ∀ y : ℝ × ℝ, T ≤ y.1 → |v y| ≤ M :=
    ⟨a, hv.field.bounded⟩
  let S0 := min (min S00 r) 1
  have hS0 : 0 < S0 := lt_min (lt_min hS00 hr) one_pos
  have hS0r : S0 ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hS01 : S0 ≤ 1 := min_le_right _ _
  have hσ0 : IsHoleSides a t0 S0 σs := hσ.mono ((min_le_left _ _).trans (min_le_left _ _))
  let T := max (max Tu Tv) (max (p.1 + 13) (t0 + 1))
  have hT1 : Tu ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT2 : Tv ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT3 : p.1 + 13 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT4 : t0 + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have haT : a < T := by linarith
  have hgfar (y : ℝ × ℝ) (hy : T ≤ y.1) : g y = 0 := by
    rw [hgg y (by linarith)]
    simp only [g0, hPfar y (by linarith), mul_zero]
  let ρ := sheetWeight d
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun t => (sheetWeight_hasDerivAt hd0.le hd t).continuousAt
  have hcontOn {w : ℝ × ℝ → ℝ} (hw : ∀ y : ℝ × ℝ, a ≤ y.1 → r / 2 < holeDist t0 c y → ContinuousWithinAt w {q | a ≤ q.1} y) :
      ContinuousOn (fun y : ℝ × ℝ => ρ y.1 * (w y * g y)) {y | a ≤ y.1} := by
    intro y hy
    by_cases hh : r / 2 < holeDist t0 c y
    · exact (hρc.comp continuous_fst).continuousWithinAt.mul ((hw y hy hh).mul (hgc y hy))
    · have hev : ∀ᶠ x in 𝓝 y, g x = 0 :=
        ((continuous_holeDist t0 c).continuousAt.eventually (gt_mem_nhds ((not_lt.mp hh).trans_lt (by linarith)))).mono
          fun x hx => hghole x (le_of_lt hx)
      exact (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hev.mono fun x hx => by simp [hx])) (by simp [hev.self_of_nhds])
  let B : Set (ℝ × ℝ) := Ioc a T ×ˢ Ioc 0 (2 * Real.pi)
  have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
  have hbox {w : ℝ × ℝ → ℝ} (hw : ∀ y : ℝ × ℝ, a ≤ y.1 → r / 2 < holeDist t0 c y → ContinuousWithinAt w {q | a ≤ q.1} y) :=
    box_integral (T := T) (L := 2 * Real.pi) haT.le (by positivity) (hcontOn hw)
  have hu0c : ∀ y : ℝ × ℝ, a ≤ y.1 → r / 2 < holeDist t0 c y → ContinuousWithinAt u0 {q | a ≤ q.1} y :=
    fun y hy hy' => hu.limit_cont y hy ((by positivity : (0 : ℝ) < r / 2).trans hy')
  have hsmall (e : ℝ) (he : 0 < e) : ∀ᶠ S in 𝓝[>] (0 : ℝ), S < e := by
    filter_upwards [Ioo_mem_nhdsGT he] with S h using h.2
  -- Green's formula for each radius
  have hgreen : ∀ᶠ S in 𝓝[>] (0 : ℝ), ∑ σ ∈ σs, sideCircleFlux ρ a t0 c σ S (u S) v + ∫ y in B, ρ y.1 * (u S y * g y) = 0 := by
    filter_upwards [hu.regular, hu.equation, hu.neumann, hu.periodic, hTu, self_mem_nhdsWithin, hsmall S0 hS0,
      hsmall (r / 2) (by positivity)] with S h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨Mu, hMu⟩ := h5
    have hS : 0 < S := h6
    have hm := mixed_green_cuts (ι := Unit) (T1 := T) hd0.le hd (by linarith) (τ := fun _ => t0) (c := fun _ => c) (S := fun _ => S)
      (S0 := fun _ => S0) (σs := fun _ => σs) (fun _ => hσ0) (fun _ => by linarith) (fun _ => hS) (fun _ => h7)
      (fun _ => by linarith) (fun i j hij => absurd (Subsingleton.elim i j) hij) (u := u S) (v := v) (g := g)
      (fun y hy ho => ⟨h1 y hy (ho ()), hv.regular hy, hgc y hy⟩)
      (fun y hy ho => ⟨h2 y hy (ho ()), (hv.field.equation y hy fun j => j.elim).trans (hgg y hy.le).symm⟩)
      (fun θ ho => ⟨h3 θ (ho ()), hv.field.neumann θ fun j => j.elim⟩) h4 hv.field.periodic
      (fun y hy => hMu y (hT1.trans hy)) (fun y hy => hMv y (hT2.trans hy)) hv.decay hgfar
      (fun y ⟨_, hy⟩ => hghole y (hy.trans hS0r))
    rw [Fintype.sum_unique] at hm
    rw [← (hbox fun y hy hy' => (h1 y hy (by linarith)).value).2]
    exact hm
  -- the limits
  have hflux : Tendsto (fun S => ∑ σ ∈ σs, sideCircleFlux ρ a t0 c σ S (u S) v) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ σ ∈ σs, -(Real.pi * (ρ t0 * v (t0, c))))) := by
    refine tendsto_finset_sum _ fun σ hj => ?_
    have hs1 := hσ.mem_eq hj
    have hpt {S : ℝ} (h1 : 0 < S) (h2 : S < S0) {φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
        a ≤ (sidePoint t0 c σ (arcPoint S φ)).1 ∧ holeDist t0 c (sidePoint t0 c σ (arcPoint S φ)) = S := by
      have hz : arcPoint S φ ∈ halfAnnulus S S0 := ⟨mul_nonneg h1.le (Real.cos_nonneg_of_mem_Icc hφ),
        (arcPoint_radius h1.le φ).ge, (arcPoint_radius h1.le φ).le.trans h2.le⟩
      have h3 := hσ0.point (c := c) (by linarith) hj hz
      rwa [arcPoint_radius h1.le] at h3
    have hR0 : RegularAt a v (t0, c) := hv.regular ht0
    have hnear (Q : ℝ × ℝ → Prop) (hQ : ∀ᶠ y in 𝓝[{q | a ≤ q.1}] (t0, c), Q y) :
        ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), Q (sidePoint t0 c σ (arcPoint S φ)) := by
      obtain ⟨e, he, hQe⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hQ)
      filter_upwards [self_mem_nhdsWithin, hsmall S0 hS0, hsmall e he] with S h1 h2 h3 φ hφ
      have h1' : 0 < S := h1
      refine hQe ?_ (hpt h1 h2 hφ).1
      have e1 : |σ| = 1 := by rcases hs1 with rfl | rfl <;> simp
      have b1 : |S * Real.cos φ| ≤ S := by
        rw [abs_mul, abs_of_pos h1']
        exact mul_le_of_le_one_right h1'.le (Real.abs_cos_le_one φ)
      have b2 : |S * Real.sin φ| ≤ S := by
        rw [abs_mul, abs_of_pos h1']
        exact mul_le_of_le_one_right h1'.le (Real.abs_sin_le_one φ)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      change max |t0 + σ * (S * Real.cos φ) - t0| |c + S * Real.sin φ - c| < e
      rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, e1, one_mul]
      exact (max_le b1 b2).trans_lt h3
    refine sideCircleFlux_pole_tendsto (M := (|radialD a v (t0, c)| + 1) + (|angularD v (t0, c)| + 1)) hρc hs1 ?_ (hu.pole σ hj) ?_ ?_
    · filter_upwards [hu.regular, self_mem_nhdsWithin, hsmall S0 hS0] with S h1 h2 h3 φ hφ
      have h4 := hpt h2 h3 hφ
      exact ⟨h4.1, h1 _ h4.1 h4.2.ge, hv.regular h4.1⟩
    · intro ε hε
      refine hnear (fun y => |v y - v (t0, c)| ≤ ε) ?_
      exact (Metric.tendsto_nhds.mp hR0.value ε hε).mono fun y hy => le_of_lt (by simpa [Real.dist_eq] using hy)
    · have q1 := hnear (fun y => |radialD a v y| ≤ |radialD a v (t0, c)| + 1)
        ((hR0.radial.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun y hy => le_of_lt hy)
      have q2 := hnear (fun y => |angularD v y| ≤ |angularD v (t0, c)| + 1)
        ((hR0.angular.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun y hy => le_of_lt hy)
      filter_upwards [q1, q2, self_mem_nhdsWithin] with S b1 b2 h1 φ hφ
      have h1' : 0 < S := h1
      have e1 : |σ| = 1 := by rcases hs1 with rfl | rfl <;> simp
      have c1 := b1 φ hφ
      have c2 := b2 φ hφ
      unfold sideRadial
      rw [arcPoint_radius h1'.le, abs_div, abs_of_pos h1', div_le_iff₀ h1']
      have d1 : |σ * (arcPoint S φ).1 * radialD a v (sidePoint t0 c σ (arcPoint S φ))| ≤ S * (|radialD a v (t0, c)| + 1) := by
        rw [abs_mul, abs_mul, e1, one_mul]
        refine mul_le_mul ?_ c1 (abs_nonneg _) h1'.le
        change |S * Real.cos φ| ≤ S
        rw [abs_mul, abs_of_pos h1']
        exact mul_le_of_le_one_right h1'.le (Real.abs_cos_le_one φ)
      have d2 : |(arcPoint S φ).2 * angularD v (sidePoint t0 c σ (arcPoint S φ))| ≤ S * (|angularD v (t0, c)| + 1) := by
        rw [abs_mul]
        refine mul_le_mul ?_ c2 (abs_nonneg _) h1'.le
        change |S * Real.sin φ| ≤ S
        rw [abs_mul, abs_of_pos h1']
        exact mul_le_of_le_one_right h1'.le (Real.abs_sin_le_one φ)
      refine (abs_add_le _ _).trans ((add_le_add d1 d2).trans (le_of_eq ?_))
      ring
  have hvol : Tendsto (fun S => ∫ y in B, ρ y.1 * (u S y * g y)) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in B, ρ y.1 * (u0 y * g y))) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a T ×ˢ Icc 0 (2 * Real.pi))).exists_bound_of_continuousOn
      (((hρc.comp continuous_fst).mul hg0c).continuousOn)
    have hvB : volume B < ⊤ := (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a T ×ˢ Icc 0 (2 * Real.pi))).measure_lt_top
    rw [Metric.tendsto_nhds]
    intro e he
    let V := (|Mg| + 1) * (volume.real B + 1)
    have hV : 0 < V := by positivity
    filter_upwards [hu.regular, hu.limit r T (e / (2 * V)) hr (by positivity), hsmall (r / 2) (by positivity)] with S h1 h2 h3
    have hi1 := (hbox fun y hy hy' => (h1 y hy (by linarith)).value).1
    have hi2 := (hbox hu0c).1
    rw [Real.dist_eq, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    have hb := norm_setIntegral_le_of_norm_le_const (C := e / (2 * V) * (|Mg| + 1)) hvB
      (f := fun y : ℝ × ℝ => ρ y.1 * (u S y * g y) - ρ y.1 * (u0 y * g y)) fun y hy => by
        have hya : a ≤ y.1 := hy.1.1.le
        by_cases hy' : holeDist t0 c y ≤ r
        · simp only [hghole y hy', mul_zero, sub_self, norm_zero]
          positivity
        · have b1 := h2 y hya hy.1.2 (not_le.mp hy').le
          have b2 := hMg y ⟨Ioc_subset_Icc_self hy.1, Ioc_subset_Icc_self hy.2⟩
          have e1 : ρ y.1 * (u S y * g y) - ρ y.1 * (u0 y * g y) = (u S y - u0 y) * (ρ y.1 * g0 y) := by
            rw [hgg y hya]
            ring
          rw [e1, norm_mul]
          exact mul_le_mul b1 (b2.trans ((le_abs_self _).trans (by linarith))) (norm_nonneg _) (by positivity)
    refine hb.trans_lt ?_
    have e2 : e / (2 * V) * (|Mg| + 1) * volume.real B ≤ e / (2 * V) * V := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    have e3 : e / (2 * V) * V = e / 2 := by field_simp
    linarith
  have hlim := tendsto_nhds_unique ((hflux.add hvol).congr' (hgreen.mono fun S hS => hS)) tendsto_const_nhds
  -- the value of the test potential at the centre
  have hv0 : v (t0, c) = Ω (t0, c) * ∫ y in B, k y * (filledNativeToCylinderFactor d y.1 * P (sheetJetPoint a y)) := by
    refine (hvK (t0, c) ht0 T (by linarith)).trans (congrArg (Ω (t0, c) * ·) (setIntegral_congr_ae hB ?_))
    have hnull : volume ({t0} ×ˢ univ : Set (ℝ × ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyB
    exact congrArg (· * _) (hkK y hyB.1.1.le fun h' => hy ⟨h', mem_univ _⟩)
  have hNk : ∫ y in B, ρ y.1 * (N * (Ω y * k y) * g y) = σs.card * (Real.pi * (ρ t0 * v (t0, c))) := by
    have e1 : ∀ y ∈ B, ρ y.1 * (N * (Ω y * k y) * g y) = N * (k y * (filledNativeToCylinderFactor d y.1 * P (sheetJetPoint a y))) := by
      intro y hy
      have h1 : ρ y.1 = (Ω y ^ 2)⁻¹ := sheetWeight_eq_omega hd0.le hd y
      have h2 : filledNativeToCylinderFactor d y.1 = (filledDoublingScale d y.1) ^ 2 / Ω y :=
        filledNativeToCylinderFactor_eq hd0.le hd y.1 y.2
      have h3 := (hΩp y).ne'
      rw [h1, h2, hgg y hy.1.1.le]
      simp only [g0]
      field_simp
    rw [setIntegral_congr_fun hB e1, integral_const_mul, hv0]
    have h1 : ρ t0 = (Ω (t0, c) ^ 2)⁻¹ := sheetWeight_eq_omega hd0.le hd (t0, c)
    have h3 := (hΩp (t0, c)).ne'
    rw [h1]
    simp only [N]
    field_simp
  have hkc' : ∀ y : ℝ × ℝ, a ≤ y.1 → r / 2 < holeDist t0 c y →
      ContinuousWithinAt (fun y => N * (Ω y * k y)) {q | a ≤ q.1} y := fun y hy hy' =>
    continuousWithinAt_const.mul (hΩc.continuousWithinAt.mul (hK y hy ((by positivity : (0 : ℝ) < r / 2).trans hy')))
  have hzero : ∫ y in B, h p * (ρ y.1 * (h y * g y)) = 0 := by
    have e1 : (fun y : ℝ × ℝ => ρ y.1 * (h y * g y)) =
        fun y => ρ y.1 * (u0 y * g y) - ρ y.1 * (N * (Ω y * k y) * g y) := by
      funext y
      simp only [h]
      ring
    rw [integral_const_mul, e1, integral_sub (hbox hu0c).1 (hbox hkc').1, hNk]
    rw [Finset.sum_const, nsmul_eq_mul] at hlim
    refine mul_eq_zero_of_right _ ?_
    linarith
  have hfin := eq_zero_of_box_integral_zero haT (h := fun y => h p * (ρ y.1 * (h y * g y)))
    (continuousOn_const.mul (hcontOn fun y hy hy' => hhc y hy ((by positivity : (0 : ℝ) < r / 2).trans hy')))
    (fun y hy => by
      by_cases hPy : P (sheetJetPoint a y) = 0
      · have : g y = 0 := by
          rw [hgg y hy]
          simp only [g0, hPy, mul_zero]
        simp [this]
      · have h1 := (hPs y hy hPy).1
        have h2 : 0 ≤ g y := by
          rw [hgg y hy]
          exact mul_nonneg (sq_nonneg _) (hP0 _)
        have e : h p * (ρ y.1 * (h y * g y)) = ρ y.1 * (h p * h y * g y) := by ring
        rw [e]
        exact mul_nonneg (sheetWeight_pos d y.1).le (mul_nonneg h1.le h2)) hzero (p := p) ⟨⟨hp, by linarith⟩, hθ⟩
  have hgp : 0 < g p := by
    rw [hgg p hp]
    exact mul_pos (pow_pos (filledDoublingScale_pos_all hd0.le hd _) 2) hPp
  have e : h p * (ρ p.1 * (h p * g p)) = ρ p.1 * (h p * h p * g p) := by ring
  rw [e] at hfin
  exact (mul_pos (sheetWeight_pos d p.1) (mul_pos (mul_self_pos.mpr hne) hgp)).ne' hfin

end Steklov.Realization.Analytic
