module

public import SteklovLean.Realization.Analytic.HalfSheetBoundedEnd
public import SteklovLean.Realization.Analytic.SheetCutGreen
public import SteklovLean.Realization.Analytic.SheetFieldSum
public import SteklovLean.Realization.Analytic.SheetZeroTraces

@[expose] public section

/-! The constructed monopoles and lifts belong to the class of sheet solutions used for uniqueness in lem:sheet. -/

noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_9eae966e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The radius of the holes in the coordinates `(t, θ)`. -/
def flatHoleRadius (d R : ℝ) : ℝ := R / filledDoublingScale d (filledDoublingA d)

theorem image_norm_ge {k a θ0 : ℝ} (hk : 0 < k) (p : ℝ × ℝ) (n : ℤ) :
    k * holeDist a θ0 p ≤ ‖(⟨k * (p.1 - a), k * (p.2 - θ0)⟩ : ℂ) + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I‖ := by
  have h1 := abs_wrap_le_shift (p.2 - θ0) (-n)
  have h2 : wrap (p.2 - θ0) ^ 2 ≤ (p.2 - θ0 + 2 * Real.pi * n) ^ 2 := by
    refine sq_le_sq.mpr (h1.trans (le_of_eq ?_))
    push_cast
    congr 1
    ring
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : holeDist a θ0 p ^ 2 = (p.1 - a) ^ 2 + wrap (p.2 - θ0) ^ 2 := Real.sq_sqrt (by positivity)
  have e1 : ((⟨k * (p.1 - a), k * (p.2 - θ0)⟩ : ℂ) + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I).re = k * (p.1 - a) := by
    simp
  have e2 : ((⟨k * (p.1 - a), k * (p.2 - θ0)⟩ : ℂ) + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I).im =
      k * (p.2 - θ0 + 2 * Real.pi * n) := by
    simp
    ring
  rw [e1, e2, mul_pow, h3]
  have := mul_le_mul_of_nonneg_left h2 (sq_nonneg k)
  nlinarith

theorem outsideHole_of_holeDist {d R θ0 : ℝ} (hk : 0 < filledDoublingScale d (filledDoublingA d)) {p : ℝ × ℝ}
    (h : flatHoleRadius d R < holeDist (filledDoublingA d) θ0 p) : OutsideHole d (filledDoublingA d) θ0 R p := fun n => by
  have h1 := (div_lt_iff₀ hk).mp h
  rw [mul_comm] at h1
  exact h1.trans_le (image_norm_ge hk p n)

theorem abs_wrap_eq_norm (x : ℝ) : |wrap x| = ‖(x : AddCircle (2 * Real.pi))‖ := by
  rw [AddCircle.norm_eq, wrap]
  congr 2
  rw [show (2 * Real.pi)⁻¹ * x = x / (2 * Real.pi) by ring]
  ring

/-- Half centres with angular distances at least `gap` are separated at scale `S₀ ≤ gap/2`. -/
theorem holes_separated {ι : Type*} {a gap S0 : ℝ} {θ : ι → ℝ}
    (hang : ∀ i j, i ≠ j → gap ≤ dist (θ i : AddCircle (2 * Real.pi)) (θ j : AddCircle (2 * Real.pi))) (hS : S0 ≤ gap / 2)
    (i j : ι) (hij : i ≠ j) (p : ℝ × ℝ) (hp : holeDist a (θ i) p ≤ S0) : S0 ≤ holeDist a (θ j) p := by
  have h1 := (abs_wrap_le_holeDist a (θ i) p).trans hp
  refine le_trans ?_ (abs_wrap_le_holeDist a (θ j) p)
  rw [abs_wrap_eq_norm] at h1 ⊢
  have h2 := hang i j hij
  rw [dist_eq_norm] at h2
  have e : (θ i : AddCircle (2 * Real.pi)) - (θ j : AddCircle (2 * Real.pi)) =
      ((p.2 - θ j : ℝ) : AddCircle (2 * Real.pi)) - ((p.2 - θ i : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub]
    abel
  rw [e] at h2
  have := norm_sub_le ((p.2 - θ j : ℝ) : AddCircle (2 * Real.pi)) ((p.2 - θ i : ℝ) : AddCircle (2 * Real.pi))
  linarith

section
variable {ι : Type*} {d δ R S0 : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R)
include hd0 hd

theorem boundaryScale_pos : 0 < filledDoublingScale d (filledDoublingA d) := filledDoublingScale_pos_all hd0.le hd _

/-- A solution with one hole, regular near all other cuts, has traces on them. -/
theorem traces_at_other_cut {c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hR : 0 < R) (hSS : flatHoleRadius d R < S0) (hπ : S0 < Real.pi)
    (hsep : ∀ i j, i ≠ j → ∀ p, holeDist (filledDoublingA d) (c i) p ≤ S0 → S0 ≤ holeDist (filledDoublingA d) (c j) p)
    {u : ℝ × ℝ → ℝ} (hreg : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → flatHoleRadius d R < holeDist (filledDoublingA d) (c i) p →
      RegularAt (filledDoublingA d) u p) :
    ∃ D, HasCutTraces (filledDoublingA d) (c j) (flatHoleRadius d R) S0 u
      (fun z => u (filledDoublingA d + z.1, c j + z.2)) D :=
  ⟨_, hasCutTraces_of_regular (div_pos hR (boundaryScale_pos hd0 hd)) fun z hz => hreg _ (by
    change filledDoublingA d ≤ filledDoublingA d + z.1
    linarith [hz.1]) (hSS.trans_le (hsep j i (Ne.symm hij) _ (by rw [holeDist_flat hπ hz]; exact hz.2.2)))⟩

/-- **The monopoles are sheet solutions.** -/
theorem boundaryMonopole_isSheetSolution (hR1 : R < 1) (c : ι → ℝ) (i : ι) (hSS : flatHoleRadius d R < S0) (hπ : S0 < Real.pi)
    (hsep : ∀ i j, i ≠ j → ∀ p, holeDist (filledDoublingA d) (c i) p ≤ S0 → S0 ≤ holeDist (filledDoublingA d) (c j) p) :
    IsSheetSolution hd0.le hd c (flatHoleRadius d R) S0 (filledDoublingA d + 13)
      (boundaryMonopole hd0 hd hα hα1 hδ hδ1 (c i) hR hR1) := by
  classical
  have hk := boundaryScale_pos hd0 hd
  have hreg (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) (h : flatHoleRadius d R ≤ holeDist (filledDoublingA d) (c i) p) :
      RegularAt (filledDoublingA d) (boundaryMonopole hd0 hd hα hα1 hδ hδ1 (c i) hR hR1) p :=
    logPoleHomogeneousField_regularAt hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) rfl (c i) hR hR1.le hp fun n => by
      have h1 := (div_le_iff₀ hk).mp h
      rw [mul_comm] at h1
      exact h1.trans (image_norm_ge hk p n)
  have hhom := boundaryMonopole_homogeneous hd0 hd hα hα1 hδ hδ1 (c i) hR hR1
  refine ⟨⟨fun p hp h => hreg p hp (h i).le, fun _ _ _ => continuousWithinAt_const, fun p hp h => ?_, fun θ h => ?_,
    logPoleHomogeneousField_periodic hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (c i) hR hR1.le, ?_⟩, fun ε hε => ?_, fun j => ?_⟩
  · exact mul_eq_zero_of_right _ (hhom.1 p.1 p.2 hp (outsideHole_of_holeDist hk (h i))).2
  · exact (hhom.2 θ (outsideHole_of_holeDist hk (h i))).derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)
  · exact (boundaryMonopole_bound hd0 hd hα hα1 hδ hδ1 (c i) hR hR1).imp fun M h p hp => h p (by linarith)
  · let z := logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (c i) hR hR1.le
    obtain ⟨T, hT⟩ := filledCorrection_radialD_tendsto hd0.le hd hα1.le hδ hδ1.le z.1 z.2 ε hε
    refine ⟨max T (filledDoublingA d + 5), fun p hp => ?_⟩
    have h2 : filledDoublingA d + 5 ≤ p.1 := (le_max_right _ _).trans hp
    have he : (fun t => boundaryMonopole hd0 hd hα hα1 hδ hδ1 (c i) hR hR1 (t, p.2)) =ᶠ[𝓝 p.1]
        fun t => -filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2 (t, p.2) := by
      filter_upwards [lt_mem_nhds (show filledDoublingA d + 4 < p.1 by linarith)] with t ht
      exact (congrArg (fun x => x - _) (logPoleSeed_zero_far hd0.le hd (t, p.2) (le_of_lt ht))).trans (zero_sub _)
    have hr : radialD (filledDoublingA d) (boundaryMonopole hd0 hd hα hα1 hδ hδ1 (c i) hR hR1) p =
        -radialD (filledDoublingA d) (filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2) p := by
      refine ((he.filter_mono nhdsWithin_le_nhds).derivWithin_eq he.self_of_nhds).trans ?_
      exact derivWithin.fun_neg
    rw [hr, abs_neg]
    exact hT p ((le_max_left _ _).trans hp)
  · by_cases hij : i = j
    · subst hij
      exact ⟨_, hasCutTraces_of_regular (div_pos hR hk) fun z hz => hreg _ (by
        change filledDoublingA d ≤ filledDoublingA d + z.1
        linarith [hz.1]) (by rw [holeDist_flat hπ hz]; exact hz.2.1)⟩
    · exact traces_at_other_cut hd0 hd hij hR hSS hπ hsep fun p hp h => hreg p hp h.le

end


end Steklov.Realization.Analytic
