module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.BoundaryKernelFrechetRate
public import SteklovLean.Realization.Finite.BridgeCenteredScaledHolder
public import SteklovLean.Realization.Finite.CriticalBackgroundJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- Every target derivative of order at least two of the actual normalized
background has the critical d log(1/d) gain. -/
theorem critical_background_high_uniform_jets (n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ b : ℝ, ∀ x : ℝ × ℝ,
      |x.1| ≤ M →
      ‖iteratedFDeriv ℝ (n+2) (fun y : ℝ × ℝ => b/d *
        upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+y.1)) x‖ ≤
          |b| * C*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := upsilon_critical_normalized_derivative_allOrders_source_rate (n+1) hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hd1 b x hx
  change 0 < d at hdpos
  let U : ℝ → ℝ := fun u => upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+u)
  let g : ℝ → ℝ := fun u => b/d*U u
  have hU : ContDiff ℝ ∞ U := by dsimp [U,upsilon]; fun_prop
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hU
  have heq : iteratedDeriv (n+2) g x.1 = b*iteratedDeriv (n+1) (fun u => deriv U u/d+1) x.1 := by
    have he : (fun u : ℝ => deriv U u/d+1) = fun u => 1+deriv U u/d := by funext u; ring
    rw [he,iteratedDeriv_const_add (by omega : 0 < n+1),iteratedDeriv_div_const]
    dsimp [g]
    rw [iteratedDeriv_const_mul_field,show n+2 = (n+1)+1 by omega,iteratedDeriv_succ']
    ring
  have hscalar : |iteratedDeriv (n+2) g x.1| ≤ |b| * C*d*Real.log (1/d) := by
    rw [heq,abs_mul]
    have hh := hd x.1 hx
    calc
      _ ≤ |b| * (C*d*Real.log (1/d)) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = _ := by ring
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hpull := scalarLinearPullback_iteratedFDeriv_bound L isOpen_univ hg.contDiffOn (n+2)
    (x := x) (mem_univ x)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hLn : ‖L‖^(n+2) ≤ 1 := pow_le_one₀ (norm_nonneg L) hL
  change ‖iteratedFDeriv ℝ (n+2) (fun y : ℝ × ℝ => g (L y)) x‖ ≤ _
  calc
    _ ≤ |iteratedDeriv (n+2) g (L x)| * ‖L‖^(n+2) := hpull
    _ ≤ |iteratedDeriv (n+2) g x.1| := mul_le_of_le_one_right (abs_nonneg _) hLn
    _ ≤ _ := hscalar


/-- The actual normalized background has a quadratic scaled Holder
Taylor remainder, with its source-critical d log(1/d) gain. -/
theorem critical_background_scaled_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (b : ℝ) (p : ℝ × ℝ) (T : ℝ), 0 < T →
        (∀ x ∈ Metric.closedBall p T, |x.1| ≤ M) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ T →
          let f := fun y : ℝ × ℝ => b/d*upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+y.1)
          let g := fun x => f x-f p-fderiv ℝ f p (x-p)
          let D := Metric.ball p r
          MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
            |b| * C*d*Real.log (1/d)*r^2 := by
  classical
  have hex (j : Fin (k+1)) := critical_background_high_uniform_jets j.1 M hM
  choose B hB hbound using hex
  let D := 1+∑ j : Fin (k+1), B j
  have hD : 0 < D := by
    have hh : 0 ≤ ∑ j : Fin (k+1), B j := Finset.sum_nonneg (fun j _ => (hB j).le)
    dsimp [D]; linarith
  have hBD (j : Fin (k+1)) : B j ≤ D := by
    have hh : B j ≤ ∑ l : Fin (k+1), B l :=
      Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ j)
    dsimp [D]; linarith
  let K := (k:ℝ)+1+(2:ℝ)^(1-α)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*D,by positivity,?_⟩
  have hall := Filter.eventually_all.mpr hbound
  filter_upwards [hall,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hd1 b p T hT htarget r hr hr1 hrT f g S
  change 0 < d at hdpos
  have hlog : 0 ≤ Real.log (1/d) := Real.log_nonneg (by apply (le_div_iff₀ hdpos).2; linarith)
  have hsf (x : ℝ × ℝ) (_hx : x ∈ Metric.closedBall p T) : ContDiffAt ℝ ∞ f x := by
    dsimp [f,upsilon]
    fun_prop
  have hjet (j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k+2) (x : ℝ × ℝ)
      (hx : x ∈ Metric.closedBall p T) : ‖iteratedFDeriv ℝ j f x‖ ≤ |b| * D*d*Real.log (1/d) := by
    let l : Fin (k+1) := ⟨j-2,by omega⟩
    have he : l.1+2 = j := by dsimp [l]; omega
    have hh := hd l b x (htarget x hx)
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBD l) (abs_nonneg b)) hdpos.le) hlog)
  have hh := centered_remainder_scaled_holder k hα hα1 f p (by positivity : 0 ≤ |b| * D*d*Real.log (1/d)) hT hsf hjet r hr hr1 hrT
  refine ⟨hh.1,?_⟩
  exact hh.2.trans_eq (by dsimp [K]; ring)


/-- The actual waist-weighted normalized background has a quadratic scaled Holder
Taylor remainder, with its source-critical d log(1/d) gain. -/
theorem critical_background_weighted_scaled_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (b τ : ℝ) (p : ℝ × ℝ) (T : ℝ), 0 ≤ τ → 0 < T →
        (∀ x ∈ Metric.closedBall p T, |x.1| ≤ M) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ T →
          let f := fun y : ℝ × ℝ => τ*(b/d*upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+y.1))
          let g := fun x => f x-f p-fderiv ℝ f p (x-p)
          let D := Metric.ball p r
          MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
            τ*|b| * C*d*Real.log (1/d)*r^2 := by
  obtain ⟨C,hC,hbound⟩ := critical_background_scaled_holder k hα hα1 M hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd b τ p T hτ hT htarget r hr hr1 hrT f g D
  have he : f = fun y : ℝ × ℝ => (τ*b)/d*upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+y.1) := by
    funext y
    dsimp [f]
    ring
  have hh := hd (τ*b) p T hT htarget r hr hr1 hrT
  rw [← he] at hh
  refine ⟨hh.1,?_⟩
  simpa only [abs_mul,abs_of_nonneg hτ] using hh.2

end SteklovLean.Realization.Finite.BridgeScale


