module

public import SteklovLean.Realization.Finite.HyperbolicDecayJets

@[expose] public section

noncomputable section
open Set
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite

/-- All derivatives of the actual zero-mode Jacobi field are uniformly
bounded on the complete finite-doubling annulus window.  The point is that
`criticality (c(d)) = d`, while the only growing affine factor is multiplied
by `d`; the source window `10*log(1/d)` therefore costs only a fixed bound. -/
theorem finiteDoublingUpsilon_iteratedDeriv_window_bound_through_last_patch (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∀ x : ℝ, 0 ≤ x → x ≤ 10 * Real.log (1 / d) + 3 →
        |iteratedDeriv n (upsilon (realizationCriticalParameter d))
          (Real.artanh (realizationCriticalParameter d) + x)| ≤ C := by
  classical
  have hWexists (m : ℕ) : ∃ W : ℝ, 0 < W ∧ ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv m radialW t| ≤ W := by
    cases m with
    | zero =>
        exact ⟨1, by norm_num, fun t _ => radialW_abs_le_one t⟩
    | succ m =>
        obtain ⟨W, hW, hbound⟩ := radialW_iteratedDeriv_succ_exp_bound m
        refine ⟨W, hW, ?_⟩
        intro t ht
        have hexp : Real.exp (-2 * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        exact (hbound t).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hW.le)
  choose W hWpos hWbound using hWexists
  have hWsum_nonneg : 0 ≤ ∑ m ∈ Finset.range (n + 1), W m :=
    Finset.sum_nonneg (fun m hm => (hWpos m).le)
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * 13 * (∑ m ∈ Finset.range (n + 1), W m), ?_, ?_⟩
  · have hterms : ∀ i ∈ Finset.range (n + 1),
        0 ≤ (n.choose i : ℝ) * 13 * (∑ m ∈ Finset.range (n + 1), W m) := by
      intro i hi
      positivity
    have hs := Finset.sum_nonneg hterms
    linarith
  intro d hd0 hdhalf x hx0 hxwindow
  let c := realizationCriticalParameter d
  let t₀ := Real.artanh c
  have hc := realizationCriticalParameter_mem_Ioo ⟨hd0, by linarith⟩
  have hcpos : 0 < c := hc.1
  have hcupper : c ≤ 1 := hc.2.le
  have hcrit : criticality c = d :=
    realizationCriticalParameter_criticality (by linarith : d ≤ 1)
  have hlog : d * Real.log (1 / d) ≤ 1 - d := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / d)
    have hm := mul_le_mul_of_nonneg_left h hd0.le
    have he : d * (1 / d - 1) = 1 - d := by field_simp
    linarith
  have hdx : d * x ≤ 11 := by
    calc
      d * x ≤ d * (10 * Real.log (1 / d) + 3) :=
        mul_le_mul_of_nonneg_left hxwindow hd0.le
      _ = 10 * (d * Real.log (1 / d)) + 3*d := by ring
      _ ≤ 10 * (1 - d) + 3*d := by nlinarith
      _ ≤ 11 := by nlinarith
  have ht₀ : 0 ≤ t₀ := Real.artanh_nonneg hcpos.le
  have ht : 0 ≤ t₀ + x := by dsimp [t₀]; linarith
  let affine : ℝ → ℝ := fun t => 2 * c - d * (t - t₀)
  have hfun : upsilon c = fun t => d + affine t * radialW t := by
    funext t
    rw [upsilon, hcrit]
  have hderivAffine : deriv affine = fun _ : ℝ => -d := by
    funext t
    have h := (((hasDerivAt_id t).sub_const t₀).const_mul (-d)).add_const (2 * c)
    have hEq : (fun s : ℝ => 2 * c - d * (s - t₀)) =
        fun s => (-d) * (s - t₀) + 2 * c := by
      funext s
      ring
    rw [show affine = fun s : ℝ => 2 * c - d * (s - t₀) from rfl, hEq]
    simpa using h.deriv
  have hAffine : |affine (t₀ + x)| ≤ 13 := by
    have harg : (t₀ + x) - t₀ = x := by ring
    change |2 * c - d * ((t₀ + x) - t₀)| ≤ 13
    rw [harg, abs_le]
    constructor <;> nlinarith [hd0, hx0, hcpos.le, hcupper]
  have hAffineDeriv (i : ℕ) :
      |iteratedDeriv i affine (t₀ + x)| ≤ 13 := by
    cases i with
    | zero => simpa only [iteratedDeriv_zero] using hAffine
    | succ i =>
        rw [iteratedDeriv_succ', hderivAffine, iteratedDeriv_const]
        split_ifs <;> norm_num <;> nlinarith [abs_of_pos hd0, hdhalf]
  let Wsum : ℝ := ∑ m ∈ Finset.range (n + 1), W m
  have hWsumpos : 0 < Wsum := by
    have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle : W 0 ≤ Wsum := Finset.single_le_sum
      (fun m hm => (hWpos m).le) hmem
    exact (hWpos 0).trans_le (by simpa [Wsum] using hle)
  have hWle (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : W (n - i) ≤ Wsum := by
    have hin : i ≤ n := by simp only [Finset.mem_range] at hi; omega
    have hmem : n - i ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n i))
    exact Finset.single_le_sum (fun m hm => (hWpos m).le) hmem
  have hprod :
      |iteratedDeriv n (affine * radialW) (t₀ + x)| ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * 13 * Wsum := by
    have hAcont : ContDiffAt ℝ n affine (t₀ + x) := by
      have hA : ContDiff ℝ ∞ affine := by dsimp [affine]; fun_prop
      exact hA.contDiffAt.of_le (by simp)
    have hWcont : ContDiffAt ℝ n radialW (t₀ + x) := by
      have hWsmooth : ContDiff ℝ ∞ radialW := by fun_prop
      exact hWsmooth.contDiffAt.of_le (by simp)
    rw [iteratedDeriv_mul hAcont hWcont]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i affine (t₀ + x) *
            iteratedDeriv (n - i) radialW (t₀ + x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * 13 * Wsum := by
        apply Finset.sum_le_sum
        intro i hi
        have hchoose : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
        have hWi := (hWbound (n - i) (t₀ + x) ht).trans (hWle i hi)
        rw [abs_mul, abs_mul, abs_of_nonneg hchoose]
        calc
          ((n.choose i : ℝ) * |iteratedDeriv i affine (t₀ + x)|) *
              |iteratedDeriv (n - i) radialW (t₀ + x)|
              ≤ ((n.choose i : ℝ) * 13) * Wsum := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (hAffineDeriv i) hchoose
            · exact hWi
            · exact abs_nonneg _
            · positivity
          _ = (n.choose i : ℝ) * 13 * Wsum := by ring
  have hconst : ContDiffAt ℝ n (fun _ : ℝ => d) (t₀ + x) := contDiffAt_const
  have hproduct : ContDiffAt ℝ n (affine * radialW) (t₀ + x) := by
    have ha : ContDiffAt ℝ n affine (t₀ + x) := by
      have hA : ContDiff ℝ ∞ affine := by dsimp [affine]; fun_prop
      exact hA.contDiffAt.of_le (by simp)
    have hw : ContDiffAt ℝ n radialW (t₀ + x) := by
      have hWsmooth : ContDiff ℝ ∞ radialW := by fun_prop
      exact hWsmooth.contDiffAt.of_le (by simp)
    exact ha.mul hw
  have hadd : (fun t : ℝ => d + affine t * radialW t) =
      (fun _ : ℝ => d) + affine * radialW := by funext t; rfl
  rw [hfun, hadd, iteratedDeriv_add hconst hproduct]
  calc
    |iteratedDeriv n (fun _ : ℝ => d) (t₀ + x) +
        iteratedDeriv n (affine * radialW) (t₀ + x)| ≤
        |iteratedDeriv n (fun _ : ℝ => d) (t₀ + x)| +
          |iteratedDeriv n (affine * radialW) (t₀ + x)| := abs_add_le _ _
    _ ≤ 1 + ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * 13 * Wsum := by
      have hconstbound : |iteratedDeriv n (fun _ : ℝ => d) (t₀ + x)| ≤ 1 := by
        cases n with
        | zero =>
            simp only [iteratedDeriv_zero]
            rw [abs_of_nonneg hd0.le]
            linarith
        | succ n => simp [iteratedDeriv_const]
      exact add_le_add hconstbound hprod


end SteklovLean.Realization.Finite


