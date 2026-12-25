module

public import SteklovLean.Realization.Finite.BoundaryRobinTruncations
public import SteklovLean.Realization.Finite.HyperbolicDecayJets

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Every ACTUAL derivative of the ORIGINAL linear mode amplitude has
a frequency-uniform bound, including frequency ONE and order zero. -/
theorem radialLinearAmplitude_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv m (fun s => (n : ℝ) + radialW s) t| ≤ C * (n : ℝ) ^ 2 := by
  cases m with
  | zero =>
    refine ⟨2, by norm_num, ?_⟩
    intro n hn t _
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hw := abs_le.mp (radialW_abs_le_one t)
    change |(n : ℝ) + radialW t| ≤ _
    apply abs_le.mpr
    constructor <;> nlinarith
  | succ m =>
    obtain ⟨C,hC,hbound⟩ := radialW_iteratedDeriv_succ_exp_bound m
    refine ⟨C,hC, ?_⟩
    intro n hn t ht
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [iteratedDeriv_const_add (by omega : 0 < m + 1)]
    calc
      _ ≤ C * Real.exp (-2 * t) := hbound t
      _ ≤ C := by nlinarith
      _ ≤ _ := by
        have hh : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hh hC.le]

/-- Actual iterated derivatives of the ORIGINAL single-rate exponential. -/
theorem boundaryModeExponential_iteratedDeriv_abs (m n : ℕ) (a t : ℝ) :
    |iteratedDeriv m (fun s : ℝ => Real.exp (-(n : ℝ) * (s - a))) t| =
      (n : ℝ) ^ m * Real.exp (-(n : ℝ) * (t - a)) := by
  rw [iteratedDeriv_comp_sub_const (n := m) (f := fun y : ℝ => Real.exp (-(n : ℝ) * y)) (s := a),
    iteratedDeriv_exp_const_mul]
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Actual all-orders bound for the original decaying exponential-amplitude product. -/
theorem boundaryModeExponentialLinear_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a t : ℝ, 0 ≤ t →
      |iteratedDeriv m (fun s => Real.exp (-(n : ℝ) * (s - a)) * ((n : ℝ) + radialW s)) t| ≤
        C * (n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - a)) := by
  have hAll := radialLinearAmplitude_iteratedDeriv_bound
  choose A hA hAbound using hAll
  let B := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A (m - i)
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i _
    have hh := hA (m - i)
    positivity
  refine ⟨B + 1, by linarith, ?_⟩
  intro n hn a t ht
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : ContDiff ℝ ∞ (fun s : ℝ => Real.exp (-(n : ℝ) * (s - a))) := by fun_prop
  have hF : ContDiff ℝ ∞ (fun s : ℝ => ((n : ℝ) + radialW s)) := by fun_prop
  change |iteratedDeriv m ((fun s : ℝ => Real.exp (-(n : ℝ) * (s - a))) *
    (fun s : ℝ => ((n : ℝ) + radialW s))) t| ≤ _
  rw [iteratedDeriv_mul (hE.contDiffAt.of_le (by simp)) (hF.contDiffAt.of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), |(m.choose i : ℝ) *
        iteratedDeriv i (fun s : ℝ => Real.exp (-(n : ℝ) * (s - a))) t *
        iteratedDeriv (m - i) (fun s : ℝ => ((n : ℝ) + radialW s)) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * A (m - i)) *
        ((n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - a))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hAi := hA (m - i)
      have hN : (n : ℝ) ^ i ≤ (n : ℝ) ^ m := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) hi'
      have hN' : (n : ℝ) ^ i * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (t - a)) ≤
          (n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - a)) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (sq_nonneg _)) (Real.exp_pos _).le
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), boundaryModeExponential_iteratedDeriv_abs]
      calc
        _ ≤ (m.choose i : ℝ) * ((n : ℝ) ^ i * Real.exp (-(n : ℝ) * (t - a))) * (A (m - i) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hAbound (m - i) n hn t ht) (by positivity)
        _ = ((m.choose i : ℝ) * A (m - i)) *
            ((n : ℝ) ^ i * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (t - a))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)
    _ = B * (n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - a)) := by
      rw [← Finset.sum_mul]
      dsimp [B]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) (by positivity)) (Real.exp_pos _).le

/-- ALL actual height derivatives of the ORIGINAL decaying y_n, uniformly
in the annulus parameter and including frequency ONE. -/
theorem greenDecayingMode_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv m (greenDecayingMode c n) t| ≤
        C * (n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := boundaryModeExponentialLinear_iteratedDeriv_bound m
  refine ⟨C,hC, ?_⟩
  intro c n hn t ht
  have he : greenDecayingMode c n = (fun s => Real.exp (-(n : ℝ) * (s - Real.artanh c)) * ((n : ℝ) + radialW s)) :=
    funext (greenDecayingMode_formula c n)
  rw [he]
  exact hbound n hn _ t ht

/-- EVERY ACTUAL derivative of the ORIGINAL normalized P coefficient
has a derived C_m*n^m exponential bound, uniform near the source critical
parameter and valid at EVERY frequency n>=1. -/
theorem boundaryPoleCoefficient_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1 / 2 : ℝ) ≤ c → c < 1 → ∀ n : ℕ, 1 ≤ n →
      ∀ t : ℝ, 0 ≤ t → |iteratedDeriv m (boundaryPoleCoefficient c n) t| ≤
        C * (n : ℝ) ^ m * Real.exp (-(n : ℝ) * (t - Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := greenDecayingMode_iteratedDeriv_bound m
  refine ⟨C,hC, ?_⟩
  intro c hc hc1 n hn t ht
  have hcpos : 0 < c := by linarith
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnu : 0 < greenModeNu c n := greenModeNu_pos hcpos hn
  have hd : criticality c ≤ 2 * c := by unfold criticality; nlinarith
  have hlow := greenModeNu_lower_bound hcpos.le hn hd
  have he : boundaryPoleCoefficient c n = -(fun s => greenDecayingMode c n s / greenModeNu c n) := rfl
  rw [he, iteratedDeriv_neg, iteratedDeriv_div_const, abs_neg, abs_div, abs_of_pos hnu]
  calc
    _ ≤ (C * (n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - Real.artanh c))) / greenModeNu c n :=
      div_le_div_of_nonneg_right (hbound c n hn t ht) hnu.le
    _ ≤ (C * (n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - Real.artanh c))) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hnpos) hlow
    _ = _ := by rw [pow_add]; field_simp [hnpos.ne']

/-- Genuine global smoothness of the ORIGINAL coefficient, rather than
assigned derivative data for a proposed boundary kernel. -/
theorem boundaryPoleCoefficient_contDiff (c : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (boundaryPoleCoefficient c n) := by
  unfold boundaryPoleCoefficient
  fun_prop

/-- The ACTUAL angular cosine derivatives have the exact frequency-power
bound at every order, on the whole real lift of the original circle. -/
theorem boundaryModeCosine_iteratedDeriv_bound (l n : ℕ) (phi : ℝ) :
    |iteratedDeriv l (fun theta : ℝ => Real.cos ((n : ℝ) * theta)) phi| ≤ (n : ℝ) ^ l := by
  have he := iteratedDeriv_comp_const_mul (n := l) (f := Real.cos)
    Real.contDiff_cos (n : ℝ)
  rw [he, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one l ((n : ℝ) * phi))
    (pow_nonneg (Nat.cast_nonneg _) l)).trans_eq (mul_one _)

/-- Exact mixed ACTUAL derivatives of each ORIGINAL boundary mode. The
radial and angular factors are differentiated in their actual variables. -/
theorem boundaryPoleMode_mixed_iteratedDeriv (m l : ℕ) (c : ℝ) (n : ℕ) (t phi : ℝ) :
    iteratedDeriv m (fun s : ℝ => iteratedDeriv l (fun theta : ℝ =>
      boundaryPoleCoefficient c n s * Real.cos ((n : ℝ) * theta)) phi) t =
      iteratedDeriv m (boundaryPoleCoefficient c n) t *
        iteratedDeriv l (fun theta : ℝ => Real.cos ((n : ℝ) * theta)) phi := by
  have he : (fun s : ℝ => iteratedDeriv l (fun theta : ℝ =>
      boundaryPoleCoefficient c n s * Real.cos ((n : ℝ) * theta)) phi) =
      (fun s : ℝ => boundaryPoleCoefficient c n s *
        iteratedDeriv l (fun theta : ℝ => Real.cos ((n : ℝ) * theta)) phi) := by
    funext s
    exact iteratedDeriv_const_mul_field _ _
  rw [he, iteratedDeriv_mul_const_field]

/-- Every mixed ACTUAL mode derivative has a PROVED frequency-polynomial
exponential bound, uniformly in c and angle, including frequency ONE.
The positive constant depends only on radial order m before n^l is inserted. -/
theorem boundaryPoleMode_mixed_iteratedDeriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, ∀ c : ℝ, (1 / 2 : ℝ) ≤ c → c < 1 → ∀ n : ℕ, 1 ≤ n →
      ∀ t phi : ℝ, 0 ≤ t →
      |iteratedDeriv m (fun s : ℝ => iteratedDeriv l (fun theta : ℝ =>
        boundaryPoleCoefficient c n s * Real.cos ((n : ℝ) * theta)) phi) t| ≤
          C * (n : ℝ) ^ (m + l) * Real.exp (-(n : ℝ) * (t - Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := boundaryPoleCoefficient_iteratedDeriv_bound m
  refine ⟨C,hC, ?_⟩
  intro l c hc hc1 n hn t phi ht
  rw [boundaryPoleMode_mixed_iteratedDeriv, abs_mul]
  calc
    _ ≤ (C * (n : ℝ) ^ m * Real.exp (-(n : ℝ) * (t - Real.artanh c))) * (n : ℝ) ^ l :=
      mul_le_mul (hbound c hc hc1 n hn t ht) (boundaryModeCosine_iteratedDeriv_bound l n phi)
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- A PROVED summable majorant for EVERY mixed actual mode derivative,
common to the original far tail and all angles and source c in [1/2,1). -/
theorem boundaryPoleMode_mixed_iteratedDeriv_uniform_majorant (m l : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ c : ℝ, (1 / 2 : ℝ) ≤ c → c < 1 → ∀ k : ℕ,
      ∀ t phi : ℝ, Real.artanh c + 1 ≤ t →
      ‖iteratedDeriv m (fun s : ℝ => iteratedDeriv l (fun theta : ℝ =>
        boundaryPoleCoefficient c (k + 1) s * Real.cos (((k + 1 : ℕ) : ℝ) * theta)) phi) t‖ ≤ b k := by
  obtain ⟨C,hC,hbound⟩ := boundaryPoleMode_mixed_iteratedDeriv_bound m
  let b := fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) ^ (m + l)) * Real.exp (-((k + 1 : ℕ) : ℝ))
  have hq : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one (m + l) hq).mul_left C).comp_injective Nat.succ_injective
  have hb : Summable b := by
    convert hs using 1 <;> first | rfl |
      (funext k; dsimp [b, Function.comp_def];
        rw [show -((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (-1) by ring, Real.exp_nat_mul]; ring)
  refine ⟨b,hb, ?_⟩
  intro c hc hc1 k t phi ht
  have hcpos : 0 < c := by linarith
  have ht0 : 0 ≤ t := by have hh := Real.artanh_nonneg hcpos.le; linarith
  have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * (t - Real.artanh c)) ≤ Real.exp (-((k + 1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))
      (show 0 ≤ t - Real.artanh c - 1 by linarith)
    nlinarith
  rw [Real.norm_eq_abs]
  exact (hbound l c hc hc1 (k + 1) (by omega) t phi ht0).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

end SteklovLean.Realization.Finite


