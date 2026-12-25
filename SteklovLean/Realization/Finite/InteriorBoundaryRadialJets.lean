module

public import SteklovLean.Realization.Finite.DoublingUniformOperatorCoefficients
public import SteklovLean.Realization.Finite.InteriorBoundaryUniformFirst

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The first mode obeys the same strip decay for its radial derivative.
The boundary derivative is fixed by the Robin condition. -/
theorem robinGreenLeftBranch_one_far_uniform_deriv {c s t : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1)
    (hs : Real.artanh c+1 ≤ s)
    (ht : t ∈ Icc (Real.artanh c) (Real.artanh c+1/2)) :
    |deriv (robinGreenLeftBranch c 1 s) t| ≤
      3*((5/2+Real.exp (1/2))*Real.exp (-(s-Real.artanh c))) := by
  let a := Real.artanh c
  let B := (5/2+Real.exp (1/2))*Real.exp (-(s-a))
  let F := robinGreenLeftBranch c 1 s
  have hB : 0 < B := by unfold B; positivity
  have ha : a ∈ Icc a (a+1/2) := ⟨le_rfl,by linarith⟩
  have hv (x : ℝ) (hx : x ∈ Icc a (a+1/2)) : |F x| ≤ B :=
    robinGreenLeftBranch_one_far_uniform_value hc hc1 hs hx
  have h2 (x : ℝ) (hx : x ∈ Icc a (a+1/2)) : ‖deriv (deriv F) x‖ ≤ 3*B := by
    have he : fourierJacobi (1:ℝ) F x = 0 := by
      simpa [F] using robinGreenLeftBranch_equation c 1 s x
    have h := fourierJacobi_second_deriv_bound (1:ℝ) he (hv x hx)
    norm_num [Real.norm_eq_abs] at h ⊢
    exact h
  have hrobin := robinGreenLeftBranch_robin (by linarith : 0 < c) hc1 1
    (show Real.artanh c < s by linarith)
  have hd : deriv F a = c * F a := by
    dsimp [F,a,radialRobin] at *
    linarith
  have ha' : |deriv F a| ≤ B := by
    rw [hd,abs_mul,abs_of_pos (by linarith : 0 < c)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1.le).trans (hv a ha)
  have hdiff : ContDiff ℝ ∞ (deriv F) :=
    (contDiff_infty_iff_deriv.mp (robinGreenLeftBranch_contDiff c 1 s)).2
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := deriv F) (fun x _ => hdiff.differentiable (by simp) x) h2
    (convex_Icc _ _) ha ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  change |deriv F t| ≤ 3*B
  have hta : t ≤ a+1/2 := ht.2
  nlinarith [abs_sub_abs_le_abs_sub (deriv F t) (deriv F a),mul_le_mul_of_nonneg_left hta hB.le]

/-- Pointwise propagation of the first two jets by the Fourier Jacobi
equation. Each extra derivative costs at most one power of the frequency. -/
theorem fourierJacobi_radial_jet_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (n t B : ℝ), 1 ≤ n →
      ContDiff ℝ ∞ f → (∀ x, fourierJacobi n f x = 0) →
      |f t| ≤ B → |deriv f t| ≤ B →
      ∀ j ≤ k+1, |iteratedDeriv j f t| ≤ C*n^j*B := by
  induction k with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro f n t B hn _ _ hv hd j hj
    interval_cases j
    · simpa using hv
    · rw [iteratedDeriv_one,one_mul,pow_one]
      exact hd.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hv) hn)
  | succ k ih =>
    obtain ⟨C,hC,hprev⟩ := ih
    let V : ℝ → ℝ := fun x => 2 / Real.cosh x ^ 2
    let A := fun i => polynomialCoefficientL1 (annulusPotentialDerivativePolynomial i)
    let L := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*A i
    have hA (i : ℕ) : 0 ≤ A i :=
      (abs_nonneg _).trans (annulusJacobiPotential_iteratedDeriv_bound i 0)
    have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i)
    refine ⟨C+L*C,by positivity,?_⟩
    intro f n t B hn hf he hv hd j hj
    have hn0 : 0 < n := by linarith
    have hB : 0 ≤ B := (abs_nonneg _).trans hv
    have hp := hprev f n t B hn hf he hv hd
    by_cases hj' : j ≤ k+1
    · exact (hp j hj').trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    have hj2 : j = k+2 := by omega
    subst j
    have hV : ContDiff ℝ ∞ V := contDiff_const.div (Real.contDiff_cosh.pow 2)
      fun x => pow_ne_zero _ (Real.cosh_pos x).ne'
    have heq : deriv (deriv f) = fun x => n^2*f x - (V*f) x := by
      funext x
      have hh := he x
      dsimp [fourierJacobi,radialJacobi] at hh
      simp only [Pi.mul_apply,V]
      linarith
    have hvf : |iteratedDeriv k (V*f) t| ≤ L*C*n^(k+2)*B := by
      rw [iteratedDeriv_mul (hV.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp))]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      unfold L
      simp only [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have hi : |iteratedDeriv (k-i) f t| ≤ C*n^(k+2)*B :=
        (hp _ (show k-i ≤ k+1 by omega)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hn (by omega)) hC.le) hB)
      have hAi := hA i
      calc
        _ ≤ ((k.choose i : ℝ)*A i)*(C*n^(k+2)*B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (annulusJacobiPotential_iteratedDeriv_bound i t) (Nat.cast_nonneg _)) hi
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h1 : ContDiffAt ℝ k (fun x => n^2*f x) t :=
      (contDiff_const.mul hf).contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ k (V*f) t := (hV.mul hf).contDiffAt.of_le (by simp)
    rw [iteratedDeriv_succ',iteratedDeriv_succ',heq,iteratedDeriv_fun_sub h1 h2,
      iteratedDeriv_const_mul_field]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hp k (by omega)) (sq_nonneg _)) hvf).trans
      (by rw [pow_add]; exact le_of_eq (by ring))

/-- Uniform radial estimates for every positive mode on the boundary strip,
including the exceptional first mode. The two exponential factors separate
summation in frequency from decay in source height. -/
theorem robinGreenLeftBranch_far_radial_jets (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c s t : ℝ, (1/2:ℝ) ≤ c → c < 1 → Real.artanh c+1 ≤ s →
      t ∈ Icc (Real.artanh c) (Real.artanh c+1/2) → ∀ n : ℕ, 1 ≤ n →
      ∀ j ≤ k, |iteratedDeriv j (robinGreenLeftBranch c n s) t| ≤
        C*(n:ℝ)^j*Real.exp (-((n:ℝ)/2))*Real.exp (-(s-Real.artanh c)) := by
  obtain ⟨C,hC,hjet⟩ := fourierJacobi_radial_jet_bound k
  let A := 5/2+Real.exp (1/2)
  let M := 40+3*A
  have hA : 0 < A := by unfold A; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨C*M*Real.exp 1,by positivity,?_⟩
  intro c s t hc hc1 hs ht n hn j hj
  let a := Real.artanh c
  let B := M*Real.exp (1-((n:ℝ)/2)-(s-a))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpair : |robinGreenLeftBranch c n s t| ≤ B ∧
      |deriv (robinGreenLeftBranch c n s) t| ≤ B := by
    by_cases h : n = 1
    · subst n
      have he : Real.exp (-(s-a)) ≤ Real.exp (1-((1:ℕ):ℝ)/2-(s-a)) :=
        Real.exp_le_exp.mpr (by norm_num; linarith)
      have hb : 3*(A*Real.exp (-(s-a))) ≤ B := by
        rw [← mul_assoc]
        exact mul_le_mul (by unfold M; linarith) he (by positivity) hM.le
      exact ⟨(robinGreenLeftBranch_one_far_uniform_value hc hc1 hs ht).trans
        ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3)).trans hb),
        (robinGreenLeftBranch_one_far_uniform_deriv hc hc1 hs ht).trans hb⟩
    · have hdec := robinGreenLeftBranch_value_deriv_decay (by linarith : 0 < c) hc1
        (show 2 ≤ n by omega) ht.1 (show t ≤ s by linarith [ht.2])
      have he : -(n:ℝ)*(s-t) ≤ 1-(n:ℝ)/2-(s-a) := by
        have hgap : 0 ≤ s-a-1 := by unfold a; linarith
        have hstrip : 0 ≤ a+1/2-t := sub_nonneg.mpr ht.2
        linarith [mul_nonneg (sub_nonneg.mpr hn') hgap,mul_nonneg (Nat.cast_nonneg n) hstrip]
      have hb : 40*Real.exp (-(n:ℝ)*(s-t)) ≤ B :=
        mul_le_mul (by unfold M; linarith) (Real.exp_le_exp.mpr he) (by positivity) hM.le
      exact ⟨hdec.1.trans hb,hdec.2.trans hb⟩
  apply (hjet _ _ t B hn' (robinGreenLeftBranch_contDiff c n s)
    (robinGreenLeftBranch_equation c n s) hpair.1 hpair.2 j (by omega)).trans
  unfold B a
  simp only [sub_eq_add_neg,Real.exp_add]
  exact le_of_eq (by ring)


end SteklovLean.Realization.Finite
