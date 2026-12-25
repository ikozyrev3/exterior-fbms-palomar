module

public import SteklovLean.Realization.Finite.BoundaryHorizontalRadiusJets

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Leibniz bound for jets weighted by a common radius at one point. -/
theorem radial_weighted_mul_bound (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (n : ℕ) {A B r : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (ha : ∀ j ≤ n, r^j*‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hb : ∀ j ≤ n, r^j*‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ∀ j ≤ n, r^j*‖iteratedFDeriv ℝ j (fun y => f y*g y) x‖ ≤ 2^n*A*B := by
  intro j hj
  have h := iteratedFDeriv_mul_norm_bound_finite_at f g x j
    (hf.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj))
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg hr j)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have he : r^j = r^i*r^(j-i) := by rw [← pow_add,Nat.add_sub_of_le hij]
      rw [he]
      have hh := mul_le_mul (ha i (hij.trans hj)) (hb (j-i) (by omega))
        (by positivity) hA
      exact (by apply le_of_eq; ring : _ ≤ (j.choose i : ℝ) *
        ((r^i*‖iteratedFDeriv ℝ i f x‖)*(r^(j-i)*‖iteratedFDeriv ℝ (j-i) g x‖))).trans
        ((mul_le_mul_of_nonneg_left hh (by positivity)).trans (by apply le_of_eq; ring))
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      have he : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [he]
      gcongr
      norm_num

def nativeRadiusInvSq (q : ℝ × ℝ) : ℝ := (q.1^2+q.2^2)⁻¹

theorem nativeRadiusInvSq_jets (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ × ℝ, 0 < ‖q‖ →
      ContDiffAt ℝ n nativeRadiusInvSq q ∧ ∀ j ≤ n,
        ‖q‖^j*‖iteratedFDeriv ℝ j nativeRadiusInvSq q‖ ≤ B/‖q‖^2 := by
  have hs (q : ℝ × ℝ) (hq : 0 < ‖q‖) : ContDiffAt ℝ ∞ nativeRadiusInvSq q := by
    have hp := hq.trans_le (physicalRadiusFlatDisplacement_norm_bounds q).1
    have hn : q.1^2+q.2^2 ≠ 0 := by rw [← physicalRadiusFlatDisplacement_sq]; positivity
    unfold nativeRadiusInvSq
    fun_prop (disch := exact hn)
  have hbound (i : Fin (n+1)) : ∃ A : ℝ, 0 < A ∧ ∀ z : ℝ × ℝ, ‖z‖ = 1 →
      ‖iteratedFDeriv ℝ (i:ℕ) nativeRadiusInvSq z‖ ≤ A := by
    have hcont : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (i:ℕ) nativeRadiusInvSq z‖)
        (Metric.sphere 0 1) := by
      intro z hz
      have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      exact ((hs z (by linarith)).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
    obtain ⟨A,hA⟩ := (isCompact_sphere (0:ℝ × ℝ) 1).bddAbove_image hcont
    refine ⟨max A 1,by positivity,fun z hz => ?_⟩
    exact (hA (mem_image_of_mem _ (by simpa [mem_sphere] using hz))).trans (le_max_left _ _)
  choose A hA ha using hbound
  let B := ∑ i : Fin (n+1), A i
  refine ⟨B,Finset.sum_pos (fun i _ => hA i) Finset.univ_nonempty,?_⟩
  intro q hq
  refine ⟨(hs q hq).of_le (by simp),?_⟩
  intro j hj
  let i : Fin (n+1) := ⟨j,by omega⟩
  let r := ‖q‖
  let z := r⁻¹ • q
  have hr : 0 < r := hq
  have hz : ‖z‖ = 1 := by simp [z,norm_smul,r,hq.ne']
  have hscale : r • z = q := by simp [z,smul_smul,hr.ne']
  have he : (fun y : ℝ × ℝ => nativeRadiusInvSq (r • y)) =
      (fun y => (r^2)⁻¹ • nativeRadiusInvSq y) := by
    funext y
    simp only [nativeRadiusInvSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,
      ← mul_add,mul_inv_rev]
    ring
  have hdil := norm_iteratedFDerivWithin_dilation (Set.univ : Set (ℝ × ℝ))
    uniqueDiffOn_univ nativeRadiusInvSq hr j (x := z) (Set.mem_univ _)
  simp only [preimage_univ,iteratedFDerivWithin_univ,hscale] at hdil
  have hi : A i ≤ B := Finset.single_le_sum (fun l _ => (hA l).le) (Finset.mem_univ i)
  change r^j * _ ≤ B/r^2
  rw [← hdil,he,iteratedFDeriv_const_smul_apply' ((hs z (by linarith)).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((ha i z hz).trans hi) (by positivity)

/-- Relative error in squared radii, normalized by the actual linear scale. -/
def horizontalRadiusRatioError (c θ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (c^2)⁻¹ • (horizontalRadiusDefect c θ q * nativeRadiusInvSq q)

theorem criticalBranch_horizontalRadiusRatioError_jets (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w : ℝ × ℝ, 0 < ‖w‖ → ‖w‖ ≤ ε →
        let F := horizontalRadiusRatioError (realizationCriticalParameter d) φ.toReal
        ContDiffAt ℝ n F w ∧ ∀ j ≤ n,
          ‖w‖^j*‖iteratedFDeriv ℝ j F w‖ ≤ C*‖w‖^2 := by
  obtain ⟨ε,A,hε,hA,ha⟩ := criticalBranch_horizontalRadiusDefect_weighted n
  obtain ⟨B,hB,hb⟩ := nativeRadiusInvSq_jets n
  refine ⟨ε,4*(2^n*A*B),hε,by positivity,?_⟩
  intro d hd hdhalf φ w hw hwe F
  let c := realizationCriticalParameter d
  let G := fun q => horizontalRadiusDefect c φ.toReal q * nativeRadiusInvSq q
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hci : (c^2)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div,div_le_iff₀ (by positivity : 0 < c^2)]
    nlinarith
  obtain ⟨hf,hf'⟩ := ha d hd hdhalf φ w hw hwe
  obtain ⟨hg,hg'⟩ := hb w hw
  have hfn := hf.of_le (by exact_mod_cast Nat.le_succ n : (n:ℕ∞ω) ≤ n+1)
  have hG : ContDiffAt ℝ n G w := hfn.mul hg
  have hp := radial_weighted_mul_bound _ _ w n (norm_nonneg w) (by positivity : 0 ≤ A*‖w‖^4)
    (by positivity : 0 ≤ B/‖w‖^2) hfn hg hf' hg'
  have hs : ContDiffAt ℝ n (fun _ : ℝ × ℝ => (c^2)⁻¹) w := contDiffAt_const
  refine ⟨hs.smul hG,?_⟩
  intro j hj
  change ‖w‖^j * ‖iteratedFDeriv ℝ j (fun q => (c^2)⁻¹ • G q) w‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hG.of_le (by exact_mod_cast hj)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity),mul_left_comm]
  exact (mul_le_mul hci (hp j hj) (by positivity) (by norm_num)).trans
    (by apply le_of_eq; field_simp)


end SteklovLean.Realization.Finite
