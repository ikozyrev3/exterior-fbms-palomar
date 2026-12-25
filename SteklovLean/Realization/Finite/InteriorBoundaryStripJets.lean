module

public import SteklovLean.Realization.Finite.BoundaryKernelFrechetRate
public import SteklovLean.Realization.Finite.ClosedConvexJetSeries
public import SteklovLean.Realization.Finite.InteriorBoundaryRadialJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def interiorStripMode (c s : ℝ) (i : ℕ) (x : ℝ × ℝ) : ℝ :=
  2 * robinGreenLeftBranch c (i+1) s x.1 * Real.cos (((i+1:ℕ):ℝ)*x.2)

theorem interiorStripMode_smooth (c s : ℝ) (i : ℕ) :
    ContDiff ℝ ∞ (interiorStripMode c s i) :=
  (contDiff_const.mul ((robinGreenLeftBranch_contDiff c (i+1) s).comp contDiff_fst)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))

theorem interiorStripMode_majorant (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ c s : ℝ, (1/2:ℝ) ≤ c → c < 1 → Real.artanh c+1 ≤ s →
      ∀ i : ℕ, ∀ x : ℝ × ℝ, x.1 ∈ Icc (Real.artanh c) (Real.artanh c+1/2) →
      ‖iteratedFDeriv ℝ k (interiorStripMode c s i) x‖ ≤ u i * Real.exp (-(s-Real.artanh c)) := by
  obtain ⟨C,hC,hjet⟩ := robinGreenLeftBranch_far_radial_jets k
  let L := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)*(2*C)
  let u := fun i : ℕ => L*((((i+1:ℕ):ℝ)^k)*Real.exp (-(((i+1:ℕ):ℝ)/2)))
  have hu : Summable u := by
    have h := ((Real.summable_pow_mul_exp_neg_nat_mul k (by norm_num : (0:ℝ) < 1/2)).comp_injective
      (show Function.Injective (fun i : ℕ => i+1) from fun _ _ h => Nat.add_right_cancel h)).mul_left L
    convert h using 1
    funext i
    simp only [u,Function.comp_def]
    ring_nf
  refine ⟨u,hu,?_⟩
  intro c s hc hc1 hs i x hx
  let n := i+1
  let R := fun t => 2*robinGreenLeftBranch c n s t
  let A := fun t => Real.cos ((n:ℝ)*t)
  have hR : ContDiff ℝ ∞ R := contDiff_const.mul (robinGreenLeftBranch_contDiff c n s)
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hp := norm_iteratedFDerivWithin_mul_le (hR.comp contDiff_fst).contDiffOn
    (hA.comp contDiff_snd).contDiffOn uniqueDiffOn_univ (mem_univ x)
    (show (k:ℕ∞ω) ≤ ∞ by simp)
  simp only [iteratedFDerivWithin_univ,Function.comp_def] at hp
  apply hp.trans
  unfold u L
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hr : ‖iteratedFDeriv ℝ j (fun y : ℝ × ℝ => R y.1) x‖ ≤
      2*(C*(n:ℝ)^j*Real.exp (-((n:ℝ)/2))*Real.exp (-(s-Real.artanh c))) := by
    apply (scalarLinearPullback_iteratedFDeriv_bound (ContinuousLinearMap.fst ℝ ℝ ℝ)
      isOpen_univ hR.contDiffOn j (mem_univ _)).trans
    apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ..))).trans
    unfold R
    rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (hjet c s x.1 hc hc1 hs hx n (by unfold n; omega) j hjk)
      (by norm_num)
  have ha : ‖iteratedFDeriv ℝ (k-j) (fun y : ℝ × ℝ => A y.2) x‖ ≤ (n:ℝ)^(k-j) := by
    apply (scalarLinearPullback_iteratedFDeriv_bound (ContinuousLinearMap.snd ℝ ℝ ℝ)
      isOpen_univ hA.contDiffOn (k-j) (mem_univ _)).trans
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ..))).trans (boundaryModeCosine_iteratedDeriv_bound _ _ _)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (k.choose j))) ha
    (norm_nonneg _) (by positivity)).trans
  have he : (n:ℝ)^k = (n:ℝ)^j*(n:ℝ)^(k-j) := by rw [← pow_add,Nat.add_sub_of_le hjk]
  unfold n at *
  rw [he]
  exact le_of_eq (by ring)

/-- Joint radial and angular derivatives of the actual interior source
on the full closed boundary strip, uniformly in its angular lift. -/
theorem interiorCylinderPolePullback_far_strip_jets (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ p : InteriorCylinderPole c, Real.artanh c+1 ≤ (p.1.1 : ℝ) →
      let S := Icc (Real.artanh c) (Real.artanh c+1/2) ×ˢ (univ : Set ℝ)
      let P := fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2
      ContDiffOn ℝ k P S ∧ ∀ x ∈ S, ‖iteratedFDerivWithin ℝ k P S x‖ ≤
        C * Real.exp (-((p.1.1 : ℝ)-Real.artanh c)) := by
  choose u hu hm using interiorStripMode_majorant
  refine ⟨|∑' i, u k i|+1,by positivity,?_⟩
  intro c hc hc1 p hs S P
  let a := Real.artanh c
  let s := (p.1.1 : ℝ)
  let U := Ioo a (a+1/2) ×ˢ (univ : Set ℝ)
  let b := fun j i => u j i * Real.exp (-(s-a))
  have ha : a < a+1/2 := by linarith
  have hcl : closure U = S := by
    unfold U
    rw [closure_prod_eq,closure_Ioo ha.ne,closure_univ]
  have huniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ha).prod uniqueDiffOn_univ
  have hbound (j i : ℕ) (x : ℝ × ℝ) (hx : x ∈ S) :
      ‖iteratedFDeriv ℝ j (interiorStripMode c s i) x‖ ≤ b j i :=
    hm j c s hc hc1 hs i x hx.1
  obtain ⟨hF,hjet⟩ := closedConvex_tsum_jet_bound (isOpen_Ioo.prod isOpen_univ)
    ((convex_Ioo _ _).prod convex_univ) hcl huniq k (interiorStripMode c s) b
    (interiorStripMode_smooth c s) (fun j => (hu j).mul_right _) hbound
  have he : EqOn P (fun x => ∑' i, interiorStripMode c s i x) S := by
    intro x hx
    have hsum : Summable (fun i => interiorStripMode c s i x) := by
      apply Summable.of_norm_bounded ((hu 0).mul_right (Real.exp (-(s-a))))
      intro i
      simpa only [norm_iteratedFDeriv_zero] using hbound 0 i x hx
    dsimp only [P]
    rw [interiorCylinderPolePullback_below_series (by linarith : 0 < c) hc1 p hx.1.1
      (by linarith [hx.1.2]),hsum.tsum_eq_zero_add]
    simp only [interiorStripMode,Nat.zero_add,Nat.cast_one,one_mul]
    rfl
  refine ⟨hF.congr he,?_⟩
  intro x hx
  rw [iteratedFDerivWithin_congr he hx]
  apply (hjet x hx).trans
  unfold b
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (Real.exp_pos _).le


end SteklovLean.Realization.Finite
