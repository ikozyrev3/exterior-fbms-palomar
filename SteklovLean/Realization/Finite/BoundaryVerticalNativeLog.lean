module

public import SteklovLean.Realization.Finite.BoundaryUniformQuadraticTransfer
public import SteklovLean.Realization.Finite.BridgeProjectionInverseComposition

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- Native Euclidean logarithm, with derivatives measured in product coordinates. -/
theorem nativeFlatLog_annular_jets (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℝ × ℝ, ∀ r : ℝ, 0 < r → r ≤ 4*‖q‖ → 2*‖q‖ ≤ 1 →
      let F := fun w => Real.log (physicalRadiusFlatDisplacement w)
      ContDiffAt ℝ n F q ∧ ∀ i ≤ n,
        ‖q‖^i*‖iteratedFDeriv ℝ i F q‖ ≤ A*(1+|Real.log r|) := by
  let L := inversePoleCoordinatesCLM
  have he : (fun w => Real.log (physicalRadiusFlatDisplacement w)) = flatLogNormPole ∘ L := by
    funext w
    have h := polePlaneCoordinates_norm (L w)
    rw [show polePlaneCoordinates (L w) = w from poleCoordinates_inverse w] at h
    exact congrArg Real.log h
  have hbound (i : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ × ℝ, ∀ r : ℝ,
      0 < r → r ≤ 4*‖q‖ → 2*‖q‖ ≤ 1 →
      ‖q‖^i*‖iteratedFDeriv ℝ i (flatLogNormPole ∘ L) q‖ ≤ B*(1+|Real.log r|) := by
    by_cases hi : i = 0
    · subst i
      refine ⟨1+|Real.log 4|,by positivity,?_⟩
      intro q r hr hlo hhi
      obtain ⟨h₁,h₂⟩ := inversePoleCoordinates_norm_bounds q
      have hlow : r/4 ≤ ‖L q‖ := by dsimp [L]; linarith
      have hhigh : ‖L q‖ ≤ 1 := h₂.trans hhi
      have hlog := Real.log_le_log (by positivity : 0 < r/4) hlow
      rw [Real.log_div hr.ne' (by norm_num : (4:ℝ) ≠ 0)] at hlog
      simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Function.comp_apply,
        flatLogNormPole,Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hhigh)]
      nlinarith [neg_le_abs (Real.log r),le_abs_self (Real.log 4),
        mul_nonneg (abs_nonneg (Real.log 4)) (abs_nonneg (Real.log r))]
    obtain ⟨C,hC,hj⟩ := exists_flatLogNormPole_jet_bound i (Nat.pos_of_ne_zero hi)
    refine ⟨C*‖L‖^i+1,by positivity,?_⟩
    intro q r hr hlo _
    have hq : ‖q‖ ≤ ‖L q‖ := (inversePoleCoordinates_norm_bounds q).1
    have hpos : 0 < ‖L q‖ := by linarith
    have hb := finite_linear_pullback_jet_bound L i q
      (flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hpos) i)
    calc
      _ ≤ ‖L q‖^i * (C/‖L q‖^i * ‖L‖^i) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq i)
          (hb.trans (mul_le_mul_of_nonneg_right (hj _ (norm_pos_iff.mp hpos)) (by positivity)))
          (norm_nonneg _) (by positivity)
      _ = C*‖L‖^i := by field_simp
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (by simp))
  choose B hB hb using hbound
  refine ⟨∑ i ∈ Finset.range (n+1), B i,Finset.sum_pos (fun i _ => hB i)
    (Finset.nonempty_range_iff.mpr (by omega)),?_⟩
  intro q r hr hlo hhi
  rw [he]
  have hpos : 0 < ‖L q‖ := by
    have hh : ‖q‖ ≤ ‖L q‖ := (inversePoleCoordinates_norm_bounds q).1
    linarith
  refine ⟨(flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hpos) n).comp q
    L.contDiff.contDiffAt,?_⟩
  intro i hi
  exact (hb i q r hr hlo hhi).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => (hB j).le) (Finset.mem_range.mpr (by omega))) (by positivity))

/-- Uniform native log bound on the closed physical half-annulus.
The bound holds uniformly over the critical branch and all marked angles. -/
theorem criticalBranch_nativeFlatLog_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        let P := fun z : ℂ => Real.log (physicalRadiusFlatDisplacement (W (z.re,z.im)))
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ P ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ P ≤ C*(1+|Real.log ρ|) ∧
        ∀ z ∈ complexHalfAnnulus ρ (2*ρ), H (W (z.re,z.im)) = (z.re,z.im) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖ := by
  obtain ⟨A,hA,hF⟩ := nativeFlatLog_annular_jets (k+1)
  let F := fun w => Real.log (physicalRadiusFlatDisplacement w)
  obtain ⟨r,ε,B,hr,hε,hB,hW⟩ := criticalBranch_physical_inverse_uniform_quadratic (k+1)
  let D := max B 1
  have hD : 1 ≤ D := le_max_right _ _
  let δ := min (ε/3) (min (1/17) (1/(6*(B+1))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let N := ((k+1).factorial:ℝ)*A*D^(k+1)*(4:ℝ)^(k+1)
  let C := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*N
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let E := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+E w) (Metric.ball 0 r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  let L : ℂ →L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM.toContinuousLinearMap
  let V : ℂ → ℝ × ℝ := fun z => W (L z)
  let P : ℂ → ℝ := fun z => F (V z)
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    simpa [L,Prod.norm_def,Real.norm_eq_abs] using
      (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
  have hLnorm (z : ℂ) : ‖L z‖ ≤ ‖z‖ := by
    exact (L.le_opNorm z).trans (by nlinarith [norm_nonneg z])
  have hLlower (z : ℂ) : ‖z‖ ≤ 2*‖L z‖ := by
    have hr : |z.re| ≤ ‖L z‖ := by simp [L,Real.norm_eq_abs]
    have hi : |z.im| ≤ ‖L z‖ := by simp [L,Real.norm_eq_abs]
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  intro ρ hρ hρδ
  have hρε : 2*ρ ≤ ε := by have hh := hρδ.trans_le (min_le_left _ _); linarith
  have hρη : 16*ρ ≤ 1 := by have hh := (hρδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _); linarith
  have hρsmall : 2*(B+1)*ρ ≤ 1/2 := by
    have hh := (hρδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hh' := (lt_div_iff₀ (show 0 < 6*(B+1) by positivity)).mp hh
    nlinarith
  let S := complexHalfAnnulus ρ (2*ρ)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hρ (by linarith)
  have hlocal (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) P z ∧
      ∀ j ≤ k+1, ‖z‖^j*‖iteratedFDeriv ℝ j P z‖ ≤ N*(1+|Real.log ρ|) := by
    have hx : L z ∈ Metric.closedBall (0:ℝ × ℝ) ε := by
      simpa [Metric.mem_closedBall,dist_zero_right] using ((hLnorm z).trans (hz.1.2.trans hρε))
    have hw := hW d hd hdhalf φ (L z) hx
    change H (W (L z)) = L z ∧ ContDiffAt ℝ (k+1) W (L z) ∧
      (0 ≤ (W (L z)).1 ↔ 0 ≤ (L z).1) ∧ (0 < (W (L z)).1 ↔ 0 < (L z).1) ∧
      ‖W (L z)‖ ≤ 4*‖L z‖ ∧ ‖c • W (L z)-L z‖ ≤ B*‖L z‖^2 ∧
      ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j W (L z)‖ ≤ B at hw
    have hupper : ‖V z‖ ≤ 4*‖z‖ := hw.2.2.2.2.1.trans (by nlinarith [hLnorm z])
    have hsmall : B*‖L z‖ ≤ 1/2 := by
      have hh : ‖L z‖ ≤ 2*ρ := (hLnorm z).trans hz.1.2
      nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hh)]
    have htri : ‖L z‖ ≤ ‖c • W (L z)‖+‖c • W (L z)-L z‖ := by
      have hh := norm_sub_le (c • W (L z)) (c • W (L z)-L z)
      simpa using hh
    have hscale : ‖c • W (L z)‖ ≤ ‖W (L z)‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1.le
    have hlower : ‖z‖ ≤ 4*‖V z‖ := by
      have hm := mul_nonneg (sub_nonneg.mpr hsmall) (norm_nonneg (L z))
      nlinarith [hLlower z,hw.2.2.2.2.2.1]
    have hzpos : 0 < ‖z‖ := hρ.trans_le hz.1.1
    have hq : 0 < ‖V z‖ := by nlinarith
    have hq1 : ‖V z‖ ≤ 1 := hupper.trans (by linarith [hz.1.2])
    have hf := hF (V z) ρ hρ (hz.1.1.trans hlower) (by linarith [hz.1.2])
    have hv : ContDiffAt ℝ (k+1) V z := hw.2.1.comp z L.contDiff.contDiffAt
    have hvj (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ k+1) :
        ‖iteratedFDeriv ℝ i V z‖ ≤ D^i := by
      have hp := finite_linear_pullback_jet_bound L i z (hw.2.1.of_le (by exact_mod_cast hij))
      have hl : ‖L‖^i ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg L) hL
      have hb := hw.2.2.2.2.2.2 i hij
      have hbi : B ≤ D^i := (le_max_left _ _).trans (le_self_pow₀ hD (by omega))
      calc
        _ ≤ ‖iteratedFDeriv ℝ i W (L z)‖*‖L‖^i := hp
        _ ≤ ‖iteratedFDeriv ℝ i W (L z)‖ := mul_le_of_le_one_right (norm_nonneg _) hl
        _ ≤ D^i := hb.trans hbi
    let J := A*(1+|Real.log ρ|)/‖V z‖^2
    have hJ : J*‖V z‖^2 = A*(1+|Real.log ρ|) := by dsimp [J]; field_simp
    have hh := quadraticJets_comp_point_bound F V z (k+1)
      (show 0 < J by dsimp [J]; positivity) hD (show (1:ℝ) ≤ 4 by norm_num)
      (show 0 ≤ ‖V z‖/‖z‖ by positivity)
      hv hf.1 hq hq1 hlower (by rw [div_mul_cancel₀ _ hzpos.ne'])
      (by rw [hJ]; exact hf.2) hvj
    refine ⟨hh.1,fun j hj => (hh.2 j hj).trans ?_⟩
    apply le_of_eq
    dsimp only [J,N]
    field_simp
  have hu : ContDiffOn ℝ (k+1) P S := fun z hz => (hlocal z hz).1.contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      ρ^j*‖iteratedFDerivWithin ℝ j P S z‖ ≤ N*(1+|Real.log ρ|) := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hlocal z hz).1.of_le (by exact_mod_cast hj)) hz]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hz.1.1 j)
      (norm_nonneg _)).trans ((hlocal z hz).2 j hj)
  have hh := wide_halfAnnulus_scaled_holder_from_jets (u := P) (k := k) (Λ := 2)
    (by norm_num) hα hα1 hρ (by positivity : 0 ≤ N*(1+|Real.log ρ|)) hu hj
  refine ⟨hh.1,hh.2.trans ?_,?_⟩
  · dsimp [C]
    norm_num
    ring_nf
    exact le_rfl
  · intro z hz
    have hx : L z ∈ Metric.closedBall (0:ℝ × ℝ) ε := by
      simpa [Metric.mem_closedBall,dist_zero_right] using ((hLnorm z).trans (hz.1.2.trans hρε))
    have hw := hW d hd hdhalf φ (L z) hx
    exact ⟨hw.1,hw.2.2.2.2.1⟩


end SteklovLean.Realization.Finite
