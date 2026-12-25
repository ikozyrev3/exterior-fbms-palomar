module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness
public import SteklovLean.Realization.Finite.BoundaryRadiusDivision
public import SteklovLean.Realization.Finite.BoundaryUniformQuadraticTransfer

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Sign chosen to add this correction to the remainder with native log. -/
def horizontalRadiusLogChange (c θ : ℝ) (q : ℝ × ℝ) : ℝ :=
  -(Real.log (1+horizontalRadiusRatioError c θ q))/2

theorem criticalBranch_horizontalRadiusLogChange_jets (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w : ℝ × ℝ, 0 < ‖w‖ → ‖w‖ ≤ ε →
        let P := horizontalRadiusLogChange (realizationCriticalParameter d) φ.toReal
        ContDiffAt ℝ n P w ∧ ∀ j ≤ n,
          ‖w‖^j*‖iteratedFDeriv ℝ j P w‖ ≤ C*‖w‖^2 := by
  let ψ := fun u : ℝ => -(dslope Real.log 1 (1+u))/2
  have hs : ContDiffAt ℝ ∞ (dslope Real.log 1) 1 := by
    obtain ⟨p,hp⟩ := analyticAt_log (by norm_num : (0:ℝ) < 1)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  have hψ : ContDiffAt ℝ ∞ ψ 0 := by
    have h : ContDiffAt ℝ ∞ (dslope Real.log 1) (1+0) := by simpa using hs
    exact (h.comp 0 (contDiffAt_const.add contDiffAt_id)).neg.div_const 2
  obtain ⟨δ,B,hδ,hB,houter⟩ := smoothGerm_finite_jets_bound ψ hψ n
  obtain ⟨ε,A,hε,hA,hinner⟩ := criticalBranch_horizontalRadiusRatioError_jets n
  let t := min ε (min 1 (δ/(2*A)))
  let J := max A 1
  have hJ : 1 ≤ J := le_max_right _ _
  let M := (n.factorial:ℝ)*B*J^n
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨t,max (2^n*A*M) 1,by dsimp [t]; positivity,le_max_right _ _,?_⟩
  intro d hd hdhalf φ w hw hwt P
  let c := realizationCriticalParameter d
  let F := horizontalRadiusRatioError c φ.toReal
  obtain ⟨hwe,hw1,hwδ⟩ := (show ‖w‖ ≤ ε ∧ ‖w‖ ≤ 1 ∧ ‖w‖ ≤ δ/(2*A) by
    simpa only [t,le_min_iff] using hwt)
  obtain ⟨hf,hj⟩ := hinner d hd hdhalf φ w hw hwe
  have hfw : ‖F w‖ ≤ A*‖w‖^2 := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (hj 0 (Nat.zero_le _))
  have hsmall : F w ∈ Metric.ball 0 δ := by
    rw [mem_ball,dist_zero_right]
    have h := (le_div_iff₀ (by positivity : 0 < 2*A)).mp hwδ
    nlinarith [mul_le_mul_of_nonneg_left (show ‖w‖^2 ≤ ‖w‖ by nlinarith) hA.le]
  obtain ⟨hg,hg'⟩ := houter _ hsmall
  have hgn := hg.of_le (by exact_mod_cast Nat.le_succ n : (n:ℕ∞ω) ≤ n+1)
  have hcomp (j : ℕ) (hjn : j ≤ n) :
      ‖w‖^j*‖iteratedFDeriv ℝ j (ψ ∘ F) w‖ ≤ M := by
    have hD (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i F w‖ ≤ (J/‖w‖)^i := by
      rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
      exact (hj i (hij.trans hjn)).trans ((mul_le_of_le_one_right hA.le
        (pow_le_one₀ hw.le hw1)).trans ((le_max_left A 1).trans (le_self_pow₀ hJ (by omega))))
    have h := norm_iteratedFDeriv_comp_finite_germs j
      (hf.of_le (by exact_mod_cast hjn)) (hgn.of_le (by exact_mod_cast hjn)) B (J/‖w‖)
      (fun i hi => hg' i (by omega)) hD
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hw.le j)).trans
    rw [div_pow]
    calc
      _ = (j.factorial:ℝ)*B*J^j := by field_simp
      _ ≤ M := by dsimp [M]; gcongr
  have he : P = fun q => F q * (ψ ∘ F) q := by
    funext q
    have hh := sub_smul_dslope Real.log 1 (1+F q)
    simp only [add_sub_cancel_left,smul_eq_mul,Real.log_one,sub_zero] at hh
    change -(Real.log (1+F q))/2 = F q * (-(dslope Real.log 1 (1+F q))/2)
    rw [← hh]
    ring
  rw [he]
  have hgF := hgn.comp w hf
  refine ⟨hf.mul hgF,?_⟩
  intro j hjn
  exact (radial_weighted_mul_bound F (ψ ∘ F) w n hw.le (by positivity : 0 ≤ A*‖w‖^2)
    hM.le hf hgF hj hcomp j hjn).trans
    ((by apply le_of_eq; ring : _ ≤ 2^n*A*M*‖w‖^2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))

theorem horizontalRadiusLogChange_identity {c θ : ℝ} (hc : 0 < c)
    {q x : ℝ × ℝ} (hq : q ≠ 0) (hx : x ≠ 0) (he : nativeBoundaryHorizontal c θ q = x) :
    horizontalRadiusLogChange c θ q = Real.log (physicalRadiusFlatDisplacement q) -
      Real.log (physicalRadiusFlatDisplacement x) + Real.log c := by
  let Q := physicalRadiusFlatDisplacement q
  let X := physicalRadiusFlatDisplacement x
  have hQ : 0 < Q := (norm_pos_iff.mpr hq).trans_le (physicalRadiusFlatDisplacement_norm_bounds q).1
  have hX : 0 < X := (norm_pos_iff.mpr hx).trans_le (physicalRadiusFlatDisplacement_norm_bounds x).1
  have hratio : 1+horizontalRadiusRatioError c θ q = X^2/(c^2*Q^2) := by
    simp only [horizontalRadiusRatioError,smul_eq_mul,horizontalRadiusDefect,nativeRadiusInvSq,
      he,← physicalRadiusFlatDisplacement_sq]
    change 1+(c^2)⁻¹*((X^2-c^2*Q^2)*(Q^2)⁻¹) = _
    field_simp
    ring
  rw [horizontalRadiusLogChange,hratio,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  dsimp [Q,X]
  norm_num
  ring

/-- Uniform physical log-radius replacement on any admissible inverse. -/
theorem criticalBranch_horizontalRadiusLogChange_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ r : ℝ, 0 < r → r < t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      (∀ z ∈ complexHalfAnnulus r (2*r),
        nativeBoundaryHorizontal c φ.toReal (W (z.re,z.im)) = (z.re,z.im) ∧
        ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖) →
      let Q := fun z : ℂ => Real.log (physicalRadiusFlatDisplacement (W (z.re,z.im))) -
        Real.log (physicalRadiusFlatDisplacement (z.re,z.im)) + Real.log c
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r Q ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r Q ≤ K*r^2 := by
  let F := fun (d : ℝ) (φ : Real.Angle) =>
    horizontalRadiusLogChange (realizationCriticalParameter d) φ.toReal
  obtain ⟨R,b,B,_,hb,hB,hlog⟩ := criticalBranch_uniformNativeQuadratic_physical_holder F k
    hα hα1 (criticalBranch_horizontalRadiusLogChange_jets (k+1))
  obtain ⟨ε,hε,hu⟩ := criticalBranch_inverseChoice_halfAnnulus_holder (K := 4) (by norm_num) k α
  refine ⟨min b ε,B,by positivity,hB,?_⟩
  intro d hd hdhalf φ r hr hrt W c hw Q
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  have hv := hlog d hd hdhalf φ r hr (hrt.trans_le (min_le_left _ _))
  have he := hu d hd hdhalf φ r hr (hrt.trans_le (min_le_right _ _)) V W hv.2.2 hw
    (fun _ q => F d φ q)
  let S := complexHalfAnnulus r (2*r)
  let P := fun z : ℂ => F d φ (W (z.re,z.im))
  have hp : MemScaledHolder S k α r P := he.1.mp hv.1
  have hn : scaledHolderNorm S k α r P ≤ B*r^2 := he.2.symm.le.trans hv.2.1
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hz : H 0 = 0 := by
    simp [H,nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc hc1]
  have heq : EqOn P Q S := by
    intro z h
    have hx : (z.re,z.im) ≠ (0:ℝ × ℝ) := by
      intro hh
      exact (norm_pos_iff.mp (hr.trans_le h.1.1))
        (Complex.ext (congrArg Prod.fst hh) (congrArg Prod.snd hh))
    have hq : W (z.re,z.im) ≠ 0 := by
      intro hh
      have hg : H (W (z.re,z.im)) = (z.re,z.im) := (hw z h).1
      rw [hh,hz] at hg
      exact hx hg.symm
    exact horizontalRadiusLogChange_identity hc hq hx (hw z h).1
  exact ⟨hp.congr heq,(congrArg ENNReal.toReal
    (eScaledHolderNorm_congr S k α r heq)).symm.le.trans hn⟩


end SteklovLean.Realization.Finite
