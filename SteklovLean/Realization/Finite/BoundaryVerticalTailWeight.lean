module

public import SteklovLean.Realization.Finite.BoundaryCriticalHalfTailHolder
public import SteklovLean.Realization.Finite.BoundaryCriticalInverseUniqueness
public import SteklovLean.Realization.Finite.BoundaryVerticalModeWeight

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale ArticleHalfCorrectionBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Exact coefficient of the native angular tail after the vertical change. -/
def verticalTailWeight (c θ : ℝ) (w : ℝ × ℝ) : ℝ :=
  nativeBoundaryVerticalDenom c θ w * (2*c-radialW (Real.artanh c+w.1))

theorem criticalBranch_verticalTailWeight_linear (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ C : ℝ, 0 < R ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let Q := fun z : ℂ => verticalTailWeight c φ.toReal (W (z.re,z.im)) - c
      ∀ r : ℝ, 0 < r → r < δ →
        MemScaledHolder (complexHalfAnnulus r (2*r)) k α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r Q ≤ C*r ∧
        ∀ z ∈ complexHalfAnnulus r (2*r), H (W (z.re,z.im)) = (z.re,z.im) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖ := by
  obtain ⟨ε,A,hε,hA,hF⟩ := verticalModeWeight_uniform_through
    (fun c u => 2*c-radialW u) (by fun_prop) (k+1)
  obtain ⟨R,b,B,hR,hb,hB,hW⟩ := criticalBranch_physical_inverse_uniform_halfDisk_jets (k+1)
  let J := max B 1
  have hJ : 1 ≤ J := le_max_right _ _
  let N := ((k+1).factorial:ℝ)*A*J^(k+1)
  let K := (k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α)
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨R,min (b/3) (min (ε/9) 1),K*(8*A+N),hR,by positivity,by dsimp [K]; positivity,?_⟩
  intro d hd hdhalf φ c H D W Q r hr hrd
  have hc : 0 < c := by have h := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  let F := verticalTailWeight c φ.toReal
  have hf (q : ℝ × ℝ) (hq : q ∈ Metric.ball 0 ε) :
      ContDiffAt ℝ (k+1) F q ∧ ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j F q‖ ≤ A :=
    ⟨(hF q hq d hd hdhalf φ).1.of_le (by norm_cast; omega),(hF q hq d hd hdhalf φ).2⟩
  have hf0 : F 0 = c := by
    simp [F,verticalTailWeight,(nativeBoundaryVerticalDenom_jet hc hc1 φ.toReal).2.1,
      radialW_boundary hc hc1]
    ring
  have hval (q : ℝ × ℝ) (hq : q ∈ Metric.ball 0 ε) : ‖F q-c‖ ≤ A*‖q‖ := by
    have hder (y : ℝ × ℝ) (hy : y ∈ Metric.ball 0 ε) : ‖fderiv ℝ F y‖ ≤ A := by
      simpa only [norm_iteratedFDeriv_one] using (hf y hy).2 1 (by omega)
    have h := (convex_ball (0:ℝ × ℝ) ε).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hf y hy).1.differentiableAt (by norm_num)) hder (mem_ball_self hε) hq
    simpa only [hf0,sub_zero] using h
  let L : ℂ →L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    simpa [L,Prod.norm_def,Real.norm_eq_abs] using
      (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
  let V := W ∘ L
  let S := complexHalfAnnulus r (2*r)
  have hu : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  obtain ⟨hrb,hre,hr1⟩ := (show r < b/3 ∧ r < ε/9 ∧ r < 1 by simpa only [lt_min_iff] using hrd)
  have hLr (z : ℂ) (hz : z ∈ S) : ‖L z‖ ≤ 2*r :=
    (L.le_opNorm z).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hz.1.2)
  have hw (z : ℂ) (hz : z ∈ S) := hW d hd hdhalf φ (L z) (by
    rw [mem_closedBall,dist_zero_right]; linarith [hLr z hz])
  have hv (z : ℂ) (hz : z ∈ S) : ‖V z‖ ≤ 8*r :=
    (hw z hz).2.2.2.2.1.trans (by linarith [hLr z hz])
  have hvε (z : ℂ) (hz : z ∈ S) : V z ∈ Metric.ball 0 ε := by
    rw [mem_ball,dist_zero_right]; linarith [hv z hz]
  have hg (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) (F ∘ V) z :=
    (hf _ (hvε z hz)).1.comp z ((hw z hz).2.1.comp z L.contDiff.contDiffAt)
  have he : Q = F ∘ V - (fun _ => c) := rfl
  have hQ (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) Q z :=
    (hg z hz).sub contDiffAt_const
  have hj (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      r^j*‖iteratedFDerivWithin ℝ j Q S z‖ ≤ (8*A+N)*r := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hQ z hz).of_le (by exact_mod_cast hj)) hz]
    by_cases h0 : j = 0
    · subst j
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact (hval _ (hvε z hz)).trans (by nlinarith [mul_le_mul_of_nonneg_left (hv z hz) hA.le])
    rw [he,iteratedFDeriv_sub_apply ((hg z hz).of_le (by exact_mod_cast hj)) contDiffAt_const,
      iteratedFDeriv_const_of_ne h0,Pi.zero_apply,sub_zero]
    have hVj (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i V z‖ ≤ J^i := by
      have hp := finite_linear_pullback_jet_bound L i z
        ((hw z hz).2.1.of_le (by exact_mod_cast hij.trans hj))
      exact hp.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)).trans
        (((hw z hz).2.2.2.2.2 i (hij.trans hj)).trans
          ((le_max_left B 1).trans (le_self_pow₀ hJ (by omega)))))
    have hfz := hf _ (hvε z hz)
    have hcomp := norm_iteratedFDeriv_comp_finite_germs j
      (((hw z hz).2.1.comp z L.contDiff.contDiffAt).of_le (by exact_mod_cast hj))
      (hfz.1.of_le (by exact_mod_cast hj)) A J (fun i hi => hfz.2 i (hi.trans hj)) hVj
    have hn : (j.factorial:ℝ)*A*J^j ≤ N := by
      dsimp [N]
      gcongr
    have hp : r^j ≤ r := pow_le_of_le_one hr.le hr1.le h0
    exact (mul_le_mul hp (hcomp.trans hn) (norm_nonneg _) hr.le).trans (by nlinarith)
  have h := wide_halfAnnulus_scaled_holder_from_jets (u := Q) (k := k) (Λ := 2)
    (by norm_num) hα hα1 hr (by positivity : 0 ≤ (8*A+N)*r)
    (fun z hz => (hQ z hz).contDiffWithinAt) hj
  refine ⟨h.1,h.2.trans ?_,fun z hz => ⟨(hw z hz).1,(hw z hz).2.2.2.2.1⟩⟩
  dsimp [K]
  norm_num
  exact (mul_assoc _ _ _).symm.le

/-- Replacement of the entire weighted native angular term by the
literal physical tail, on either edge as well as in the interior. -/
theorem criticalBranch_verticalTail_physical_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ r : ℝ, 0 < r → r < t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      (∀ z ∈ complexHalfAnnulus r (2*r),
        nativeBoundaryHorizontal c φ.toReal (W (z.re,z.im)) = (z.re,z.im) ∧
        ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖) →
      let Q := fun z : ℂ => verticalTailWeight c φ.toReal (W (z.re,z.im)) *
        boundaryPoleNativeHalfTail 1 (W (z.re,z.im)) - boundaryPoleNativeHalfTail 1 (z.re,z.im)
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r Q ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r Q ≤ K*r^2 := by
  obtain ⟨R,s,A,_,hs,hA,hweight⟩ := criticalBranch_verticalTailWeight_linear k hα hα1
  obtain ⟨U,b,B,_,hb,hB,htail⟩ := criticalBranch_physical_halfTail_comparison_holder k hα hα1
  obtain ⟨C,hC,hflat⟩ := boundaryPoleNativeHalfTail_complex_closed_holder k hα hα1
  obtain ⟨ε,hε,hu⟩ := criticalBranch_inverseChoice_halfAnnulus_holder (K := 4) (by norm_num) k α
  let J := (2:ℝ)^(2*(k+1)) * (chartProductConstant k : ℝ)
  have hJ : 0 < J := by
    have hp : 0 < (chartProductConstant k : ℝ) := by exact_mod_cast chartProductConstant_pos k
    dsimp [J]
    positivity
  refine ⟨min (min s b) (min ε 1),J*A*(2*(B+C))+B,by positivity,by positivity,?_⟩
  intro d hd hdhalf φ r hr hrt W c hw Q
  obtain ⟨⟨hrs,hrb⟩,hre,hr1⟩ := (show (r < s ∧ r < b) ∧ r < ε ∧ r < 1 by
    simpa only [lt_min_iff] using hrt)
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun (a : ℝ) (x : ℝ × ℝ) =>
    invFunOn (fun w => w+D w) (Metric.ball 0 a) (c⁻¹ • x)
  let S := complexHalfAnnulus r (2*r)
  let F := fun z : ℂ => verticalTailWeight c φ.toReal (W (z.re,z.im)) - c
  let G := fun z : ℂ => boundaryPoleNativeHalfTail 1 (W (z.re,z.im))
  let T := fun z : ℂ => boundaryPoleNativeHalfTail 1 (z.re,z.im)
  let E := fun z : ℂ => boundaryPoleNativeHalfTail c (W (z.re,z.im)) - T z
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have ha := hweight d hd hdhalf φ r hr hrs
  have he := hu d hd hdhalf φ r hr hre (V R) W ha.2.2 hw
    (fun _ q => verticalTailWeight c φ.toReal q-c)
  have hf : MemScaledHolder S k α r F := he.1.mp ha.1
  have hfn : scaledHolderNorm S k α r F ≤ A*r := he.2.symm.le.trans ha.2.1
  have ht := htail d hd hdhalf φ r hr hrb
  have he' := hu d hd hdhalf φ r hr hre (V U) W ht.2.2 hw
    (fun z q => boundaryPoleNativeHalfTail c q - T z)
  have hm : MemScaledHolder S k α r E := he'.1.mp ht.1
  have hn : scaledHolderNorm S k α r E ≤ B*r^2 := he'.2.symm.le.trans ht.2.1
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hid : G = c⁻¹ • (E+T) := by
    funext z
    simp only [G,E,Pi.smul_apply,Pi.add_apply,smul_eq_mul,sub_add_cancel,
      boundaryPoleNativeHalfTail,edgeCorrection]
    field_simp
  have hflat' := hflat r hr
  have hsum : MemScaledHolder S k α r (E+T) := hm.add hflat'.1 huniq
  have hg : MemScaledHolder S k α r G := by rw [hid]; exact hsum.const_smul huniq _
  have hgn : scaledHolderNorm S k α r G ≤ 2*(B+C)*r := by
    rw [hid,scaledHolderNorm_smul S huniq hsum,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hci : c⁻¹ ≤ 2 := by rw [inv_eq_one_div]; exact (div_le_iff₀ hc0).mpr (by linarith)
    have hbn := (scaledHolderNorm_add_le huniq hm hflat'.1).trans (add_le_add hn hflat'.2)
    exact (mul_le_mul hci hbn ENNReal.toReal_nonneg (by norm_num)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) hB.le])
  have heq : Q = (fun z => F z * G z) + E := by
    funext z
    simp only [Q,F,G,E,T,Pi.add_apply,boundaryPoleNativeHalfTail,edgeCorrection]
    ring
  rw [heq]
  obtain ⟨hp,hpn⟩ := complexHalfAnnulus_scaled_mul hr k hf hg
  have hp' := hpn.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfn hJ.le) hgn
    ENNReal.toReal_nonneg (by positivity))
  exact ⟨hp.add hm huniq,(scaledHolderNorm_add_le huniq hp hm).trans
    ((add_le_add hp' hn).trans (by apply le_of_eq; ring))⟩


end SteklovLean.Realization.Finite
