module

public import SteklovLean.Realization.Finite.BoundaryVerticalPoleJet

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The exact coefficient of the native logarithm after multiplication
by the vertical denominator. -/
def verticalPoleLogCoeff (c θ : ℝ) (q : ℝ × ℝ) : ℝ :=
  nativeBoundaryVerticalDenom c θ q *
    (1+(2*c-radialW (Real.artanh c+q.1))*q.1)

theorem verticalPoleLogCoeff_jet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    verticalPoleLogCoeff c θ 0 = 1 ∧
    HasFDerivAt (verticalPoleLogCoeff c θ) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
  obtain ⟨_,hv,hv'⟩ := nativeBoundaryVerticalDenom_jet hc hc1 θ
  have hr := (radialW_derivative (Real.artanh c+(0:ℝ × ℝ).1)).comp_hasFDerivAt (0:ℝ × ℝ)
    ((hasFDerivAt_const (𝕜 := ℝ) (Real.artanh c) 0).add (hasFDerivAt_fst (𝕜 := ℝ) (p := 0)))
  have h := hv'.mul (((hr.const_sub (2*c)).mul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ)))).const_add 1)
  refine ⟨by simp [verticalPoleLogCoeff,hv],?_⟩
  convert h using 1
  · funext q; rfl
  apply ContinuousLinearMap.ext
  intro q
  simp [hv,radialW_boundary hc hc1,smul_eq_mul]
  ring

/-- Sharp quadratic estimate for a smooth mode on any admissible inverse,
before multiplication by the singular logarithm. -/
theorem verticalSmoothMode_affine_on_inverse
    (A : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => A y.1 y.2))
    (F : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 5 F)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      let P := fun x => verticalModeWeight A d φ (W x) * F (W x)
      (∀ x ∈ T, nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivWithinAt P L T 0 ∧
      ∀ r : ℝ, 0 < r → r < δ/8 →
        let Q := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2 := by
  obtain ⟨R,b,B,_,hb,hB,hs⟩ := verticalModeWeight_smooth_centered_holder A ha F hf hα hα1
  obtain ⟨ε,hε,huniq⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨min b (ε/2),B,by positivity,hB,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c T P hw
  obtain ⟨hdb,hde⟩ := le_min_iff.mp hdt
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let Y := fun x => verticalModeWeight A d φ (V x) * F (V x)
  let U := Metric.closedBall (0:ℝ × ℝ) b ∩ {x | 0 ≤ x.1}
  obtain ⟨hv,hY,hbound⟩ := hs d hd hdhalf φ
  have heq : EqOn P Y T := by
    intro x hx
    have hx' : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
    have h1 := hw x hx
    have h2 := hv x (closedBall_subset_closedBall hdb hx.1)
    have he : W x = V x := huniq d hd hdhalf φ x (W x) (V x) (by linarith)
      h1.2 h2.2.1 h1.1 h2.1
    exact congrArg (fun q => verticalModeWeight A d φ q * F q) he
  have ht : (0:ℝ × ℝ) ∈ T := by simp [T,hδ.le]
  have hsub : T ⊆ U := fun _ hx => ⟨closedBall_subset_closedBall hdb hx.1,hx.2⟩
  let L := fderivWithin ℝ Y U 0
  have hy : HasFDerivWithinAt Y L U 0 :=
    ((hY 0 (hsub ht)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  refine ⟨L,(hy.mono hsub).congr' heq ht,?_⟩
  intro r hr hrδ Q
  let S := complexHalfAnnulus r (2*r)
  let G := fun z : ℂ => Y (z.re,z.im)-(Y 0+L (z.re,z.im))
  have he : EqOn G Q S := by
    intro z hz
    have hx : (z.re,z.im) ∈ T := by
      refine ⟨?_,hz.2⟩
      rw [mem_closedBall,dist_zero_right]
      have hh : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
        simpa [Prod.norm_def,Real.norm_eq_abs] using
          (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
      linarith [hz.1.2]
    dsimp only [G,Q]
    rw [heq hx,heq ht]
  have hh := hbound r hr (by linarith)
  exact ⟨hh.1.congr he,(congrArg ENNReal.toReal
    (eScaledHolderNorm_congr S 4 α r he)).symm.le.trans hh.2⟩

theorem criticalBranch_verticalPoleLogCoeff_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      (∀ x ∈ T, nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ r : ℝ, 0 < r → r < δ/8 →
        let Q := fun z : ℂ => verticalPoleLogCoeff c φ.toReal (W (z.re,z.im)) - 1
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2 := by
  obtain ⟨t,B,ht,hB,hv⟩ := verticalSmoothMode_affine_on_inverse (fun _ _ => 1)
    contDiff_const (fun _ => 1) contDiff_const hα hα1
  let A := fun c u : ℝ => 2*c-radialW u
  obtain ⟨s,C,hs,hC,ha⟩ := verticalSmoothMode_affine_on_inverse A
    (by unfold A; fun_prop) Prod.fst contDiff_fst hα hα1
  obtain ⟨ε,hε,hside⟩ := criticalBranch_nativeBoundary_uniform_sides
  refine ⟨min (min t s) (ε/8),B+C,by positivity,by positivity,?_⟩
  intro d hd hdhalf φ δ hδ hmin W c T hw
  obtain ⟨hdt,hsmall⟩ := le_min_iff.mp hmin
  obtain ⟨L,hL,h₁⟩ := hv d hd hdhalf φ δ hδ (hdt.trans (min_le_left _ _)) W hw
  obtain ⟨M,hM,h₂⟩ := ha d hd hdhalf φ δ hδ (hdt.trans (min_le_right _ _)) W hw
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  obtain ⟨hval,hjet⟩ := verticalPoleLogCoeff_jet (by linarith : 0 < c) hc1 φ.toReal
  have h0 : (0:ℝ × ℝ) ∈ T := by simp [T,hδ.le]
  have hb : ∀ x ∈ T, 0 ≤ (W x).1 ∧ ‖W x‖ ≤ 4*‖x‖ := by
    intro x hx
    obtain ⟨he,hn⟩ := hw x hx
    have hx' : ‖x‖ ≤ δ := by simpa [mem_closedBall,dist_zero_right] using hx.1
    have hmem : W x ∈ Metric.ball 0 ε := by rw [mem_ball,dist_zero_right]; linarith
    refine ⟨(hside d hd hdhalf φ (W x) hmem).1.mp ?_,hn⟩
    change 0 ≤ (nativeBoundaryHorizontal c φ.toReal (W x)).1
    rw [he]
    exact hx.2
  obtain ⟨hw0,hder⟩ := halfDisk_zero_jet_pullback h0 hjet.hasFDerivWithinAt hb
  let P := fun x => verticalModeWeight (fun _ _ => 1) d φ (W x) * 1
  let G := fun x => verticalModeWeight A d φ (W x) * (W x).1
  have he : P+G = verticalPoleLogCoeff c φ.toReal ∘ W := by
    funext x
    simp [P,G,A,verticalModeWeight,verticalPoleLogCoeff,c]
    ring
  have hsum : HasFDerivWithinAt (P+G) (L+M) T 0 := hL.add hM
  rw [he] at hsum
  have hu := nativeClosedHalfDisk_uniqueDiffOn hδ 0 h0
  have hl : L+M = 0 := (hsum.fderivWithin hu).symm.trans (hder.fderivWithin hu)
  intro r hr hrδ Q
  let S := complexHalfAnnulus r (2*r)
  let Y := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
  let Z := fun z : ℂ => G (z.re,z.im)-(G 0+M (z.re,z.im))
  have eq : Q = Y+Z := by
    funext z
    have h := congrFun he (z.re,z.im)
    have h' := congrFun he 0
    simp only [Pi.add_apply,Function.comp_apply,hw0,hval] at h h'
    have h'' := DFunLike.congr_fun hl (z.re,z.im)
    simp only [add_apply,zero_apply] at h''
    simp only [Q,Y,Z,Pi.add_apply]
    linarith
  have hs' : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have h1 := h₁ r hr hrδ
  have h2 := h₂ r hr hrδ
  rw [eq]
  exact ⟨h1.1.add h2.1 hs',(scaledHolderNorm_add_le hs' h1.1 h2.1).trans
    ((add_le_add h1.2 h2.2).trans (by apply le_of_eq; ring))⟩


end SteklovLean.Realization.Finite
