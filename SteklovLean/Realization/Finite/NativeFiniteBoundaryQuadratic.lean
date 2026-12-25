module

public import SteklovLean.Realization.Finite.ActualAnnulusFieldBoundary
public import SteklovLean.Realization.Finite.BoundaryFiniteHalfGapForce
public import SteklovLean.Realization.Finite.BoundarySeparatedPoleJet
public import SteklovLean.Realization.Finite.InteriorBoundaryQuadraticModes

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The sum of the actual interior pole fields in a common native boundary
chart, with the original weights. -/
def nativeInteriorBoundarySum {c : ℝ} {I : Type*} [Fintype I]
    (θ : AddCircle (2*Real.pi)) (p : I → InteriorCylinderPole c) (a : I → ℝ)
    (w : ℝ × ℝ) : ℝ :=
  if hw : 0 ≤ w.1 then
    ∑ i, a i*interiorCylinderPoleFieldExtension c (p i)
      (⟨Real.artanh c+w.1,show Real.artanh c ≤ Real.artanh c+w.1 from le_add_of_nonneg_right hw⟩,
        θ+(w.2 : AddCircle (2*Real.pi)))
  else 0

/-- A finite weighted family of the true interior pole pullbacks has a
quadratic joint boundary expansion with the summed genuine first jet. -/
theorem finiteInteriorPoles_boundary_explicit_quadratic {c : ℝ} {I : Type*}
    [Fintype I] (hc : 0 < c) (hc1 : c < 1)
    (p : I → InteriorCylinderPole c) (ψ a : I → ℝ) :
    (fun w : ℝ × ℝ => (∑ i, a i*interiorCylinderPolePullback c (p i)
        (Real.artanh c+w.1) (ψ i+w.2)) -
      (∑ i, a i*interiorCylinderPolePullback c (p i) (Real.artanh c) (ψ i)) -
      c*(∑ i, a i*interiorCylinderPolePullback c (p i) (Real.artanh c) (ψ i))*w.1 -
      (∑ i, a i*deriv (fun y => interiorCylinderPolePullback c (p i) (Real.artanh c) y) (ψ i))*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => ‖w‖^2) := by
  classical
  let E : I → ℝ × ℝ → ℝ := fun i w => a i*(interiorCylinderPolePullback c (p i)
      (Real.artanh c+w.1) (ψ i+w.2)-interiorCylinderPolePullback c (p i) (Real.artanh c) (ψ i)-
      c*interiorCylinderPolePullback c (p i) (Real.artanh c) (ψ i)*w.1-
      deriv (fun y => interiorCylinderPolePullback c (p i) (Real.artanh c) y) (ψ i)*w.2)
  have he (i : I) : E i =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => ‖w‖^2) := by
    exact (interiorPolePullback_boundary_explicit_quadratic hc hc1 (p i) (ψ i)).const_mul_left (a i)
  have hsum := IsBigO.sum (s := Finset.univ) (fun i _ => he i)
  apply hsum.congr_left
  intro w
  simp only [Finset.sum_apply,E,mul_sub,Finset.sum_sub_distrib]
  have hcross : (∑ i, a i*(c*interiorCylinderPolePullback c (p i) (Real.artanh c) (ψ i)*w.1)) =
      (c*(∑ i, a i*interiorCylinderPolePullback c (p i) (Real.artanh c) (ψ i)))*w.1 := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hcross]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- On the physical half-cylinder, canonical angular differences identify
the finite pullback sum with the original interior-source field. -/
theorem nativeInteriorBoundarySum_explicit_quadratic {c : ℝ} {I : Type*}
    [Fintype I] (hc : 0 < c) (hc1 : c < 1)
    (θ : AddCircle (2*Real.pi)) (p : I → InteriorCylinderPole c) (a : I → ℝ) :
    let ψ : I → ℝ := fun i => Real.Angle.toReal (θ-(p i).1.2)
    (fun w : ℝ × ℝ => nativeInteriorBoundarySum (c := c) θ p a w - nativeInteriorBoundarySum (c := c) θ p a 0 -
      c*nativeInteriorBoundarySum (c := c) θ p a 0*w.1 -
      (∑ i, a i*deriv (fun y => interiorCylinderPolePullback c (p i) (Real.artanh c) y) (ψ i))*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => ‖w‖^2) := by
  classical
  dsimp only
  let ψ : I → ℝ := fun i => Real.Angle.toReal (θ-(p i).1.2)
  have hphase (i : I) : (p i).1.2+(ψ i : AddCircle (2*Real.pi)) = θ := by
    have he : ((Real.Angle.toReal ((θ : Real.Angle)-((p i).1.2 : Real.Angle)) : ℝ) : AddCircle (2*Real.pi)) = θ-(p i).1.2 := Real.Angle.coe_toReal _
    dsimp [ψ]
    rw [he]
    abel
  have hval (w : ℝ × ℝ) (hw : 0 ≤ w.1) : nativeInteriorBoundarySum (c := c) θ p a w =
      ∑ i, a i*interiorCylinderPolePullback c (p i) (Real.artanh c+w.1) (ψ i+w.2) := by
    rw [nativeInteriorBoundarySum,dif_pos hw]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [interiorCylinderPolePullback, dite_eq_left (show Real.artanh c ≤ Real.artanh c+w.1 by linarith)]
    congr 1
    apply Prod.ext
    · exact Subtype.ext rfl
    · change θ+(w.2 : AddCircle (2*Real.pi)) = (p i).1.2+((ψ i+w.2 : ℝ) : AddCircle (2*Real.pi))
      rw [AddCircle.coe_add,← add_assoc,hphase]
  have hzero := hval 0 (by norm_num)
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero] at hzero
  have h := finiteInteriorPoles_boundary_explicit_quadratic hc hc1 p ψ a
  apply h.congr'
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← hval w hw,← hzero]
  · exact Filter.Eventually.of_forall (fun _ => rfl)


/-- The original finite field in a common native chart, extended by zero
only outside the physical half-cylinder. -/
def nativeSeparatedFiniteField {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (θ : AddCircle (2*Real.pi)) (p : I → InteriorCylinderPole c)
    (v : J → AddCircle (2*Real.pi)) (a : I → ℝ) (z : J → ℝ) (b : ℝ)
    (w : ℝ × ℝ) : ℝ :=
  if hw : 0 ≤ w.1 then articleNativeFiniteField p v a z b
    (⟨Real.artanh c+w.1,show Real.artanh c ≤ Real.artanh c+w.1 from le_add_of_nonneg_right hw⟩,
      θ+(w.2 : AddCircle (2*Real.pi))) else 0

/-- Exact decomposition of the actual finite field on its physical carrier. -/
theorem nativeSeparatedFiniteField_eq_parts {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (θ : AddCircle (2*Real.pi)) (p : I → InteriorCylinderPole c)
    (v : J → AddCircle (2*Real.pi)) (a : I → ℝ) (z : J → ℝ) (b : ℝ)
    (w : ℝ × ℝ) (hw : 0 ≤ w.1) :
    nativeSeparatedFiniteField θ p v a z b w = b*upsilon c (Real.artanh c+w.1) +
      nativeInteriorBoundarySum θ p a w + nativeSeparatedBoundarySum (c := c) θ v z w := by
  simp [nativeSeparatedFiniteField,nativeInteriorBoundarySum,nativeSeparatedBoundarySum,
    articleNativeFiniteField,hw]


/-- An explicit quadratic-log expansion on the physical half-chart gives
its genuine one-sided Fréchet derivative. -/
theorem halfChart_hasFDerivWithinAt_of_quadratic_log {F : ℝ × ℝ → ℝ} {A B : ℝ}
    (h : (fun w : ℝ × ℝ => F w-F 0-A*w.1-B*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
        (fun w => (1+|Real.log ‖w‖|)*‖w‖^2)) :
    HasFDerivWithinAt F
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ)
      {w : ℝ × ℝ | 0 ≤ w.1} 0 := by
  let W : ℝ × ℝ → ℝ := fun w => (1+|Real.log ‖w‖|)*‖w‖^2
  have hw0 : W 0 = 0 := by simp [W]
  have hb : ∀ᶠ w : ℝ × ℝ in 𝓝 0, |W w| ≤ (1:ℝ)*(1+|Real.log ‖w-0‖|)*‖w-0‖^2 := by
    filter_upwards [] with w
    have hw : 0 ≤ W w := by dsimp [W]; positivity
    simp [W,abs_of_nonneg hw]
  have hd := hasFDerivAt_zero_of_quadratic_log_bound (show (0:ℝ) ≤ 1 by norm_num) hw0 hb
  have hl : W =o[𝓝 (0:ℝ × ℝ)] (fun w => w) := by
    simpa only [hw0,sub_zero,zero_apply] using hd.isLittleO
  have hsmall := h.trans_isLittleO (hl.mono
    (show 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0) ≤ 𝓝 (0:ℝ × ℝ) from nhdsWithin_le_nhds))
  have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
  rw [hp] at hsmall
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  simpa [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,sub_zero,
    sub_sub,add_assoc] using hsmall


/-- The actual vertical-chart denominator, written in the native chart at a
marked boundary point. -/
def nativeBoundaryVerticalDenom (c θ : ℝ) (w : ℝ × ℝ) : ℝ :=
  sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c+w.1) (θ+w.2))

/-- At the marked center the denominator has value one and differential
minus c times the native normal coordinate. -/
theorem nativeBoundaryVerticalDenom_jet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ 2 (nativeBoundaryVerticalDenom c θ) 0 ∧
    nativeBoundaryVerticalDenom c θ 0 = 1 ∧
    HasFDerivAt (nativeBoundaryVerticalDenom c θ)
      ((-c) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
  let D := nativeBoundaryVerticalDenom c θ
  have hq : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => (Real.artanh c+w.1,θ+w.2)) 0 := by fun_prop
  have hchart : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => articleActualAnnulusChart c θ 0 q.1 q.2)
      ((fun w : ℝ × ℝ => (Real.artanh c+w.1,θ+w.2)) 0) := by
    simpa using (articleActualAnnulusChart_contDiffAt_center hc hc1 θ 0).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  have hD : ContDiffAt ℝ 2 D 0 := by
    change ContDiffAt ℝ 2 (fun w : ℝ × ℝ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 (Real.artanh c+w.1) (θ+w.2))) 0
    have h := (sphereChartDenom_contDiff.of_le (show (2:ℕ∞ω) ≤ ω by simp)).contDiffAt.comp 0 (hchart.comp 0 hq)
    simpa only [Function.comp_def] using h
  have hD0 : D 0 = 1 := by simp [D,nativeBoundaryVerticalDenom,articleActualAnnulusChart_center hc hc1,sphereChartDenom]
  have hn : HasDerivAt (fun t : ℝ => D (t,0)) (-c) 0 := by
    have hbase : HasDerivAt (fun t : ℝ => sphereChartDenom (articleActualAnnulusChart c θ 0 t θ))
        (-c) ((fun t : ℝ => Real.artanh c+t) 0) := by
      simpa using articleActualAnnulusChart_denom_time_derivative hc hc1 θ
    have hh := hbase.comp (h := fun t : ℝ => Real.artanh c+t) 0
      ((hasDerivAt_id (0:ℝ)).const_add (Real.artanh c))
    simpa [D,nativeBoundaryVerticalDenom,Function.comp_def] using hh
  have ht : HasDerivAt (fun t : ℝ => D (0,t)) 0 0 := by
    have hbase : HasDerivAt (fun t : ℝ => sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c) t))
        0 ((fun t : ℝ => θ+t) 0) := by
      simpa using articleActualAnnulusChart_denom_angle_derivative hc hc1 θ
    have hh := hbase.comp (h := fun t : ℝ => θ+t) 0
      ((hasDerivAt_id (0:ℝ)).const_add θ)
    simpa [D,nativeBoundaryVerticalDenom,Function.comp_def] using hh
  have hF := hD.differentiableAt (by norm_num) |>.hasFDerivAt
  have hL1 : fderiv ℝ D 0 (1,0) = -c := by
    have hline : HasDerivAt (fun t : ℝ => ((t,0):ℝ × ℝ)) (1,0) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    have hF' : HasFDerivAt D (fderiv ℝ D 0) ((fun t : ℝ => ((t,0):ℝ × ℝ)) 0) := by
      have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
      change HasFDerivAt D (fderiv ℝ D 0) (0,0)
      rw [hp]
      exact hF
    exact (hF'.comp_hasDerivAt (f := fun t : ℝ => ((t,0):ℝ × ℝ)) 0 hline).unique hn
  have hL2 : fderiv ℝ D 0 (0,1) = 0 := by
    have hline : HasDerivAt (fun t : ℝ => ((0,t):ℝ × ℝ)) (0,1) 0 := by
      exact (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
    have hF' : HasFDerivAt D (fderiv ℝ D 0) ((fun t : ℝ => ((0,t):ℝ × ℝ)) 0) := by
      have hp : ((0,0):ℝ × ℝ) = 0 := by ext <;> rfl
      change HasFDerivAt D (fderiv ℝ D 0) (0,0)
      rw [hp]
      exact hF
    exact (hF'.comp_hasDerivAt (f := fun t : ℝ => ((0,t):ℝ × ℝ)) 0 hline).unique ht
  refine ⟨hD,hD0,?_⟩
  apply hF.congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = w.1 • ((1,0):ℝ × ℝ)+w.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add,map_smul,map_smul,hL1,hL2]
  simp [smul_eq_mul]
  ring

/-- Multiplication by the actual vertical denominator cancels a Robin
normal first jet without changing a quadratic-log remainder. -/
theorem nativeBoundaryVerticalDenom_mul_robin_expansion {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) {F : ℝ × ℝ → ℝ} {β : ℝ}
    (hF : (fun w : ℝ × ℝ => F w-F 0-c*F 0*w.1-β*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
        (fun w => (1+|Real.log ‖w‖|)*‖w‖^2)) :
    (fun w : ℝ × ℝ => nativeBoundaryVerticalDenom c θ w*F w-F 0-β*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
        (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
  let D := nativeBoundaryVerticalDenom c θ
  let M : ℝ × ℝ → ℝ := fun w => F 0+c*F 0*w.1+β*w.2
  let W : ℝ × ℝ → ℝ := fun w => (1+|Real.log ‖w‖|)*‖w‖^2
  obtain ⟨hD,hD0,hDder⟩ := nativeBoundaryVerticalDenom_jet hc hc1 θ
  have hM : ContDiff ℝ 2 M := by dsimp [M]; fun_prop
  have hMder : HasFDerivAt M
      ((c*F 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
    have hh := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_mul (c*F 0)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_mul β)).const_add (F 0)
    simpa only [M,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc] using hh
  have hPder : HasFDerivAt (fun w => D w*M w) (β • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
    have hh := hDder.mul hMder
    apply hh.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    simp [D,M,hD0,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hP : ContDiffAt ℝ 2 (fun w => D w*M w) 0 := hD.mul hM.contDiffAt
  have hdom : (fun w : ℝ × ℝ => ‖w‖^2) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] W := by
    apply IsBigO.of_bound 1
    filter_upwards [] with w
    have hh : ‖w‖^2 ≤ (1+|Real.log ‖w‖|)*‖w‖^2 := by
      nlinarith [mul_nonneg (abs_nonneg (Real.log ‖w‖)) (sq_nonneg ‖w‖)]
    simpa [W,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1+|Real.log ‖w‖| by positivity)] using hh
  have hdom' : (fun w : ℝ × ℝ => ‖w-(0:ℝ × ℝ)‖^2) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] W := by
    simpa only [sub_zero] using hdom
  have hPT := ((BridgeScale.chart_quadratic_taylor hP).mono
    (show 𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0) ≤ 𝓝 (0:ℝ × ℝ) from nhdsWithin_le_nhds)).trans hdom'
  have hPexp : (fun w => D w*M w-F 0-β*w.2) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] W := by
    rw [hPder.fderiv] at hPT
    apply hPT.congr_left
    intro w
    dsimp [M]
    simp [D,hD0,smul_eq_mul]
  have hDbound : D =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun _ => (1:ℝ)) := by
    have hnear : ∀ᶠ w : ℝ × ℝ in 𝓝 0, |D w-1| < 1 := by
      have hcont : ContinuousAt D 0 := hD.continuousAt
      have hh : ∀ᶠ w : ℝ × ℝ in 𝓝 0, D w ∈ Ioo (0:ℝ) 2 :=
        hcont.tendsto (by simpa [D,hD0] using (Ioo_mem_nhds (show (0:ℝ)<1 by norm_num) (show (1:ℝ)<2 by norm_num)))
      filter_upwards [hh] with w hw
      rw [abs_lt]
      constructor <;> linarith [hw.1,hw.2]
    apply IsBigO.of_bound 2
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with w hw
    have hh := abs_le.mp (le_of_lt hw)
    simp only [Real.norm_eq_abs,norm_one,mul_one]
    rw [abs_le]
    constructor <;> linarith
  have hF' : (fun w => F w-M w) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] W := by
    apply hF.congr_left
    intro w
    dsimp [M]
    ring
  have hprod : (fun w => D w*(F w-M w)) =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] W := by
    simpa [W] using hDbound.mul hF'
  have hsum := hprod.add hPexp
  apply hsum.congr_left
  intro w
  dsimp [D]
  ring


end SteklovLean.Realization.Finite


