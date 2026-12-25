module

public import SteklovLean.Realization.Finite.ArticleForcedCoreImmersion

@[expose] public section

/-! Full bridges with both first harmonics on the angular quotient.
The real lift is used only to compute the differential in angular charts. -/
noncomputable section
open Set Topology Filter
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

def fullPoint (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × Real.Angle) :=
  articleFullBridgeMap a k B p +
    (forceW χ p.1 * (4*Real.pi*a*(b*p.2.cos+c*p.2.sin))) • articleBridgeNormal p.1 p.2

def fullRadius (χ : ℝ → ℝ) (a k b c : ℝ) (p : ℝ × Real.Angle) :=
  articleFullBridgeRadialCoefficient a k p.1 p.2 -
    forceW χ p.1 * (4*Real.pi*a*(b*p.2.cos+c*p.2.sin)) / Real.cosh p.1

def fullLift (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  fullPoint χ a k b c B (p.1,p.2)

theorem fullLift_eq (χ : ℝ → ℝ) (a k b c s φ : ℝ) (B : ℝ → ℝ → ℝ) :
    fullLift χ a k b c B (s,φ) =
      articleFullBridgeMap a k B (s,φ) + forceVector χ a b c s φ := by
  simp [fullLift,fullPoint,forceVector,forceHeight,forceAngle]

theorem fullRadius_coe (χ : ℝ → ℝ) (a k b c s φ : ℝ) :
    fullRadius χ a k b c (s,φ) = forcedRadius false χ a k b c φ s := by
  simp [fullRadius,forcedRadius,rawRadius,forceHeight,forceAngle]

theorem full_horizontal (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    fullLift χ a k b c B p 0 = forcedRadius false χ a k b c p.2 p.1 * Real.cos p.2 ∧
    fullLift χ a k b c B p 1 = forcedRadius false χ a k b c p.2 p.1 * Real.sin p.2 := by
  rcases p with ⟨s,φ⟩
  rw [fullLift_eq]
  exact forced_horizontal false χ a k b c B s φ

theorem full_vertical (χ : ℝ → ℝ) (a k b c s φ : ℝ) (B : ℝ → ℝ → ℝ) :
    fullLift χ a k b c B (s,φ) 2 =
      a*s + Function.uncurry B (ray φ (a*Real.cosh s)) +
      (a*Real.cosh s-forcedRadius false χ a k b c φ s)*Real.sinh s := by
  rw [fullLift_eq]
  simp only [articleFullBridgeMap,forceVector,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    articleBridgeCatenoid_coord0,articleBridgeCatenoid_coord1,articleBridgeCatenoid_coord2,
    articleBridgeVerticalAxis_coord2,articleBridgeNormal_coord2,Real.Angle.cos_coe,
    Real.Angle.sin_coe,ray,Function.uncurry,forcedRadius,rawRadius,Bool.false_eq_true,
    ite_false,articleFullBridgeRadialCoefficient,Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos s).ne']
  ring

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c s R α : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0) (hw : a*Real.cosh s < R)

include hc he hs hn hm ha hk hb in
theorem full_deviation (s φ : ℝ) :
    |forcedRadius false χ a k b c φ s - a*Real.cosh s| ≤ a/2 := by
  unfold forcedRadius
  rw [sub_right_comm]
  refine ((abs_sub _ _).trans (add_le_add (raw_radius_error false a k s φ (by simp))
    (force_radial_shift hc he hs hn hm ha b c s φ))).trans ?_
  have hk' : a*(10+|k|/4) ≤ 1/4 := by nlinarith [abs_nonneg k]
  linarith [mul_le_mul_of_nonneg_left hk' ha.le,mul_le_mul_of_nonneg_left hb ha.le]

include hc ha hB hw in
theorem fullLift_regular (k b c φ : ℝ) :
    ContDiffAt ℝ 6 (fullLift χ a k b c B) (s,φ) := by
  let P := fun p : ℝ × ℝ => ray p.2 (a*Real.cosh p.1)
  have hP : ContDiff ℝ 6 P := by unfold P ray; fun_prop
  have hp : P (s,φ) ∈ Metric.ball (0 : ℝ × ℝ) R := by
    rw [Metric.mem_ball,dist_zero_right]
    refine lt_of_le_of_lt ((norm_prod_le_iff).mpr ?_) hw
    simp only [P,ray,Real.norm_eq_abs,abs_mul,abs_of_pos ha,abs_of_pos (Real.cosh_pos _)]
    exact ⟨mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _),
      mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)⟩
  have hbg : ContDiffAt ℝ 6 (Function.uncurry B ∘ P) (s,φ) :=
    ((hB.2.2.2.1 _ hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).comp _ hP.contDiffAt
  let r := fun p : ℝ × ℝ => forcedRadius false χ a k b c p.2 p.1
  have hR : ContDiff ℝ 6 r := (forced_radius_smooth hc false a k b c).of_le (by simp)
  have hcoord : ContDiffAt ℝ 6 (fun p : ℝ × ℝ => fun i : Fin 3 =>
      fullLift χ a k b c B p i) (s,φ) := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ 6 (fun p => fullLift χ a k b c B p 0) (s,φ)
      simp only [fun p => (full_horizontal χ a k b c B p).1]
      exact (hR.mul (Real.contDiff_cos.comp contDiff_snd)).contDiffAt
    · change ContDiffAt ℝ 6 (fun p => fullLift χ a k b c B p 1) (s,φ)
      simp only [fun p => (full_horizontal χ a k b c B p).2]
      exact (hR.mul (Real.contDiff_sin.comp contDiff_snd)).contDiffAt
    · change ContDiffAt ℝ 6 (fun p : ℝ × ℝ => fullLift χ a k b c B (p.1,p.2) 2) (s,φ)
      simp only [full_vertical]
      exact ((contDiffAt_const.mul contDiffAt_fst).add hbg).add
        (((contDiffAt_const.mul (Real.contDiff_cosh.comp contDiff_fst).contDiffAt).sub
          hR.contDiffAt).mul (Real.contDiff_sinh.comp contDiff_fst).contDiffAt)
  exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp (s,φ) hcoord

include hc he hs hn hm ha hk hb hB hM hz hw in
theorem fullLift_immersion (φ : ℝ) :
    Function.Injective (fderiv ℝ (fullLift χ a k b c B) (s,φ)) := by
  have h := abs_le.mp (full_deviation hc he hs hn hm ha hk hb s φ)
  apply polar_immersion (r := fun p => forcedRadius false χ a k b c p.2 p.1)
    ((forced_radius_smooth hc false a k b c).differentiable (by simp))
    (full_horizontal χ a k b c B)
    ((fullLift_regular hc ha B hB hw k b c φ).differentiableAt (by norm_num))
  · change 0 < forcedRadius false χ a k b c φ s
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  intro hr
  exact lt_trans (by positivity) (stationary_polar_height ha B hB hM hz hw _ _ (φ := φ)
    (fun t => full_vertical χ a k b c t φ B) h.2 hr)

/-- The radial cut in the cylinder, with no angular seam. -/
def fullDomain (χ : ℝ → ℝ) (a k b c ρ : ℝ) :=
  {p : ℝ × Real.Angle | fullRadius χ a k b c p ≤ ρ}

def fullCoreMap (χ : ℝ → ℝ) (a k b c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (p : fullDomain χ a k b c ρ) := fullPoint χ a k b c B p.val

attribute [local fun_prop] Real.Angle.continuous_cos Real.Angle.continuous_sin
include hc in
theorem fullRadius_continuous (a k b c : ℝ) : Continuous (fullRadius χ a k b c) := by
  have hW := (force_W_smooth hc).continuous
  unfold fullRadius articleFullBridgeRadialCoefficient
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')

variable {ρ : ℝ} (hsize : 2*a ≤ ρ) (hmatch : R = 5/2*ρ)

include hc he hs hn hm ha hk hb hsize hmatch in
theorem full_domain_bounds {p : ℝ × Real.Angle} (hp : p ∈ fullDomain χ a k b c ρ) :
    0 < fullRadius χ a k b c p ∧ a*Real.cosh p.1 < R ∧
      fullRadius χ a k b c p / 2 ≤ a*Real.cosh p.1 ∧
      a*Real.cosh p.1 ≤ 2*fullRadius χ a k b c p := by
  have H := full_deviation hc he hs hn hm ha hk hb p.1 p.2.toReal
  rw [← fullRadius_coe,Real.Angle.coe_toReal,Prod.mk.eta] at H
  change fullRadius χ a k b c p ≤ ρ at hp
  obtain ⟨hl,hu⟩ := abs_le.mp H
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh p.1) ha.le]

include hc he hs hn hm ha hk hb hsize hmatch in
theorem fullDomain_compact : IsCompact (fullDomain χ a k b c ρ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  apply ((isCompact_Icc (a := -(R/a)) (b := R/a)).prod
    (isCompact_univ (X := Real.Angle))).of_isClosed_subset
  · exact isClosed_le (fullRadius_continuous hc a k b c) continuous_const
  intro p hp
  have H := (full_domain_bounds hc he hs hn hm ha hk hb hsize hmatch hp).2.1
  refine ⟨abs_le.mp ?_,mem_univ _⟩
  have h := Real.sinh_lt_cosh |p.1|
  rw [Real.cosh_abs] at h
  exact (Real.self_le_sinh_iff.mpr (abs_nonneg _)).trans (h.le.trans
    ((le_div_iff₀ ha).mpr (by rw [mul_comm]; exact H.le)))

include hc he hs hn hm ha hk hb hB hsize hmatch in
theorem fullCoreMap_continuous : Continuous (fullCoreMap χ a k b c ρ B) := by
  let T := fullDomain χ a k b c ρ
  let P := fun p : T => (a*Real.cosh p.val.1 * p.val.2.cos,a*Real.cosh p.val.1 * p.val.2.sin)
  have hp : Continuous P := by unfold P; fun_prop
  have hbg : Continuous (fun p => Function.uncurry B (P p)) := by
    apply hB.2.2.2.1.continuousOn.comp_continuous hp
    intro p
    have H := (full_domain_bounds hc he hs hn hm ha hk hb hsize hmatch p.property).2.1
    rw [Metric.mem_ball,dist_zero_right]
    refine lt_of_le_of_lt ((norm_prod_le_iff).mpr ?_) H
    simp only [P,Real.norm_eq_abs,abs_mul,abs_of_pos ha,abs_of_pos (Real.cosh_pos _)]
    have hx := Real.abs_cos_le_one p.val.2.toReal
    have hy := Real.abs_sin_le_one p.val.2.toReal
    rw [← Real.Angle.cos_coe,Real.Angle.coe_toReal] at hx
    rw [← Real.Angle.sin_coe,Real.Angle.coe_toReal] at hy
    exact ⟨mul_le_of_le_one_right (by positivity) hx,mul_le_of_le_one_right (by positivity) hy⟩
  have hW := (force_W_smooth hc).continuous
  change Continuous (fun p : T => fullPoint χ a k b c B p.val)
  unfold fullPoint articleFullBridgeMap
  simp only [articleBridgeCatenoid_coord0,articleBridgeCatenoid_coord1]
  change Continuous (fun p : T =>
    articleBridgeCatenoid a p.val.1 p.val.2 + Function.uncurry B (P p) • _ + _ + _)
  simp only [articleBridgeCatenoid,articleBridgeNormal,Real.tanh_eq_sinh_div_cosh]
  apply Continuous.add
  · apply Continuous.add
    · apply Continuous.add
      · fun_prop
      · exact hbg.smul continuous_const
    · fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
  · fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')

include hc he hs hn hm ha hk hb hB hM hz hsize hmatch in
theorem fullCore_regular {φ : ℝ} (hp : (s,(φ : Real.Angle)) ∈ fullDomain χ a k b c ρ) :
    ContDiffAt ℝ 6 (fullLift χ a k b c B) (s,φ) ∧
    Function.Injective (fderiv ℝ (fullLift χ a k b c B) (s,φ)) := by
  have hw := (full_domain_bounds hc he hs hn hm ha hk hb hsize hmatch hp).2.1
  exact ⟨fullLift_regular hc ha B hB hw k b c φ,
    fullLift_immersion hc he hs hn hm ha hk hb B hB hM hz hw φ⟩

end SteklovLean.Realization.Finite.BridgeScale
