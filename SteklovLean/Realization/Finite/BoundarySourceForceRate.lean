module

public import SteklovLean.Realization.Finite.BoundaryPoleSeriesJets
public import SteklovLean.Realization.Finite.CriticalBackgroundLimits

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Genuine radial derivative of ORIGINAL P, retaining its full zero mode. -/
theorem boundaryCylinderPolePullback_hasDerivAt_radial {c t : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c+1 < t)
    (v : AddCircle (2*Real.pi)) (phi : ℝ) :
    HasDerivAt (fun u => boundaryCylinderPolePullback c v u phi)
      ((1-radialW t^2)/(2*criticality c)+boundaryPoleJetSeries 1 0 c t phi) t := by
  have he : (fun u => boundaryCylinderPolePullback c v u phi) =ᶠ[𝓝 t]
      (fun u => radialW u/(2*criticality c)+boundaryPoleJetSeries 0 0 c u phi) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hh := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1 hu.le v phi
    exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
  exact (((radialW_derivative t).div_const (2*criticality c)).add
    (boundaryPoleJetSeries_hasDerivAt_radial 0 0 hc hc1 ht phi)).congr_of_eventuallyEq he

/-- Genuine angular derivative of ORIGINAL P; the zero mode is constant. -/
theorem boundaryCylinderPolePullback_hasDerivAt_angular {c t : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c+1 ≤ t)
    (v : AddCircle (2*Real.pi)) (phi : ℝ) :
    HasDerivAt (boundaryCylinderPolePullback c v t) (boundaryPoleJetSeries 0 1 c t phi) phi := by
  have he : boundaryCylinderPolePullback c v t =
      (fun theta => radialW t/(2*criticality c)+boundaryPoleJetSeries 0 0 c t theta) := by
    funext theta
    have hh := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1 ht v theta
    exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
  rw [he]
  convert! (hasDerivAt_const phi (radialW t/(2*criticality c))).add
    (boundaryPoleJetSeries_hasDerivAt_angular 0 0 hc hc1 ht phi) using 1
  simp only [zero_add]

/-- BOTH original evaluation derivatives of a boundary source are O(d),
uniformly on bounded moving offsets and ALL original native source/real angles.
The apparently singular radial zero mode is quantitatively retained. -/
theorem criticalBoundarySourceForce_uniform_linear_rate {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      ∀ v : AddCircle (2*Real.pi), ∀ phi : ℝ,
      |deriv (fun t => boundaryCylinderPolePullback (realizationCriticalParameter d) v t phi)
        (realizationCriticalHeight d+x)| ≤ A*d ∧
      |deriv (boundaryCylinderPolePullback (realizationCriticalParameter d) v (realizationCriticalHeight d+x)) phi| ≤ A*d := by
  obtain ⟨R,hR,hrbound⟩ := boundaryPoleJetSeries_far_bound 1 0
  obtain ⟨S,hS,hsbound⟩ := boundaryPoleJetSeries_far_bound 0 1
  obtain ⟨C,hC,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  let A := 2*Real.exp (2*M)+(R+S)*Real.exp M
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hdom hdpos hdhalf
  intro x hx v phi
  have hd : 0 < d := hdpos
  have hd1 : d ≤ 1 := by linarith
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
  have hchalf := realizationCriticalParameter_ge_half hdhalf.le
  have ht := (hdom x hx).1
  have hexp : Real.exp (-(realizationCriticalHeight d+x-Real.artanh (realizationCriticalParameter d))) ≤
      d^10*Real.exp M := by
    rw [realizationCriticalHeight_exp_one_shift hd x]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).1]))
      (pow_nonneg hd.le 10)
  have hp10 : d^(10 : ℕ) ≤ d := by
    calc
      d^10 = d*d^9 := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1) hd.le
      _ = d := mul_one d
  have hr : |boundaryPoleJetSeries 1 0 (realizationCriticalParameter d) (realizationCriticalHeight d+x) phi| ≤
      R*Real.exp M*d := by
    have h := hrbound _ hchalf hc.2 _ phi ht.le
    have hh := mul_le_mul_of_nonneg_left hexp hR.le
    have hp := mul_le_mul_of_nonneg_left hp10 (show 0 ≤ R*Real.exp M by positivity)
    nlinarith
  have hs : |boundaryPoleJetSeries 0 1 (realizationCriticalParameter d) (realizationCriticalHeight d+x) phi| ≤
      S*Real.exp M*d := by
    have h := hsbound _ hchalf hc.2 _ phi ht.le
    have hh := mul_le_mul_of_nonneg_left hexp hS.le
    have hp := mul_le_mul_of_nonneg_left hp10 (show 0 ≤ S*Real.exp M by positivity)
    nlinarith
  have hp20 : d^(20 : ℕ) ≤ d^2 := by
    calc
      d^20 = d^2*d^18 := by ring
      _ ≤ d^2*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1) (sq_nonneg d)
      _ = d^2 := mul_one _
  have hw : |(1-radialW (realizationCriticalHeight d+x)^2)/(2*d)| ≤ 2*Real.exp (2*M)*d := by
    have he := radialSech_sq_exp_bound (realizationCriticalHeight d+x)
    have hex := realizationCriticalHeight_exp_uniform hd hx
    have hid := radialSech_sq_add_radialW_sq (realizationCriticalHeight d+x)
    have hnum : 0 ≤ 1-radialW (realizationCriticalHeight d+x)^2 := by nlinarith [sq_nonneg (radialSech (realizationCriticalHeight d+x))]
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*d),abs_of_nonneg hnum]
    apply (div_le_iff₀ (by positivity : 0 < 2*d)).mpr
    have hpow := mul_le_mul_of_nonneg_left hp20 (show 0 ≤ 4*Real.exp (2*M) by positivity)
    nlinarith
  rw [(boundaryCylinderPolePullback_hasDerivAt_radial hchalf hc.2 ht v phi).deriv,
    (boundaryCylinderPolePullback_hasDerivAt_angular hchalf hc.2 ht.le v phi).deriv,
    realizationCriticalParameter_criticality hd1]
  have ha := abs_add_le ((1-radialW (realizationCriticalHeight d+x)^2)/(2*d))
    (boundaryPoleJetSeries 1 0 (realizationCriticalParameter d) (realizationCriticalHeight d+x) phi)
  have hzero : 0 ≤ 2*Real.exp (2*M)*d := by positivity
  dsimp [A]
  constructor <;> nlinarith [mul_nonneg (mul_nonneg hR.le (Real.exp_pos M).le) hd.le,
    mul_nonneg (mul_nonneg hS.le (Real.exp_pos M).le) hd.le]

/-- Both ENTIRE weighted finite sums of original boundary-source force
contributions have a linear rate, before original own-waist normalization. -/
theorem criticalBoundarySourceForce_finite_sum_linear_rate {J : Type*} [Fintype J]
    {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      ∀ v : J → AddCircle (2*Real.pi), ∀ theta weight : J → ℝ,
      (∀ j, |weight j| ≤ W) →
      |∑ j, weight j*deriv (fun t => boundaryCylinderPolePullback (realizationCriticalParameter d)
        (v j) t (theta j)) (realizationCriticalHeight d+x)| ≤ B*d ∧
      |∑ j, weight j*deriv (boundaryCylinderPolePullback (realizationCriticalParameter d)
        (v j) (realizationCriticalHeight d+x)) (theta j)| ≤ B*d := by
  obtain ⟨A,hA,hbound⟩ := criticalBoundarySourceForce_uniform_linear_rate hM
  refine ⟨((Fintype.card J : ℝ)*W+1)*A,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with d hd hdpos
  intro x hx v theta weight hw
  have hd0 : 0 < d := hdpos
  have hsum : ∀ f : J → ℝ, (∀ j, |f j| ≤ A*d) →
      |∑ j, weight j*f j| ≤ ((Fintype.card J : ℝ)*W+1)*A*d := by
    intro f hf
    calc
      _ ≤ ∑ j, |weight j*f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : J, W*(A*d) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hw j) (hf j) (abs_nonneg _) hW
      _ = (Fintype.card J : ℝ)*(W*(A*d)) := by simp
      _ ≤ _ := by nlinarith [mul_pos hA hd0]
  constructor
  · apply hsum
    intro j
    exact (hd x hx (v j) (theta j)).1
  · apply hsum
    intro j
    exact (hd x hx (v j) (theta j)).2

end SteklovLean.Realization.Finite


