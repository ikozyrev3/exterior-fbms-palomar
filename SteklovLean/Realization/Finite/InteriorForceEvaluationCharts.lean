module

public import SteklovLean.Realization.Finite.InteriorForceCoefficientRate
public import SteklovLean.Realization.Finite.InteriorInteractionFiniteRate

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact change of angular origin in the ORIGINAL source-fixed native chart. -/
theorem interiorCylinderPoleChart_real_base_shift (c : ℝ) (p : InteriorCylinderPole c)
    (theta t phi : ℝ) :
    interiorCylinderPoleChart c p (theta : AddCircle (2*Real.pi)) (t,phi) =
      interiorCylinderPoleChart c p 0 (t,theta+phi) := by
  classical
  unfold interiorCylinderPoleChart
  by_cases ht : Real.artanh c ≤ t
  · rw [dite_eq_left ht,dite_eq_left ht]
    congr 1
    apply Prod.ext
    · rfl
    · simp only [AddCircle.coe_add,zero_add]
  · rw [dite_eq_right ht,dite_eq_right ht]

/-- Original radial evaluation derivative equals the moving-offset derivative.
Only the observation height varies; source and angular origin stay fixed. -/
theorem interiorCylinderPoleChart_radial_real_base (c : ℝ) (p : InteriorCylinderPole c)
    (theta T x : ℝ) :
    deriv (fun t : ℝ => interiorCylinderPoleChart c p (theta : AddCircle (2*Real.pi)) (t,0)) (T+x) =
      deriv (fun u : ℝ => interiorCylinderPoleChart c p 0 (T+u,theta)) x := by
  have he : (fun t : ℝ => interiorCylinderPoleChart c p (theta : AddCircle (2*Real.pi)) (t,0)) =
      (fun t : ℝ => interiorCylinderPoleChart c p 0 (t,theta)) := by
    funext t
    rw [interiorCylinderPoleChart_real_base_shift,add_zero]
  rw [he]
  have hh := congrFun (iteratedDeriv_comp_const_add 1
    (fun t : ℝ => interiorCylinderPoleChart c p 0 (t,theta)) T) x
  simpa only [iteratedDeriv_one] using hh.symm

/-- Original zero-angle evaluation derivative equals the absolute-angle
derivative, with the correct sign and no moving-source differentiation. -/
theorem interiorCylinderPoleChart_angular_real_base (c : ℝ) (p : InteriorCylinderPole c)
    (theta t : ℝ) :
    deriv (fun phi : ℝ => interiorCylinderPoleChart c p (theta : AddCircle (2*Real.pi)) (t,phi)) 0 =
      deriv (fun alpha : ℝ => interiorCylinderPoleChart c p 0 (t,alpha)) theta := by
  have he : (fun phi : ℝ => interiorCylinderPoleChart c p (theta : AddCircle (2*Real.pi)) (t,phi)) =
      (fun phi : ℝ => interiorCylinderPoleChart c p 0 (t,theta+phi)) := by
    funext phi
    exact interiorCylinderPoleChart_real_base_shift c p theta t phi
  rw [he]
  have hh := congrFun (iteratedDeriv_comp_const_add 1
    (fun alpha : ℝ => interiorCylinderPoleChart c p 0 (t,alpha)) theta) 0
  simpa only [iteratedDeriv_one,add_zero] using hh

/-- Both ORIGINAL evaluation-centred finite-force coefficients have one
uniform source-rate bound across all separated pairs and compact source data. -/
theorem criticalInteriorForceEvaluationCharts_source_rate
    {I J : Type*} [Fintype I] [Fintype J]
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      ∀ i k : I, i ≠ k →
      let A := criticalFiniteDoublingData d y hdom
      let q := doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)
      |deriv (fun t : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
        (A.fullPole k) (A.fullPole i).1.2 (t,0)) (A.fullPole i).1.1-q.re| ≤ C*d*Real.log (1/d) ∧
      |deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
        (A.fullPole k) (A.fullPole i).1.2 ((A.fullPole i).1.1,phi)) 0+q.im| ≤ C*d*Real.log (1/d) := by
  obtain ⟨Q,hQ,hQsep,hmem⟩ := doublingFullPairCoordinates_compact_offDiagonal hK hsep
  obtain ⟨C,hC,hbound⟩ := criticalInteriorForceCoefficient_source_rate hQ hQsep
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro y hy hdom i k hne
  have hh := hd (doublingFullPairCoordinates y i k) (hmem y hy i k hne) (hdom i) (hdom k)
  dsimp only
  change |deriv (fun t : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
      ((criticalFiniteDoublingData d y hdom).fullPole k)
      (doublingAngle y i : AddCircle (2*Real.pi)) (t,0))
      (realizationCriticalHeight d+doublingOffset y i)-_| ≤ _ ∧
    |deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
      ((criticalFiniteDoublingData d y hdom).fullPole k)
      (doublingAngle y i : AddCircle (2*Real.pi))
      (realizationCriticalHeight d+doublingOffset y i,phi)) 0+_| ≤ _
  rw [interiorCylinderPoleChart_radial_real_base,interiorCylinderPoleChart_angular_real_base]
  exact hh

/-- BOTH entire erased weighted sums of ORIGINAL interior interaction
force errors have the source rate, uniformly over compact separated data. -/
theorem criticalInteriorForce_finite_sum_source_rate
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y))
    {W : ℝ} (hW : 0 ≤ W) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      (∀ k, |doublingFullWeight y k| ≤ W) → ∀ i : I,
      let A := criticalFiniteDoublingData d y hdom
      let q := fun k => doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)
      |∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (deriv (fun t : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
          (A.fullPole k) (A.fullPole i).1.2 (t,0)) (A.fullPole i).1.1-(q k).re)| ≤ B*d*Real.log (1/d) ∧
      |∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
          (A.fullPole k) (A.fullPole i).1.2 ((A.fullPole i).1.1,phi)) 0+(q k).im)| ≤ B*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := criticalInteriorForceEvaluationCharts_source_rate hK hsep
  refine ⟨((Fintype.card I : ℝ)*W+1)*C,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hdpos hd1
  intro y hy hdom hw i
  have hd0 : 0 < d := hdpos
  have hL : 0 ≤ Real.log (1/d) := Real.log_nonneg ((le_div_iff₀ hd0).mpr (by linarith))
  have hsum : ∀ f : I → ℝ, (∀ k ∈ Finset.univ.erase i, |f k| ≤ C*d*Real.log (1/d)) →
      |∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*f k| ≤
        (((Fintype.card I : ℝ)*W+1)*C)*d*Real.log (1/d) := by
    intro f hf
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase i, |doublingFullWeight y k*f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.erase i, W*(C*d*Real.log (1/d)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul (hw k) (hf k hk) (abs_nonneg _) hW
      _ ≤ ∑ k : I, W*(C*d*Real.log (1/d)) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = (Fintype.card I : ℝ)*(W*(C*d*Real.log (1/d))) := by simp
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC.le hd0.le) hL]
  constructor
  · apply hsum
    intro k hk
    exact (hd y hy hdom i k (Finset.mem_erase.mp hk).1.symm).1
  · apply hsum
    intro k hk
    exact (hd y hy hdom i k (Finset.mem_erase.mp hk).1.symm).2

end SteklovLean.Realization.Finite


