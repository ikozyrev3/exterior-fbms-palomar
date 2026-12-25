module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.InteriorInteractionJointJets
public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleFirstJet

@[expose] public section

/-! The complete two-point Green error on shrinking native pole disks. -/
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The complete error with both native angles and radial heights retained. -/
def nativeCriticalTwoPointError (d : ℝ) (q : ArticlePoleCoordinates) : ℝ :=
  interiorTwoPointError (realizationCriticalParameter d)
    (realizationCriticalHeight d + q.1.1) (realizationCriticalHeight d + q.1.2)
    (q.2.1 - q.2.2)

/-- Reflected error in the four independent native coordinates. -/
theorem exists_nativeCriticalReflected_jet_bound (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ n (fun y : ArticlePoleCoordinates =>
        greenReflectedSeries (realizationCriticalParameter d)
          (realizationCriticalHeight d + y.1.2)
          (realizationCriticalHeight d + y.1.1,y.2.1-y.2.2)) q‖ ≤ C * d^40 := by
  let L := articlePoleTwoPointRelativeMap
  obtain ⟨A,hA,ha⟩ := greenReflectedSeries_joint_allOrders_critical_compact_bound n
    (hK.image L.continuous)
  have hc : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q ∈ K,
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+q.1.1 ∧
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+q.1.2 := by
    filter_upwards [twoPointCriticalCoordinates_eventually_far (hK.image L.continuous)] with d hd
    intro q hq
    exact hd (L q) (mem_image_of_mem _ hq)
  refine ⟨A * (1+‖L‖^n), by positivity, ?_⟩
  filter_upwards [ha, hc, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hfar hd0 hd1
  intro q hq
  have hp := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,hd1⟩)
  let z : (ℝ × ℝ) × ℝ := (q.1, q.2.1-q.2.2)
  have hz : L q = z := rfl
  have hf1 : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+z.1.1 :=
    (hfar q hq).1
  have hf2 : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+z.1.2 :=
    (hfar q hq).2
  have hg : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      greenReflectedSeries (realizationCriticalParameter d) y.1.2 (y.1.1,y.2))
      ((realizationCriticalHeight d+z.1.1,realizationCriticalHeight d+z.1.2),z.2) :=
    greenReflectedSeries_joint_contDiffAt hp.1 hp.2 _ hf1 hf2
  have hm : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      ((realizationCriticalHeight d+y.1.1,realizationCriticalHeight d+y.1.2),y.2)) z := by
    fun_prop
  have hs : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      greenReflectedSeries (realizationCriticalParameter d)
        (realizationCriticalHeight d+y.1.2) (realizationCriticalHeight d+y.1.1,y.2)) (L q) := by
    rw [hz]
    exact hg.comp z hm
  have hh := linearPullback_iteratedFDeriv_norm_bound_at L n q hs
  have hh' := hd (L q) (mem_image_of_mem _ hq)
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun y : (ℝ × ℝ) × ℝ =>
        greenReflectedSeries (realizationCriticalParameter d)
          (realizationCriticalHeight d+y.1.2) (realizationCriticalHeight d+y.1.1,y.2)) (L q)‖ *
        ‖L‖^n := hh
    _ ≤ (A*d^40) * ‖L‖^n := mul_le_mul_of_nonneg_right hh' (by positivity)
    _ ≤ _ := by
      have hd40 : 0 ≤ d^40 := pow_nonneg (le_of_lt hd0) _
      have hh0 : 0 ≤ A*d^40 := mul_nonneg hA.le hd40
      nlinarith


end SteklovLean.Realization.Finite


