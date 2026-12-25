module

public import SteklovLean.Realization.Finite.UniformGeometryBoundaryPoleAllOrders

@[expose] public section

/-! All-order bounds for finite weighted sums of the actual boundary-pole
pullbacks on compact moving-height windows. -/

noncomputable section
open Filter Set
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite

/-- A finite sum of original boundary poles, written in one common target
angle coordinate. Each `beta j` is a real lift of its actual source angle;
the relative angle in the original pole pullback is therefore `theta-beta j`.
-/
def finiteBoundaryTwoAnglePolePullbackSum {J : Type*} [Fintype J]
    (d : ℝ) (v : J → AddCircle (2 * Real.pi)) (beta w : J → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  ∑ j, w j * boundaryCylinderPolePullback (realizationCriticalParameter d)
    (v j) (realizationCriticalHeight d + q.1) (q.2 - beta j)

theorem boundaryCylinderPolePullback_contDiffOn_critical_far
    {d : ℝ} (hd : 0 < d) (hdhalf : d < 1 / 2)
    (v : AddCircle (2 * Real.pi)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => boundaryCylinderPolePullback
        (realizationCriticalParameter d) v q.1 q.2)
      (Ioi (Real.artanh (realizationCriticalParameter d) + 1) ×ˢ (univ : Set ℝ)) := by
  let c := realizationCriticalParameter d
  have hc : (1 / 2 : ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)).2
  have hcrit : criticality c = d :=
    realizationCriticalParameter_criticality (by linarith : d ≤ 1)
  let U : Set (ℝ × ℝ) := Ioi (Real.artanh c + 1) ×ˢ (univ : Set ℝ)
  have hseries := boundaryPoleJetSeries_joint_contDiffOn 0 0 hc hc1
  have hmodel : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => boundaryPoleJetSeries 0 0 c q.1 q.2 +
        radialW q.1 / (2 * d)) U := by
    exact hseries.add ((radialW_contDiff.comp contDiff_fst).div_const (2 * d)).contDiffOn
  apply hmodel.congr
  intro q hq
  have hvalue := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1
    (le_of_lt hq.1) v q.2
  rw [hcrit] at hvalue
  linear_combination hvalue

/-- Every joint target-height/target-angle Frechet jet of a finite weighted
sum of the original boundary poles is bounded by the one-pole constant times
the sum of absolute source weights. The same constant works for every finite
source family, every quotient-circle base, and every real lift of the source
angles. No pole-disk hypothesis is needed on this moving-height window. -/
theorem finiteBoundaryTwoAnglePolePullbackSum_joint_allOrders_critical_compact_bound
    {J : Type*} [Fintype J] (n : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : J → AddCircle (2 * Real.pi), ∀ beta w : J → ℝ,
        (∀ j, (beta j : AddCircle (2 * Real.pi)) = v j) →
        ∀ x ∈ K, ∀ theta : ℝ,
          ‖iteratedFDeriv ℝ n
            (finiteBoundaryTwoAnglePolePullbackSum d v beta w) (x, theta)‖ ≤
            (C / d) * (∑ j, |w j|) := by
  obtain ⟨C₀, hC₀, hbase⟩ :=
    boundaryCylinderPolePullback_joint_allOrders_critical_compact_bound n hK
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨_, _, hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hbase, hgeometry (max B 0) (le_max_right _ _), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d hbaseAt hgeom hdpos hdhalf
  have hBnonneg : 0 ≤ max B 0 := le_max_right _ _
  intro v beta w hrep x hx theta
  have hxb : |x| ≤ max B 0 :=
    (hB (mem_image_of_mem abs hx)).trans (le_max_left B 0)
  have hfar := (hgeom x hxb).1
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  have hpoint (j : J) :
      ‖iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
          (T + q.1) q.2) (x, theta - beta j)‖ ≤ C₀ / d := by
    simpa [c, T] using hbaseAt x hx (v j) (theta - beta j)
  have htermSmooth (j : J) : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
        (T + q.1) (q.2 - beta j)) (x, theta) := by
    have hP : ContDiffAt ℝ ∞
        (fun z : ℝ × ℝ => boundaryCylinderPolePullback c (v j) z.1 z.2)
        (T + x, theta - beta j) := by
      apply (boundaryCylinderPolePullback_contDiffOn_critical_far hdpos hdhalf (v j)).contDiffAt
      apply (isOpen_Ioi.prod isOpen_univ).mem_nhds
      exact ⟨by simpa [c, T] using hfar, mem_univ _⟩
    have hshift : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ => (T + q.1, q.2 - beta j)) (x, theta) := by
      fun_prop
    exact hP.comp (x, theta) hshift
  have hjet (j : J) :
      iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta) =
      iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
          (T + q.1) q.2) (x, theta - beta j) := by
    let f : ℝ × ℝ → ℝ := fun q => boundaryCylinderPolePullback c (v j)
      (T + q.1) q.2
    have htranslate := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := f) n (0, -beta j) (x, theta)
    have hfun : (fun q : ℝ × ℝ => f ((0, -beta j) + q)) =
        (fun q => boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) := by
      funext q
      simp [f, sub_eq_add_neg]
      congr 1
      ring
    have hpoint : (0, -beta j) + (x, theta) = (x, theta - beta j) := by
      ext <;> simp [sub_eq_add_neg, add_comm]
    rw [hfun, hpoint] at htranslate
    exact htranslate
  have hterm (j : J) (_hj : j ∈ (Finset.univ : Finset J)) :
      ContDiffAt ℝ n
        (fun q : ℝ × ℝ => w j * boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta) := by
    exact (contDiffAt_const.mul (htermSmooth j)).of_le (by simp)
  change ‖iteratedFDeriv ℝ n
      (fun q : ℝ × ℝ => ∑ j, w j * boundaryCylinderPolePullback c (v j)
        (T + q.1) (q.2 - beta j)) (x, theta)‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hterm]
  calc
    _ ≤ ∑ j, ‖iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ => w j * boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta)‖ := norm_sum_le _ _
    _ ≤ ∑ j, |w j| * (C₀ / d) := Finset.sum_le_sum fun j _ => by
      change ‖iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ => w j • boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta)‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((htermSmooth j).of_le (by simp)),
        norm_smul, Real.norm_eq_abs, hjet]
      exact mul_le_mul_of_nonneg_left (hpoint j) (abs_nonneg (w j))
    _ = (C₀ / d) * (∑ j, |w j|) := by rw [← Finset.sum_mul]; ring

/-- The lifted finite sum is exactly the sum of the actual original boundary
pole extensions at the same native target point. The far-height hypothesis
places that target strictly above the physical boundary circle. -/
theorem criticalMovingTargetHeight_le {d x : ℝ}
    (hfar : Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + x) :
    Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d + x := by
  linarith

theorem finiteBoundaryTwoAnglePolePullbackSum_eq_native_extensions
    {J : Type*} [Fintype J] {d : ℝ} {x theta : ℝ}
    (v : J → AddCircle (2 * Real.pi)) (beta w : J → ℝ)
    (hrep : ∀ j, (beta j : AddCircle (2 * Real.pi)) = v j)
    (hfar : Real.artanh (realizationCriticalParameter d) + 1 <
      realizationCriticalHeight d + x) :
    finiteBoundaryTwoAnglePolePullbackSum d v beta w (x, theta) =
      ∑ j, w j * boundaryCylinderPoleFieldExtension
        (realizationCriticalParameter d) (v j)
        (⟨⟨realizationCriticalHeight d + x, criticalMovingTargetHeight_le hfar⟩,
          (theta : AddCircle (2 * Real.pi))⟩) := by
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  have hT : Real.artanh c ≤ T + x := criticalMovingTargetHeight_le hfar
  let q : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) :=
    ⟨⟨T + x, hT⟩, (theta : AddCircle (2 * Real.pi))⟩
  have hangle (j : J) : v j + ((theta - beta j : ℝ) : AddCircle (2 * Real.pi)) =
      (theta : AddCircle (2 * Real.pi)) := by
    rw [← hrep j]
    simp only [AddCircle.coe_sub]
    abel
  unfold finiteBoundaryTwoAnglePolePullbackSum
  apply Finset.sum_congr rfl
  intro j hj
  change w j * boundaryCylinderPolePullback c (v j) (T + x) (theta - beta j) =
    w j * boundaryCylinderPoleFieldExtension c (v j) q
  have hpoint :
      ((⟨⟨T + x, hT⟩, v j + ((theta - beta j : ℝ) : AddCircle (2 * Real.pi))⟩ :
        SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c))) = q := by
    ext
    · rfl
    · exact hangle j
  rw [boundaryCylinderPolePullback, dite_eq_left hT]
  congr 1
  exact congrArg (boundaryCylinderPoleFieldExtension c (v j)) hpoint

end SteklovLean.Realization.Finite


