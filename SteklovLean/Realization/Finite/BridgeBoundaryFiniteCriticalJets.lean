module

public import SteklovLean.Realization.Finite.BridgeBoundaryCriticalJets
public import SteklovLean.Realization.Finite.BridgeBoundaryUniformTaylor
public import SteklovLean.Realization.Finite.UniformGeometryBoundaryFiniteJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every positive-order target jet of a finite weighted boundary family
retains the uniform critical d^9 decay. -/
theorem finiteBoundaryTwoAnglePolePullbackSum_positive_critical_jets
    {J : Type*} [Fintype J] (n : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : J → AddCircle (2 * Real.pi), ∀ beta w : J → ℝ,
        (∀ j, (beta j : AddCircle (2 * Real.pi)) = v j) →
        ∀ x ∈ K, ∀ theta : ℝ,
          ‖iteratedFDeriv ℝ (n+1)
            (finiteBoundaryTwoAnglePolePullbackSum d v beta w) (x, theta)‖ ≤
            (C*d^9) * (∑ j, |w j|) := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨C₀, hC₀, hbase⟩ :=
    boundaryCylinderPolePullback_positive_critical_jets n (M := max B 0) (le_max_right _ _)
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
      ‖iteratedFDeriv ℝ (n+1)
        (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
          (T + q.1) q.2) (x, theta - beta j)‖ ≤ C₀*d^9 := by
    simpa [c, T] using hbaseAt x hxb (v j) (theta - beta j)
  have htermSmooth (j : J) : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
        (T + q.1) (q.2 - beta j)) (x, theta) := by
    have hP : ContDiffAt ℝ ∞
        (fun z : ℝ × ℝ => boundaryCylinderPolePullback c (v j) z.1 z.2)
        (T + x, theta - beta j) := by
      apply boundaryPole_critical_contDiffAt_far hdpos hdhalf (v j) (by simpa [c, T] using hfar)
    have hshift : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ => (T + q.1, q.2 - beta j)) (x, theta) := by
      fun_prop
    exact hP.comp (x, theta) hshift
  have hjet (j : J) :
      iteratedFDeriv ℝ (n+1)
        (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta) =
      iteratedFDeriv ℝ (n+1)
        (fun q : ℝ × ℝ => boundaryCylinderPolePullback c (v j)
          (T + q.1) q.2) (x, theta - beta j) := by
    let f : ℝ × ℝ → ℝ := fun q => boundaryCylinderPolePullback c (v j)
      (T + q.1) q.2
    have htranslate := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := f) (n+1) (0, -beta j) (x, theta)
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
      ContDiffAt ℝ (n+1)
        (fun q : ℝ × ℝ => w j * boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta) := by
    exact (contDiffAt_const.mul (htermSmooth j)).of_le (by simp)
  change ‖iteratedFDeriv ℝ (n+1)
      (fun q : ℝ × ℝ => ∑ j, w j * boundaryCylinderPolePullback c (v j)
        (T + q.1) (q.2 - beta j)) (x, theta)‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hterm]
  calc
    _ ≤ ∑ j, ‖iteratedFDeriv ℝ (n+1)
        (fun q : ℝ × ℝ => w j * boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta)‖ := norm_sum_le _ _
    _ ≤ ∑ j, |w j| * (C₀*d^9) := Finset.sum_le_sum fun j _ => by
      change ‖iteratedFDeriv ℝ (n+1)
        (fun q : ℝ × ℝ => w j • boundaryCylinderPolePullback c (v j)
          (T + q.1) (q.2 - beta j)) (x, theta)‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((htermSmooth j).of_le (by simp)),
        norm_smul, Real.norm_eq_abs, hjet]
      exact mul_le_mul_of_nonneg_left (hpoint j) (abs_nonneg (w j))
    _ = (C₀*d^9) * (∑ j, |w j|) := by rw [← Finset.sum_mul]; ring


end SteklovLean.Realization.Finite


