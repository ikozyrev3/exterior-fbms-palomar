module

public import SteklovLean.Realization.Finite.BoundaryCriticalUniformChart
public import SteklovLean.Realization.Finite.BridgeHeightJets
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The literal vertical denominator and radial Jacobi background in a
joint chart, retaining the boundary time separately from the displacement. -/
def criticalBoundaryJointVerticalBackground
    (p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  sphereChartDenom (articleActualAnnulusChart p.1.1.1 p.1.1.2 0
      (p.1.2.1+p.2.1) (p.1.2.2+p.2.2)) *
    (criticality p.1.1.1 + (2*p.1.1.1-criticality p.1.1.1*p.2.1)*
      radialW (p.1.2.1+p.2.1))

/-- Joint smoothness at every actual marked boundary centre. -/
theorem criticalBoundaryJointVerticalBackground_contDiffAt {c θ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ criticalBoundaryJointVerticalBackground
      (((c,θ),(Real.artanh c,θ)),(0,0)) := by
  let p₀ : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) := (((c,θ),(Real.artanh c,θ)),(0,0))
  let T : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × (ℝ × ℝ))) :=
    fun p => (p.1.1,(0,(p.1.2.1+p.2.1,p.1.2.2+p.2.2)))
  have hT : ContDiffAt ℝ ∞ T p₀ := by dsimp [T]; fun_prop
  have hchart : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
      sphereChartDenom (articleActualAnnulusChart z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)) (T p₀) := by
    simpa [T,p₀] using (articleActualAnnulusChart_factor_joint_contDiffAt (c := c) (θ := θ)
      (p := 0) hc hc1 rfl rfl).2
  have hden := hchart.comp p₀ hT
  have hden' : ContDiffAt ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      sphereChartDenom (articleActualAnnulusChart p.1.1.1 p.1.1.2 0
        (p.1.2.1+p.2.1) (p.1.2.2+p.2.2))) p₀ := by
    simpa [T,p₀,Function.comp_def] using hden
  have hrad : ContDiffAt ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      radialW (p.1.2.1+p.2.1)) p₀ := radialW_contDiff.contDiffAt.comp p₀ (by fun_prop)
  have hcrit : ContDiffAt ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      criticality p.1.1.1) p₀ := by simp only [criticality]; fun_prop
  have hlin : ContDiffAt ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      2*p.1.1.1-criticality p.1.1.1*p.2.1) p₀ := by
    exact (contDiffAt_const.mul (by fun_prop)).sub (hcrit.mul (by fun_prop))
  exact hden'.mul (hcrit.add (hlin.mul hrad))

/-- All native spatial jets of the true vertically normalized background
are uniformly bounded in a common neighborhood, over the whole branch. -/
theorem criticalBranch_verticalBackground_native_uniform_jets (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        let c := realizationCriticalParameter d
        let F := fun v : ℝ × ℝ => nativeBoundaryVerticalDenom c φ.toReal v *
          upsilon c (Real.artanh c+v.1)
        ContDiffAt ℝ (n+1) F w ∧ ‖iteratedFDeriv ℝ n F w‖ ≤ C := by
  let Z := (ℝ × ℝ) × (ℝ × ℝ)
  let K : Set (Z × (ℝ × ℝ)) := (fun z : Z => (z,(0:ℝ × ℝ))) '' criticalBoundaryMarks
  have hK : IsCompact K := criticalBoundaryMarks_compact.image (continuous_id.prodMk continuous_const)
  obtain ⟨ε,C,hε,hC,hjets⟩ := compact_chart_jet_bound criticalBoundaryJointVerticalBackground
    K hK n (fun p hp => by
      obtain ⟨z,hz,rfl⟩ := hp
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact criticalBoundaryJointVerticalBackground_contDiffAt hc hc1)
  refine ⟨ε,C,hε,hC,?_⟩
  intro d hd hdhalf φ w hw
  dsimp only
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let z : Z := ((c,θ),(Real.artanh c,θ))
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hnear : (z,w) ∈ Metric.thickening ε K := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(z,0),⟨z,hz,rfl⟩,?_⟩
    rw [Prod.dist_eq]
    simpa [Metric.mem_ball,dist_zero_right] using hw
  obtain ⟨hsmooth,hjet⟩ := hjets _ hnear
  let G : ℝ × ℝ → ℝ := fun v => criticalBoundaryJointVerticalBackground (z,v)
  have hs : ContDiffAt ℝ (n+1) G w := hsmooth.comp w (by fun_prop)
  have hj := BridgeScale.finite_slice_norm_le z w n (hsmooth.of_le (by exact_mod_cast Nat.le_succ n))
  change ‖iteratedFDeriv ℝ n G w‖ ≤ _ at hj
  have he : G = fun v => nativeBoundaryVerticalDenom c θ v*upsilon c (Real.artanh c+v.1) := by
    funext v
    dsimp [G,z,criticalBoundaryJointVerticalBackground,nativeBoundaryVerticalDenom,upsilon]
    congr 1
    ring
  rw [he] at hs hj
  exact ⟨hs,hj.trans hjet⟩


end SteklovLean.Realization.Finite
