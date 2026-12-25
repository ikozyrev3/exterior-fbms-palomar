module

public import SteklovLean.Realization.Finite.BoundaryForceBallWaistScale
public import SteklovLean.Realization.Finite.BoundaryUniformAngleSeparation

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- The ORIGINAL force-ball family has one fixed compact positive-angle
interval for every pair of distinct boundary centres, stable under one common
small edge shift. The same root also satisfies the exact height equations,
far-source condition, weight bounds and force-ball size controls. -/
theorem forceBall_boundary_uniform_angle_separation_with_limit (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r L ε a bnd : ℝ, 0 < r ∧ r = ForceBallField.branchRadius γ b ∧ 0 < L ∧ 0 < ε ∧ 0 < a ∧ bnd < 2*Real.pi ∧
      Tendsto (fun d => ForceBallField.waist γ b r d 0) (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = ForceBallField.input γ b r d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        (doublingSourceGamma γ b/2 ≤ d*ForceBallField.scale γ b r d F ∧
          d*ForceBallField.scale γ b r d F ≤ 2*doublingSourceGamma γ b) ∧
        let A := criticalFiniteDoublingData d z.1 z.2.2.2
        let τ := ForceBallField.waist γ b r d F
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) ∧
        |A.background| ≤ L ∧ Function.Injective A.boundaryAngle ∧
        (∀ j, finiteDoublingBoundaryHeightResidual (d*Real.log τ) d A j = 0) ∧
        ∀ j : ZMod b, (1/4:ℝ) ≤ A.boundaryWeight j ∧ A.boundaryWeight j ≤ 2 ∧
          |Real.log (2/(τ*A.boundaryWeight j))| ≤ ForceBallField.scale γ b r d F+Real.log 8 ∧
          |finiteDoublingBoundaryForce d A j| ≤ d^2 ∧
          (|A.boundaryWeight j|+|A.boundaryWeight j*finiteDoublingBoundaryForce d A j|+
            (∑ l ∈ Finset.univ.erase j, |A.boundaryWeight l|)+
            (∑ i, |A.fullWeight i| * Real.exp (-(((A.fullPole i).1.1 : ℝ)-
              Real.artanh (realizationCriticalParameter d)))) ≤ 4+2*L) ∧
          ∃ angles : ZMod b → ℝ, ∀ l ∈ Finset.univ.erase j,
            (angles l : Real.Angle) = A.boundaryAngle j-A.boundaryAngle l ∧
            angles l ∈ Icc a bnd ∧ ∀ s : ℝ, |s| ≤ ε → angles l+s ∈ Icc a bnd := by
  classical
  obtain ⟨ε,a,bnd,hε,ha,hb,hsep⟩ := finiteBoundaryAngles_uniform_positive_representatives
    (regularPolygonDoublingCoordinates γ b) (regularPolygonPhase_injective b)
  obtain ⟨r,L,hr,hchosen,hL,e,he,hfamily⟩ := forceBall_boundaryWaist_log_scale γ b
  refine ⟨r,L,ε,a,bnd,hr,hchosen,hL,hε,ha,hb,?_,?_⟩
  · let G := doublingSourceGamma γ b / 2
    have hG : 0 < G := half_pos (doublingSourceGamma_pos γ b)
    have ht : Tendsto (fun d : ℝ => G/d) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop hG
          (tendsto_inv_nhdsGT_zero : Tendsto (fun d : ℝ => d⁻¹) (𝓝[>] 0) atTop)
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun d => finiteDoublingWaistScale_pos _ _)⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0:ℝ))) (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
      (Eventually.of_forall (fun d => (finiteDoublingWaistScale_pos _ _).le))
    filter_upwards [hfamily,he.eventually_lt_const hG,self_mem_nhdsWithin] with d hf hsmall hd
    obtain ⟨z,hz,_,_,hclose,_⟩ := hf 0 (by simpa using sq_nonneg d)
    have hv := (doublingCoordinateDifference_abs_le z.1
      (regularPolygonDoublingCoordinates γ b)).1.trans (hclose.trans hsmall.le)
    rw [hz] at hv
    change |doublingVarsigma (ForceBallField.input γ b r d 0) - (-doublingSourceGamma γ b)| ≤ G at hv
    apply Real.exp_le_exp.mpr
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (show 0 < d from hd).le
    unfold G at *
    linarith [(abs_le.mp hv).2]
  filter_upwards [hfamily,he.eventually_lt_const hε] with d hd heps F hF
  obtain ⟨z,hz,hres,hscale,hclose,hpos,hfar,hbg,hbd,hfull,hinj,hheight,hbranch⟩ := hd F hF
  refine ⟨z,hz,hres,hscale,hfar,hbg,hinj,hheight,?_⟩
  intro j
  obtain ⟨hlo,hhi,hlog,hforce,hm⟩ := hbranch j
  refine ⟨hlo,hhi,hlog,hforce,hm,?_⟩
  obtain ⟨angles,hangles⟩ := hsep z.1 (hclose.trans heps.le) j
  refine ⟨angles,?_⟩
  intro l hl
  have hne : j ≠ l := (Finset.mem_erase.mp hl).1.symm
  have hh := hangles l hne
  change (angles l : Real.Angle) =
      (doublingBoundaryAngle z.1 j : Real.Angle)-(doublingBoundaryAngle z.1 l : Real.Angle) ∧
    angles l ∈ Icc a bnd ∧ ∀ s : ℝ, |s| ≤ ε → angles l+s ∈ Icc a bnd
  exact hh


end SteklovLean.Realization.Finite
