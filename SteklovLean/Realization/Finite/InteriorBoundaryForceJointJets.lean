module

public import SteklovLean.Realization.Finite.BoundaryPoleJointJets
public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness
public import SteklovLean.Realization.Finite.CriticalDoublingCoordinates

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every original mixed pole jet is independent of the angular representative.
Translation invariance of actual iterated derivatives justifies all angular orders. -/
theorem boundaryPoleJetSeries_eq_of_coe_eq (m l : ℕ) (c t theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    boundaryPoleJetSeries m l c t theta = boundaryPoleJetSeries m l c t psi := by
  unfold boundaryPoleJetSeries
  apply tsum_congr
  intro k
  congr 1
  have he : (fun x : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*(theta+x))) =
      (fun x : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*(psi+x))) := by
    funext x
    have ha : ((theta+x : ℝ) : Real.Angle) = ((psi+x : ℝ) : Real.Angle) := by
      simp only [Real.Angle.coe_add,h]
    have hn := congrArg (fun a : Real.Angle => Real.Angle.cos ((k+1) • a)) ha
    simpa only [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,nsmul_eq_mul] using hn
  have hd := congrArg (fun f : ℝ → ℝ => iteratedDeriv l f 0) he
  have htheta := congrFun (iteratedDeriv_comp_const_add l
    (fun t : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*t)) theta) 0
  have hpsi := congrFun (iteratedDeriv_comp_const_add l
    (fun t : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*t)) psi) 0
  simp only [add_zero] at htheta hpsi
  exact htheta.symm.trans (hd.trans hpsi)

/-- A continuous linear pullback controls the full iterated operator norm
on an open domain; source and target spaces may both have many coordinates. -/
theorem linearPullback_iteratedFDeriv_norm_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F)
    {f : F → G} {U : Set F} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (n : ℕ) {x : E} (hx : L x ∈ U) :
    ‖iteratedFDeriv ℝ n (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖*‖L‖^n := by
  have hp := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hp.uniqueDiffOn hx
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  rw [iteratedFDerivWithin_of_isOpen n hp hx,
    iteratedFDerivWithin_of_isOpen n hU hx] at he
  change iteratedFDeriv ℝ n (fun y => f (L y)) x = _ at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)

/-- The actual native force coefficient of one moving interior pole at a
moving boundary observation point. The strict original pole carrier is explicit. -/
def doublingInteriorBoundaryForceCoefficient {I J : Type*}
    (d : ℝ) (i : I) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ := by
  classical
  exact if h : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i then
    let p : InteriorCylinderPole (realizationCriticalParameter d) :=
      ⟨(⟨realizationCriticalHeight d+doublingOffset y i,h.le⟩,
        (doublingAngle y i : AddCircle (2*Real.pi))),h⟩
    deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension (realizationCriticalParameter d) p
      (boundaryCylinderPoint (realizationCriticalParameter d)
        ((doublingBoundaryAngle y j : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0
    else 0

/-- Exact native adapter with the original factor -2, source motion and
UNWRAPPED original angle difference. The representative branch disappears by proof. -/
theorem doublingInteriorBoundaryForceCoefficient_eq_jetSeries {I J : Type*}
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I) (j : J)
    (y : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 ≤ realizationCriticalHeight d+doublingOffset y i) :
    doublingInteriorBoundaryForceCoefficient d i j y =
      -2*boundaryPoleJetSeries 0 1 (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i) (doublingAngle y i-doublingBoundaryAngle y j) := by
  have hproper : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i := by linarith
  have hc := realizationCriticalParameter_ge_half hd.2.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)).2
  let p : InteriorCylinderPole (realizationCriticalParameter d) :=
    ⟨(⟨realizationCriticalHeight d+doublingOffset y i,hproper.le⟩,
      (doublingAngle y i : AddCircle (2*Real.pi))),hproper⟩
  rw [doublingInteriorBoundaryForceCoefficient,dite_eq_left hproper]
  have hh := (interiorCylinderPoleFieldExtension_boundary_hasDerivAt hc hc1 p hfar
    (doublingBoundaryAngle y j : AddCircle (2*Real.pi))).deriv
  have ha : ((Real.Angle.toReal ((p.1.2 : AddCircle (2*Real.pi))-
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) : ℝ) : Real.Angle) =
      ((doublingAngle y i-doublingBoundaryAngle y j : ℝ) : Real.Angle) := by
    simp only [Real.Angle.coe_toReal,Real.Angle.coe_sub,p]
    rfl
  rw [boundaryPoleJetSeries_eq_of_coe_eq 0 1 _ _ _ _ ha] at hh
  exact hh

/-- Every joint original-coordinate derivative of the ACTUAL moving interior
source's boundary force coefficient is O(d^10) on every compact source carrier.
The strict native pole domain is concluded locally before differentiating. -/
theorem doublingInteriorBoundaryForceCoefficient_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I) (j : J) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryForceCoefficient d i j) x‖ ≤ C*d^(10 : ℕ) := by
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  let Ki := (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) '' K
  have hKi : IsCompact Ki := hK.image hoff
  obtain ⟨B,hB⟩ := hKi.bddAbove_image continuous_abs.continuousOn
  obtain ⟨A,hA,hbound⟩ := boundaryPoleJetSeries_joint_allOrders_critical_compact_bound n 0 1 hKi
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  let L : FiniteDoublingCoordinates I J →L[ℝ] (ℝ × ℝ) :=
    { toLinearMap :=
        { toFun := fun y => (doublingOffset y i,doublingAngle y i-doublingBoundaryAngle y j)
          map_add' := by
            intros
            apply Prod.ext
            · rfl
            · dsimp [doublingAngle,doublingBoundaryAngle]; ring
          map_smul' := by intros; ext <;> simp [doublingOffset,doublingAngle,doublingBoundaryAngle,mul_sub] }
      cont := by unfold doublingOffset doublingAngle doublingBoundaryAngle; fun_prop }
  refine ⟨2*A*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hbound,hgeometry (max B 0) (le_max_right _ _),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hgeom hdpos hdhalf
  intro x hx
  have hxi : doublingOffset x i ∈ Ki := mem_image_of_mem _ hx
  have hxb : |doublingOffset x i| ≤ max B 0 :=
    (hB (mem_image_of_mem abs hxi)).trans (le_max_left B 0)
  have hfar := (hgeom (doublingOffset x i) hxb).1
  have hdom : d ∈ Ioo (0 : ℝ) (1/2) := ⟨hdpos,hdhalf⟩
  have hc := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)).2
  let F := fun q : ℝ × ℝ => boundaryPoleJetSeries 0 1 (realizationCriticalParameter d)
    (realizationCriticalHeight d+q.1) q.2
  let V : Set (ℝ × ℝ) := {q | Real.artanh (realizationCriticalParameter d)+1 <
    realizationCriticalHeight d+q.1}
  have hV : IsOpen V := by
    change IsOpen ((fun q : ℝ × ℝ => realizationCriticalHeight d+q.1) ⁻¹'
      Ioi (Real.artanh (realizationCriticalParameter d)+1))
    exact isOpen_Ioi.preimage (by fun_prop)
  have hF : ContDiffOn ℝ ∞ F V := by
    apply (boundaryPoleJetSeries_joint_contDiffOn 0 1 hc hc1).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
    intro q hq
    exact ⟨hq,mem_univ _⟩
  have hxV : L x ∈ V := hfar
  have hb := linearPullback_iteratedFDeriv_norm_bound L hV hF n hxV
  have hj := hd (doublingOffset x i) hxi (doublingAngle x i-doublingBoundaryAngle x j)
  have hjet : ‖iteratedFDeriv ℝ n (fun y => F (L y)) x‖ ≤ A*d^10*‖L‖^n :=
    hb.trans (mul_le_mul_of_nonneg_right hj (pow_nonneg (norm_nonneg L) n))
  have hfx : ContDiffAt ℝ ∞ (fun y => F (L y)) x :=
    (hF.contDiffAt (hV.mem_nhds hxV)).comp x L.contDiff.contDiffAt
  have he : doublingInteriorBoundaryForceCoefficient d i j =ᶠ[𝓝 x]
      (fun y => (-2 : ℝ)*F (L y)) := by
    have hh : ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
        realizationCriticalHeight d+doublingOffset y i) x := continuousAt_const.add hoff.continuousAt
    filter_upwards [hh.eventually (Ioi_mem_nhds hfar)] with y hy
    exact doublingInteriorBoundaryForceCoefficient_eq_jetSeries hdom i j y hy.le
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  change ‖iteratedFDeriv ℝ n (fun y => (-2 : ℝ) • F (L y)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hfx.of_le (by simp)),norm_smul]
  rw [show ‖(-2 : ℝ)‖ = 2 by norm_num]
  have hp : 0 ≤ A*d^10 := mul_nonneg hA.le (pow_nonneg (le_of_lt hdpos) 10)
  nlinarith only [hjet,hp]

/-- Exact adapter back to the original criticalFiniteDoublingData field,
with its native source/target carriers and source-fixed trace derivative. -/
theorem doublingInteriorBoundaryForceCoefficient_eq_native {I J : Type*}
    (d : ℝ) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
      realizationCriticalHeight d+doublingOffset y i) (i : I) (j : J) :
    doublingInteriorBoundaryForceCoefficient d i j y =
      deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).fullPole i)
        (boundaryCylinderPoint (realizationCriticalParameter d)
          ((criticalFiniteDoublingData d y hdom).boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0 := by
  rw [doublingInteriorBoundaryForceCoefficient,dite_eq_left (hdom i)]
  rfl

end SteklovLean.Realization.Finite


