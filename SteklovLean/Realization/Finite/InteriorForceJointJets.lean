module

public import SteklovLean.Realization.Finite.BoundaryHeightNeighborhoodRate
public import SteklovLean.Realization.Finite.InteriorInteractionJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A fixed directional component of the genuine derivative loses only one
joint order. Local smoothness suffices; no global extension is assumed smooth. -/
theorem directionalFDeriv_iterated_norm_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (n : ℕ) (x v : E) (hf : ContDiffAt ℝ ∞ f x) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x‖ ≤
      ‖ContinuousLinearMap.apply ℝ F v‖*‖iteratedFDeriv ℝ (n+1) f x‖ := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have he := (ContinuousLinearMap.apply ℝ F v).iteratedFDeriv_comp_left
    hd (i := n) (by simp)
  change iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x = _ at he
  rw [he,← norm_iteratedFDeriv_fderiv]
  exact (ContinuousLinearMap.apply ℝ F v).norm_compContinuousMultilinearMap_le _

/-- An actual directional derivative of the original native four-coordinate
field error, with both moving pole heights and both angles independent. -/
def interiorTwoAngleForceError (c T : ℝ) (base : AddCircle (2*Real.pi))
    (v z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    interiorCylinderTwoAnglePullback c base (T+q.1.1) (T+q.1.2) q.2.1 q.2.2-
      interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) z v

/-- Genuine smoothness of the force-error component on the native strict far
off-diagonal follows from smoothness of the original field error. -/
theorem interiorTwoAngleForceError_contDiffAt {c T : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hcrit : criticality c ≠ 0) (base : AddCircle (2*Real.pi))
    (v z : (ℝ × ℝ) × (ℝ × ℝ))
    (ht : Real.artanh c+1 < T+z.1.1) (hs : Real.artanh c+1 < T+z.1.2)
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ContDiffAt ℝ ∞ (interiorTwoAngleForceError c T base v) z := by
  have hf := interiorCylinderTwoAnglePullback_joint_error_contDiffAt hc hc1 hcrit base z ht hs hne
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    interiorCylinderTwoAnglePullback c base (T+q.1.1) (T+q.1.2) q.2.1 q.2.2-
      interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2)) z := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z hd

/-- Every joint derivative of each original directional force-error component
has the source rate, uniformly in the native base angle on compact off-diagonals. -/
theorem interiorTwoAngleForceError_allOrders_compact_rate (v : (ℝ × ℝ) × (ℝ × ℝ)) (n : ℕ)
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ base : AddCircle (2*Real.pi), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (interiorTwoAngleForceError (realizationCriticalParameter d)
        (realizationCriticalHeight d) base v) z‖ ≤ C*d*Real.log (1/d) := by
  obtain ⟨C,hC,hbound⟩ := interiorCylinderTwoAnglePullback_joint_allOrders_source_rate (n+1) hK hsep
  have hfar := twoPointCriticalCoordinates_eventually_far
    (hK.image (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (q.1,q.2.1-q.2.2)) by fun_prop))
  let A := ‖ContinuousLinearMap.apply ℝ ℝ v‖
  refine ⟨(A+1)*C,by dsimp [A]; positivity,?_⟩
  filter_upwards [hbound,hfar,realizationCriticalErrorScale_eventually_nonneg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdf hscale hdpos hdhalf
  intro base z hz
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  have hfz := hdf (z.1,z.2.1-z.2.2) (mem_image_of_mem _ hz)
  have hf := interiorCylinderTwoAnglePullback_joint_error_contDiffAt hc.1 hc.2 hcrit base z
    hfz.1 hfz.2 (hsep z hz)
  have hb := directionalFDeriv_iterated_norm_bound n z v hf
  have hm := mul_le_mul_of_nonneg_left (hd base z hz) (norm_nonneg (ContinuousLinearMap.apply ℝ ℝ v))
  have hp := mul_nonneg hC.le hscale
  change ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
      (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2-
      interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) y v) z‖ ≤ _
  have hh := hb.trans hm
  change _ ≤ A*(C*d*Real.log (1/d)) at hh
  nlinarith only [hh,hp]

/-- The radial direction is the original SOURCE-FIXED radial force error,
with the exact Re(z/(z-zp)) target and no derivative of the source coordinates. -/
theorem interiorTwoAngleForceError_radial_eq_native {c T : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hcrit : criticality c ≠ 0)
    (z : (ℝ × ℝ) × (ℝ × ℝ))
    (ht : Real.artanh c+1 < T+z.1.1) (hs : Real.artanh c+1 < T+z.1.2)
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    interiorTwoAngleForceError c T 0 ((1,0),(0,0)) z =
      deriv (fun u : ℝ => interiorCylinderPoleChart c
        (twoPointNativePole c (z.2.2 : AddCircle (2*Real.pi)) (T+z.1.2) (by linarith)) 0
        (T+u,z.2.1)) z.1.1-
      (Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I)/
        (Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I)-
          Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I))).re := by
  have hf := (interiorCylinderTwoAnglePullback_joint_error_contDiffAt hc hc1 hcrit 0 z ht hs hne).differentiableAt (by simp)
  have hp : HasDerivAt (fun u : ℝ => ((u,z.1.2),(z.2.1,z.2.2))) ((1,0),(0,0)) z.1.1 :=
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have he := (hf.hasFDerivAt.comp_hasDerivAt z.1.1 hp).deriv
  have hs' : Real.artanh c < T+z.1.2 := by linarith
  have ht' : Real.artanh c < T+z.1.1 := by linarith
  have hn := interiorCylinderPoleChart_radial_error_deriv_eq ht' hs' hne
  have hsplit := (interiorCylinderPoleChart_force_error_split hc hc1 hcrit ht' hs' hne).1
  simp only [fourCoordinateMixedDerivative,iteratedDeriv_zero,iteratedDeriv_one] at hn
  change deriv (fun u : ℝ => interiorCylinderTwoAnglePullback c 0 (T+u) (T+z.1.2) z.2.1 z.2.2-
    interiorFlatLogTarget u z.1.2 z.2.1 z.2.2) z.1.1 = interiorTwoAngleForceError c T 0 ((1,0),(0,0)) z at he
  exact he.symm.trans (hn.symm.trans hsplit)

/-- The evaluation-angle direction is the original SOURCE-FIXED angular
force error, retaining the original PLUS imaginary-part correction. -/
theorem interiorTwoAngleForceError_angular_eq_native {c T : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hcrit : criticality c ≠ 0)
    (z : (ℝ × ℝ) × (ℝ × ℝ))
    (ht : Real.artanh c+1 < T+z.1.1) (hs : Real.artanh c+1 < T+z.1.2)
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    interiorTwoAngleForceError c T 0 ((0,0),(1,0)) z =
      deriv (fun alpha : ℝ => interiorCylinderPoleChart c
        (twoPointNativePole c (z.2.2 : AddCircle (2*Real.pi)) (T+z.1.2) (by linarith)) 0
        (T+z.1.1,alpha)) z.2.1+
      (Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I)/
        (Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I)-
          Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I))).im := by
  have hf := (interiorCylinderTwoAnglePullback_joint_error_contDiffAt hc hc1 hcrit 0 z ht hs hne).differentiableAt (by simp)
  have hp : HasDerivAt (fun alpha : ℝ => ((z.1.1,z.1.2),(alpha,z.2.2))) ((0,0),(1,0)) z.2.1 :=
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)).prodMk
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have he := (hf.hasFDerivAt.comp_hasDerivAt z.2.1 hp).deriv
  have hs' : Real.artanh c < T+z.1.2 := by linarith
  have ht' : Real.artanh c < T+z.1.1 := by linarith
  have hn := interiorCylinderPoleChart_angular_error_deriv_eq ht'.le hs' hne
  have hsplit := (interiorCylinderPoleChart_force_error_split hc hc1 hcrit ht' hs' hne).2
  simp only [fourCoordinateMixedDerivative,iteratedDeriv_zero,iteratedDeriv_one] at hn
  change deriv (fun alpha : ℝ => interiorCylinderTwoAnglePullback c 0 (T+z.1.1) (T+z.1.2) alpha z.2.2-
    interiorFlatLogTarget z.1.1 z.1.2 alpha z.2.2) z.2.1 = interiorTwoAngleForceError c T 0 ((0,0),(1,0)) z at he
  exact he.symm.trans (hn.symm.trans hsplit)

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Original-coordinate directional interior force error. Radial and angular
components are the evaluation-height and evaluation-angle unit directions. -/
def doublingInteriorPairForceError (d : ℝ) (i k : I) (v : (ℝ × ℝ) × (ℝ × ℝ))
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  interiorTwoAngleForceError (realizationCriticalParameter d) (realizationCriticalHeight d) 0 v
    ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k))

/-- The native strict carrier and original complex separation give actual joint
smoothness; no derivative through an outside-carrier branch is taken. -/
theorem doublingInteriorPairForceError_contDiffAt {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (i k : I) (v : (ℝ × ℝ) × (ℝ × ℝ)) (y : FiniteDoublingCoordinates I J)
    (hi : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i)
    (hk : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y k)
    (hsep : doublingComplexPoint y i ≠ doublingComplexPoint y k) :
    ContDiffAt ℝ ∞ (doublingInteriorPairForceError d i k v) y := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])]
    exact ne_of_gt hd.1
  have hh := interiorTwoAngleForceError_contDiffAt hc.1 hc.2 hcrit 0 v
    ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k)) hi hk hsep
  have hm : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates I J =>
      ((doublingOffset z i,doublingOffset z k),(doublingAngle z i,doublingAngle z k))) y := by
    unfold doublingOffset doublingAngle; fun_prop
  convert! hh.comp y hm using 1

/-- Every joint original-coordinate derivative of a native interior FORCE-error
pair is O(d log(1/d)) on each compact original complex off-diagonal. -/
theorem doublingInteriorPairForceError_allOrders_compact_rate (i k : I) (v : (ℝ × ℝ) × (ℝ × ℝ)) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, doublingComplexPoint y i ≠ doublingComplexPoint y k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorPairForceError d i k v) x‖ ≤ C*d*Real.log (1/d) := by
  let L : FiniteDoublingCoordinates I J →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    { toLinearMap :=
        { toFun := fun y => ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k))
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := by unfold doublingOffset doublingAngle; fun_prop }
  have hLsep : ∀ z ∈ L '' K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact hsep y hy
  obtain ⟨C,hC,hbound⟩ := interiorTwoAngleForceError_allOrders_compact_rate v n (hK.image L.continuous) hLsep
  have hfar := twoPointCriticalCoordinates_eventually_far
    (hK.image (show Continuous (fun y : FiniteDoublingCoordinates I J =>
      ((doublingOffset y i,doublingOffset y k),doublingAngle y i-doublingAngle y k)) by
        unfold doublingOffset doublingAngle; fun_prop))
  refine ⟨C*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hbound,hfar,realizationCriticalErrorScale_eventually_nonneg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdf hscale hdpos hdhalf
  intro x hx
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  have hfz := hdf ((doublingOffset x i,doublingOffset x k),doublingAngle x i-doublingAngle x k)
    (mem_image_of_mem _ hx)
  have hf := interiorTwoAngleForceError_contDiffAt hc.1 hc.2 hcrit 0 v (L x)
    hfz.1 hfz.2 (hLsep (L x) (mem_image_of_mem _ hx))
  have hb := linearPullback_iteratedFDeriv_norm_bound_at L n x hf
  have hm := mul_le_mul_of_nonneg_right (hd 0 (L x) (mem_image_of_mem _ hx))
    (pow_nonneg (norm_nonneg L) n)
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    interiorTwoAngleForceError (realizationCriticalParameter d) (realizationCriticalHeight d) 0 v
      ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k))) x‖ ≤ _
  have hh : ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    interiorTwoAngleForceError (realizationCriticalParameter d) (realizationCriticalHeight d) 0 v
      ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k))) x‖ ≤
      (C*d*Real.log (1/d))*‖L‖^n := by simpa [L] using hb.trans hm
  have hp := mul_nonneg hC.le hscale
  nlinarith only [hh,hp]

/-- Entire other-interior-source contribution to the original full force error. -/
def doublingInteriorWeightedForceError [DecidableEq I] (d : ℝ) (i : I) (v : (ℝ × ℝ) × (ℝ × ℝ))
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*doublingInteriorPairForceError d i k v y

/-- Variable weights and the complete erased source sum retain O(d log(1/d)) at ALL
joint orders on compact subsets of ONE original separated neighborhood. -/
theorem doublingInteriorWeightedForceError_open_allOrders_rate [DecidableEq I]
    (v : (ℝ × ℝ) × (ℝ × ℝ)) (y0 : FiniteDoublingCoordinates I J) (hinj : Function.Injective (doublingComplexPoint y0)) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ y ∈ U, Function.Injective (doublingComplexPoint y)) ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ContDiffOn ℝ ∞ (doublingInteriorWeightedForceError d i v) U) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I, ‖iteratedFDeriv ℝ n (doublingInteriorWeightedForceError d i v) x‖ ≤ C*(d*Real.log (1/d)) := by
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  have hc : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingComplexPoint y i) y0 := by
    intro i; unfold doublingComplexPoint doublingOffset doublingAngle; fun_prop
  have hnear := hbounded.and (finiteCentres_eventually_injective doublingComplexPoint y0 hc hinj)
  obtain ⟨U,hdata,hU,hyU⟩ := mem_nhds_iff.mp hnear
  have hg (k : I) : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y k) U := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y k) x := by
      unfold doublingFullWeight; fun_prop
    exact hh.contDiffWithinAt
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hsmooth : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i k : I, i ≠ k →
      ContDiffOn ℝ ∞ (doublingInteriorPairForceError d i k v) U := by
    filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
    intro i k hne x hx
    exact (doublingInteriorPairForceError_contDiffAt ⟨hdpos,hdhalf⟩ i k v x
      (hgeom (doublingOffset x i) ((hdata hx).1 i)).1
      (hgeom (doublingOffset x k) ((hdata hx).1 k)).1
      (fun he => hne ((hdata hx).2 he))).contDiffWithinAt
  refine ⟨U,hU,hyU,fun y hy => (hdata hy).2,?_,?_⟩
  · filter_upwards [hsmooth] with d hd
    intro i
    exact ContDiffOn.sum (fun k hk => (hg k).mul (hd i k (Ne.symm (Finset.mem_erase.mp hk).1)))
  · intro K hK hKU n
    let P := {p : I × I // p.1 ≠ p.2}
    have hpair : ∀ p : P, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingFullWeight y p.1.2*doublingInteriorPairForceError d p.1.1 p.1.2 v y) x‖ ≤ C*(d*Real.log (1/d)) := by
      intro p
      exact compactSmoothMultiplier_allOrders_source_rate hU hK hKU (hg p.1.2)
        realizationCriticalErrorScale_eventually_nonneg
        (hsmooth.mono (fun d hd => hd p.1.1 p.1.2 p.2))
        (fun m => by
          simpa only [mul_assoc] using doublingInteriorPairForceError_allOrders_compact_rate p.1.1 p.1.2 v m hK
            (fun y hy he => p.2 ((hdata (hKU hy)).2 he))) n
    choose A hA hbound using hpair
    let C0 := (∑ p : P, A p)+1
    have hsum : 0 ≤ ∑ p : P, A p := Finset.sum_nonneg (fun p _ => (hA p).le)
    have hC0 : 0 < C0 := by dsimp [C0]; linarith
    refine ⟨(Fintype.card I+1 : ℝ)*C0,by positivity,?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound,hsmooth,realizationCriticalErrorScale_eventually_nonneg,self_mem_nhdsWithin] with d hd hs hscale hdpos
    intro x hx i
    have hterm (k : I) (hk : k ∈ Finset.univ.erase i) : ContDiffAt ℝ n
        (fun y : FiniteDoublingCoordinates I J =>
          doublingFullWeight y k*doublingInteriorPairForceError d i k v y) x :=
      (((hg k).contDiffAt (hU.mem_nhds (hKU hx))).mul
        ((hs i k (Ne.symm (Finset.mem_erase.mp hk).1)).contDiffAt (hU.mem_nhds (hKU hx)))).of_le (by simp)
    change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*doublingInteriorPairForceError d i k v y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hterm]
    have hb (k : I) (hk : k ∈ Finset.univ.erase i) :
        ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingFullWeight y k*doublingInteriorPairForceError d i k v y) x‖ ≤ C0*(d*Real.log (1/d)) := by
      let p : P := ⟨(i,k),Ne.symm (Finset.mem_erase.mp hk).1⟩
      have hle : A p ≤ ∑ q : P, A q := Finset.single_le_sum
        (fun q _ => (hA q).le) (Finset.mem_univ _)
      exact (hd p x hx).trans (mul_le_mul_of_nonneg_right
        (show A p ≤ C0 by dsimp [C0]; linarith) hscale)
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase i, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingFullWeight y k*doublingInteriorPairForceError d i k v y) x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.univ.erase i, C0*(d*Real.log (1/d)) := Finset.sum_le_sum hb
      _ ≤ ∑ k : I, C0*(d*Real.log (1/d)) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun k _ _ => mul_nonneg hC0.le hscale)
      _ ≤ (Fintype.card I+1 : ℝ)*C0*(d*Real.log (1/d)) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        nlinarith only [mul_nonneg hC0.le hscale]


/-- BOTH original-coordinate directions equal the actual evaluation-centred
SOURCE-FIXED native force coefficients, with their exact complex targets. -/
theorem doublingInteriorPairForceError_eq_native {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i k : I) (hi : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i)
    (hk : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y k)
    (hsep : doublingComplexPoint y i ≠ doublingComplexPoint y k) :
    let A := criticalFiniteDoublingData d y hdom
    let q := doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)
    (doublingInteriorPairForceError d i k ((1,0),(0,0)) y =
      deriv (fun t : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
        (A.fullPole k) (A.fullPole i).1.2 (t,0)) (A.fullPole i).1.1-q.re) ∧
    (doublingInteriorPairForceError d i k ((0,0),(1,0)) y =
      deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
        (A.fullPole k) (A.fullPole i).1.2 ((A.fullPole i).1.1,phi)) 0+q.im) := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])]
    exact hd.1.ne'
  have hr := interiorTwoAngleForceError_radial_eq_native hc.1 hc.2 hcrit
    ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k)) hi hk hsep
  have ha := interiorTwoAngleForceError_angular_eq_native hc.1 hc.2 hcrit
    ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k)) hi hk hsep
  dsimp only
  change (doublingInteriorPairForceError d i k ((1,0),(0,0)) y =
    deriv (fun t : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
      ((criticalFiniteDoublingData d y hdom).fullPole k)
      (doublingAngle y i : AddCircle (2*Real.pi)) (t,0))
      (realizationCriticalHeight d+doublingOffset y i)-_) ∧
    (doublingInteriorPairForceError d i k ((0,0),(1,0)) y =
    deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
      ((criticalFiniteDoublingData d y hdom).fullPole k)
      (doublingAngle y i : AddCircle (2*Real.pi)) (realizationCriticalHeight d+doublingOffset y i,phi)) 0+_)
  rw [interiorCylinderPoleChart_radial_real_base,interiorCylinderPoleChart_angular_real_base]
  exact ⟨hr,ha⟩

/-- Exact adapters for the ENTIRE original weighted radial and angular
interior interaction sums in the full-force residual decomposition. -/
theorem doublingInteriorWeightedForceError_eq_native [DecidableEq I] {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hfar : ∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i)
    (hinj : Function.Injective (doublingComplexPoint y)) (i : I) :
    let A := criticalFiniteDoublingData d y hdom
    let q := fun k => doublingComplexPoint y i/(doublingComplexPoint y i-doublingComplexPoint y k)
    (doublingInteriorWeightedForceError d i ((1,0),(0,0)) y =
      ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (deriv (fun t : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
          (A.fullPole k) (A.fullPole i).1.2 (t,0)) (A.fullPole i).1.1-(q k).re)) ∧
    (doublingInteriorWeightedForceError d i ((0,0),(1,0)) y =
      ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (deriv (fun phi : ℝ => interiorCylinderPoleChart (realizationCriticalParameter d)
          (A.fullPole k) (A.fullPole i).1.2 ((A.fullPole i).1.1,phi)) 0+(q k).im)) := by
  dsimp only
  constructor
  all_goals
    unfold doublingInteriorWeightedForceError
    apply Finset.sum_congr rfl
    intro k hk
    have hh := doublingInteriorPairForceError_eq_native hd y hdom i k (hfar i) (hfar k)
      (fun he => (Finset.mem_erase.mp hk).1 (hinj he).symm)
  · rw [hh.1]
  · rw [hh.2]

end SteklovLean.Realization.Finite


