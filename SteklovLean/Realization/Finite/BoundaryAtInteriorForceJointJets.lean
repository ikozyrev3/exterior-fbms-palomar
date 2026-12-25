module

public import SteklovLean.Realization.Finite.BoundaryForceWeightedJets
public import SteklovLean.Realization.Finite.BoundaryHeightNeighborhoodRate
public import SteklovLean.Realization.Finite.InteriorBoundaryForceJointJets
public import SteklovLean.Realization.Finite.NonreflectedJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Original unwrapped source/observation coordinates of a boundary pole jet. -/
def doublingBoundaryAtInteriorJet (m l : ℕ) (d : ℝ) (i : I) (j : J)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  boundaryPoleJetSeries m l (realizationCriticalParameter d)
    (realizationCriticalHeight d+doublingOffset y i) (doublingAngle y i-doublingBoundaryAngle y j)

/-- Genuine joint smoothness of every original boundary jet on the strict far carrier. -/
theorem doublingBoundaryAtInteriorJet_contDiffAt (m l : ℕ) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I) (j : J) (x : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) :
    ContDiffAt ℝ ∞ (doublingBoundaryAtInteriorJet m l d i j) x := by
  have hc := realizationCriticalParameter_ge_half hd.2.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)).2
  have hp : (realizationCriticalHeight d+doublingOffset x i,doublingAngle x i-doublingBoundaryAngle x j) ∈
      Ioi (Real.artanh (realizationCriticalParameter d)+1) ×ˢ (univ : Set ℝ) := ⟨hfar,mem_univ _⟩
  have hs := (boundaryPoleJetSeries_joint_contDiffOn m l hc hc1).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
  have hm : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      (realizationCriticalHeight d+doublingOffset y i,doublingAngle y i-doublingBoundaryAngle y j)) x := by
    unfold doublingOffset doublingAngle doublingBoundaryAngle; fun_prop
  convert! hs.comp x hm using 1

/-- ALL joint original-coordinate derivatives of every boundary jet have
O(d^10) on arbitrary compact original configurations. -/
theorem doublingBoundaryAtInteriorJet_allOrders_compact_rate (m l : ℕ) (i : I) (j : J) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBoundaryAtInteriorJet m l d i j) x‖ ≤ C*d^(10 : ℕ) := by
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  obtain ⟨B,hB⟩ := (hK.image hoff).bddAbove_image continuous_abs.continuousOn
  obtain ⟨A,hA,hbound⟩ := boundaryPoleJetSeries_joint_allOrders_critical_compact_bound n m l (hK.image hoff)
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
  refine ⟨A*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hbound,hgeometry (max B 0) (le_max_right _ _),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hgeom hdpos hdhalf
  intro x hx
  have hxb : |doublingOffset x i| ≤ max B 0 :=
    (hB (mem_image_of_mem abs (mem_image_of_mem _ hx))).trans (le_max_left B 0)
  have hc := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)).2
  have hp : (realizationCriticalHeight d+doublingOffset x i,doublingAngle x i-doublingBoundaryAngle x j) ∈
      Ioi (Real.artanh (realizationCriticalParameter d)+1) ×ˢ (univ : Set ℝ) :=
    ⟨(hgeom (doublingOffset x i) hxb).1,mem_univ _⟩
  have hs := (boundaryPoleJetSeries_joint_contDiffOn m l hc hc1).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
  have hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => boundaryPoleJetSeries m l (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1) q.2) (L x) := by
    convert! hs.comp (L x) (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      (realizationCriticalHeight d+q.1,q.2)) (L x) by fun_prop) using 1
  have hb := linearPullback_iteratedFDeriv_norm_bound_at L n x hf
  have hm := mul_le_mul_of_nonneg_right (hd (doublingOffset x i) (mem_image_of_mem _ hx)
    (doublingAngle x i-doublingBoundaryAngle x j)) (pow_nonneg (norm_nonneg L) n)
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    boundaryPoleJetSeries m l (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)
      (doublingAngle y i-doublingBoundaryAngle y j)) x‖ ≤ _
  have hh : ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    boundaryPoleJetSeries m l (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)
      (doublingAngle y i-doublingBoundaryAngle y j)) x‖ ≤ (A*d^10)*‖L‖^n := by
    simpa [L] using hb.trans hm
  have hp : 0 ≤ A*d^10 := by positivity
  nlinarith only [hh,hp]

/-- Actual radial zero mode of the boundary-source force, including its
apparently singular criticality denominator. -/
def doublingBoundaryForceZeroMode (d : ℝ) (i : I) (y : FiniteDoublingCoordinates I J) : ℝ :=
  (1-radialW (realizationCriticalHeight d+doublingOffset y i)^2)/(2*d)

/-- Every joint zero-mode force jet is O(d), derived from the sharp d^20
numerator jets; the denominator is retained explicitly. -/
theorem doublingBoundaryForceZeroMode_allOrders_compact_rate (i : I) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBoundaryForceZeroMode d i) x‖ ≤ C*d := by
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  obtain ⟨B,hB⟩ := (hK.image hoff).bddAbove_image continuous_abs.continuousOn
  obtain ⟨A,hA,hbound⟩ := one_sub_radialW_sq_critical_allOrders_bound n
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingOffset y i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := hoff }
  let C := A*Real.exp (2*max B 0)*(‖L‖^n+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hdpos hd1
  intro x hx
  have hd : 0 < d := hdpos
  have hxb : |doublingOffset x i| ≤ max B 0 :=
    (hB (mem_image_of_mem abs (mem_image_of_mem _ hx))).trans (le_max_left B 0)
  have hf : ContDiffOn ℝ ∞ (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) univ := by
    fun_prop
  have hb := scalarLinearPullback_iteratedFDeriv_bound L isOpen_univ hf n (x := x) (mem_univ (L x))
  have hm := mul_le_mul_of_nonneg_right (hbound d (max B 0) (doublingOffset x i) hdpos hxb)
    (pow_nonneg (norm_nonneg L) n)
  have hnum : ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      1-radialW (realizationCriticalHeight d+doublingOffset y i)^2) x‖ ≤ C*d^20 := by
    have hp : 0 ≤ A*Real.exp (2*max B 0)*d^20 := by positivity
    exact hb.trans (hm.trans (by dsimp [C]; nlinarith only [hp]))
  have hsm : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      1-radialW (realizationCriticalHeight d+doublingOffset y i)^2) x := by
    unfold doublingOffset; fun_prop
  have he : doublingBoundaryForceZeroMode d i = (fun y : FiniteDoublingCoordinates I J =>
      (1/(2*d)) • (1-radialW (realizationCriticalHeight d+doublingOffset y i)^2)) := by
    funext y
    simp only [doublingBoundaryForceZeroMode,smul_eq_mul,div_eq_mul_inv,one_mul]
    ring
  rw [he]
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    (1/(2*d)) • (1-radialW (realizationCriticalHeight d+doublingOffset y i)^2)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1/(2*d))]
  have hp20 : d^(20 : ℕ) ≤ d^2 := by
    calc
      d^20 = d^2*d^18 := by ring
      _ ≤ d^2*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hdpos) hd1.le) (sq_nonneg d)
      _ = d^2 := mul_one _
  have hh := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 1/(2*d))
  apply hh.trans
  calc
    (1/(2*d))*(C*d^20) = (C*d^20)/(2*d) := by ring
    _ ≤ C*d := (div_le_iff₀ (by positivity : 0 < 2*d)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hp20 hC.le,mul_nonneg hC.le (sq_nonneg d)])

/-- Original boundary-source force at an interior observation: true selects
radial, false angular. The full radial zero mode is retained. -/
def doublingBoundaryAtInteriorForce (radial : Bool) (d : ℝ) (i : I) (j : J)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  if radial then doublingBoundaryForceZeroMode d i y+doublingBoundaryAtInteriorJet 1 0 d i j y
    else doublingBoundaryAtInteriorJet 0 1 d i j y

/-- Actual joint smoothness of both source-fixed native force coefficients. -/
theorem doublingBoundaryAtInteriorForce_contDiffAt (radial : Bool) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I) (j : J) (x : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) :
    ContDiffAt ℝ ∞ (doublingBoundaryAtInteriorForce radial d i j) x := by
  cases radial
  · exact doublingBoundaryAtInteriorJet_contDiffAt 0 1 hd i j x hfar
  · have hz : ContDiffAt ℝ ∞ (doublingBoundaryForceZeroMode d i) x := by
      unfold doublingBoundaryForceZeroMode doublingOffset; fun_prop
    exact hz.add (doublingBoundaryAtInteriorJet_contDiffAt 1 0 hd i j x hfar)

/-- Both original source-fixed force coefficients have O(d) at EVERY joint
original-coordinate order, with their genuine radial zero mode included. -/
theorem doublingBoundaryAtInteriorForce_allOrders_compact_rate (radial : Bool) (i : I) (j : J) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBoundaryAtInteriorForce radial d i j) x‖ ≤ C*d := by
  obtain ⟨Cz,hCz,hzr⟩ := doublingBoundaryForceZeroMode_allOrders_compact_rate i n hK
  obtain ⟨Cr,hCr,hrr⟩ := doublingBoundaryAtInteriorJet_allOrders_compact_rate 1 0 i j n hK
  obtain ⟨Ca,hCa,har⟩ := doublingBoundaryAtInteriorJet_allOrders_compact_rate 0 1 i j n hK
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  obtain ⟨B,hB⟩ := (hK.image hoff).bddAbove_image continuous_abs.continuousOn
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨Cz+Cr+Ca,by positivity,?_⟩
  filter_upwards [hzr,hrr,har,hgeometry (max B 0) (le_max_right _ _),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hzd hrd had hgeom hdpos hdhalf
  intro x hx
  have hd : 0 < d := hdpos
  have hp10 : d^(10 : ℕ) ≤ d := by
    calc
      d^10 = d*d^9 := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le (by linarith)) hd.le
      _ = d := mul_one _
  have hr := (hrd x hx).trans (mul_le_mul_of_nonneg_left hp10 hCr.le)
  have ha := (had x hx).trans (mul_le_mul_of_nonneg_left hp10 hCa.le)
  cases radial
  · change ‖iteratedFDeriv ℝ n (doublingBoundaryAtInteriorJet 0 1 d i j) x‖ ≤ _
    nlinarith only [ha,mul_nonneg hCz.le hd.le,mul_nonneg hCr.le hd.le]
  · have hz : ContDiffAt ℝ ∞ (doublingBoundaryForceZeroMode d i) x := by
      unfold doublingBoundaryForceZeroMode doublingOffset; fun_prop
    have hxb : |doublingOffset x i| ≤ max B 0 :=
      (hB (mem_image_of_mem abs (mem_image_of_mem _ hx))).trans (le_max_left B 0)
    have hs := doublingBoundaryAtInteriorJet_contDiffAt 1 0 ⟨hd,hdhalf⟩ i j x
      (hgeom (doublingOffset x i) hxb).1
    change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      doublingBoundaryForceZeroMode d i y+doublingBoundaryAtInteriorJet 1 0 d i j y) x‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply (hz.of_le (by simp)) (hs.of_le (by simp))]
    have hh := norm_add_le (iteratedFDeriv ℝ n (doublingBoundaryForceZeroMode d i) x)
      (iteratedFDeriv ℝ n (doublingBoundaryAtInteriorJet 1 0 d i j) x)
    nlinarith only [hh,hzd x hx,hr,mul_nonneg hCa.le hd.le]

/-- Exact native adapter to BOTH original boundary-source terms of the full
force decomposition, including the original representative angle and criticality. -/
theorem doublingBoundaryAtInteriorForce_eq_native (radial : Bool) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i : I) (j : J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i) :
    let A := criticalFiniteDoublingData d y hdom
    let t := realizationCriticalHeight d+doublingOffset y i
    let phi := Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))
    doublingBoundaryAtInteriorForce radial d i j y =
      if radial then deriv (fun s : ℝ => boundaryCylinderPolePullback (realizationCriticalParameter d)
        (A.boundaryAngle j) s (phi+0)) t
      else deriv (fun alpha : ℝ => boundaryCylinderPolePullback (realizationCriticalParameter d)
        (A.boundaryAngle j) t (phi+alpha)) 0 := by
  dsimp only
  let A := criticalFiniteDoublingData d y hdom
  let phi := Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))
  have hc := realizationCriticalParameter_ge_half hd.2.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)).2
  have ha : (phi : Real.Angle) = ((doublingAngle y i-doublingBoundaryAngle y j : ℝ) : Real.Angle) := by
    simp only [phi,A,criticalFiniteDoublingData,Real.Angle.coe_toReal,Real.Angle.coe_sub]
    rfl
  cases radial
  · have hh := (boundaryCylinderPolePullback_hasDerivAt_angular hc hc1 hfar.le (A.boundaryAngle j) (phi+0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add phi)
    have he := hh.deriv
    simp only [add_zero,mul_one] at he
    rw [boundaryPoleJetSeries_eq_of_coe_eq 0 1 _ _ _ _ ha] at he
    exact he.symm
  · have hh := (boundaryCylinderPolePullback_hasDerivAt_radial hc hc1 hfar (A.boundaryAngle j) phi).deriv
    rw [boundaryPoleJetSeries_eq_of_coe_eq 1 0 _ _ _ _ ha,
      realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])] at hh
    simpa only [doublingBoundaryAtInteriorForce,Bool.true_eq,ite_true,doublingBoundaryForceZeroMode,
      doublingBoundaryAtInteriorJet,add_zero] using hh.symm
/-- Complete original boundary-source contribution to a FULL force. -/
def doublingBoundaryAtInteriorWeightedForce {I J : Type*} [Fintype J]
    (radial : Bool) (d : ℝ) (i : I) (y : FiniteDoublingCoordinates I J) : ℝ :=
  ∑ j, doublingBoundaryWeight y j*doublingBoundaryAtInteriorForce radial d i j y

/-- ALL joint source-coordinate jets of the ENTIRE variable-weighted boundary
source force are O(d) on compact subsets of ONE fixed neighborhood.
No separation between full and boundary angles is required. -/
theorem doublingBoundaryAtInteriorWeightedForce_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (radial : Bool) (y0 : FiniteDoublingCoordinates I J) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I,
        ContDiffOn ℝ ∞ (doublingBoundaryAtInteriorWeightedForce radial d i) U) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I,
          ‖iteratedFDeriv ℝ n (doublingBoundaryAtInteriorWeightedForce radial d i) x‖ ≤ C*d := by
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  obtain ⟨U,hdata,hU,hyU⟩ := mem_nhds_iff.mp hbounded
  have hg (j : J) : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) U := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    exact hh.contDiffWithinAt
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hsmooth : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ∀ j : J,
      ContDiffOn ℝ ∞ (doublingBoundaryAtInteriorForce radial d i j) U := by
    filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
    intro i j x hx
    exact (doublingBoundaryAtInteriorForce_contDiffAt radial ⟨hdpos,hdhalf⟩ i j x
      (hgeom (doublingOffset x i) (hdata hx i)).1).contDiffWithinAt
  refine ⟨U,hU,hyU,?_,?_⟩
  · filter_upwards [hsmooth] with d hd
    intro i
    exact ContDiffOn.sum (fun j _ => (hg j).mul (hd i j))
  · intro K hK hKU n
    have hpair : ∀ p : I × J, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y p.2*doublingBoundaryAtInteriorForce radial d p.1 p.2 y) x‖ ≤ C*d := by
      intro p
      exact compactSmoothMultiplier_allOrders_linear_rate hU hK hKU (hg p.2)
        (hsmooth.mono (fun d hd => hd p.1 p.2))
        (fun m => doublingBoundaryAtInteriorForce_allOrders_compact_rate radial p.1 p.2 m hK) n
    choose A hA hbound using hpair
    let C0 := (∑ p : I × J, A p)+1
    have hsum : 0 ≤ ∑ p : I × J, A p := Finset.sum_nonneg (fun p _ => (hA p).le)
    have hC0 : 0 < C0 := by dsimp [C0]; linarith
    refine ⟨(Fintype.card J+1 : ℝ)*C0,by positivity,?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound,hsmooth,self_mem_nhdsWithin] with d hd hs hdpos
    intro x hx i
    have hterm (j : J) (_ : j ∈ Finset.univ) : ContDiffAt ℝ n
        (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y j*doublingBoundaryAtInteriorForce radial d i j y) x :=
      (((hg j).contDiffAt (hU.mem_nhds (hKU hx))).mul
        ((hs i j).contDiffAt (hU.mem_nhds (hKU hx)))).of_le (by simp)
    change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      ∑ j, doublingBoundaryWeight y j*doublingBoundaryAtInteriorForce radial d i j y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hterm]
    have hb (j : J) : ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        doublingBoundaryWeight y j*doublingBoundaryAtInteriorForce radial d i j y) x‖ ≤ C0*d := by
      have hle : A (i,j) ≤ ∑ p : I × J, A p := Finset.single_le_sum
        (fun p _ => (hA p).le) (Finset.mem_univ _)
      exact (hd (i,j) x hx).trans (mul_le_mul_of_nonneg_right
        (show A (i,j) ≤ C0 by dsimp [C0]; linarith) (le_of_lt hdpos))
    calc
      _ ≤ ∑ j, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y j*doublingBoundaryAtInteriorForce radial d i j y) x‖ := norm_sum_le _ _
      _ ≤ ∑ j : J, C0*d := Finset.sum_le_sum (fun j _ => hb j)
      _ ≤ (Fintype.card J+1 : ℝ)*C0*d := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        nlinarith only [mul_pos hC0 (show 0 < d from hdpos)]

/-- Exact complete weighted boundary-source sum in the original full-force
residual decomposition; source and evaluation carriers and angle branch remain explicit. -/
theorem doublingBoundaryAtInteriorWeightedForce_eq_native (radial : Bool) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i : I) (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i) :
    let A := criticalFiniteDoublingData d y hdom
    let t := realizationCriticalHeight d+doublingOffset y i
    let phi := fun j => Real.Angle.toReal (((A.fullPole i).1.2 : Real.Angle)-(A.boundaryAngle j : Real.Angle))
    doublingBoundaryAtInteriorWeightedForce radial d i y =
      ∑ j, doublingBoundaryWeight y j*(if radial then deriv (fun s : ℝ =>
        boundaryCylinderPolePullback (realizationCriticalParameter d) (A.boundaryAngle j) s (phi j+0)) t
        else deriv (fun alpha : ℝ => boundaryCylinderPolePullback (realizationCriticalParameter d)
          (A.boundaryAngle j) t (phi j+alpha)) 0) := by
  dsimp only
  unfold doublingBoundaryAtInteriorWeightedForce
  apply Finset.sum_congr rfl
  intro j hj
  rw [doublingBoundaryAtInteriorForce_eq_native radial hd y hdom i j hfar]

end SteklovLean.Realization.Finite


