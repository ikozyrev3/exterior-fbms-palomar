module

public import SteklovLean.Realization.Finite.BoundaryHeightJointJets
public import SteklovLean.Realization.Finite.BoundaryHeightNeighborhoodRate
public import SteklovLean.Realization.Finite.BoundaryHeightScalarJointJets
public import SteklovLean.Realization.Finite.InteriorBoundaryForceJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual native field value of one moving interior pole at a
moving boundary observation point. The strict original pole carrier is explicit. -/
def doublingInteriorBoundaryValue {I J : Type*}
    (d : ℝ) (i : I) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ := by
  classical
  exact if h : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i then
    let p : InteriorCylinderPole (realizationCriticalParameter d) :=
      ⟨(⟨realizationCriticalHeight d+doublingOffset y i,h.le⟩,
        (doublingAngle y i : AddCircle (2*Real.pi))),h⟩
    interiorCylinderPoleFieldExtension (realizationCriticalParameter d) p
      (boundaryCylinderPoint (realizationCriticalParameter d)
        (doublingBoundaryAngle y j : AddCircle (2*Real.pi)))
    else 0

/-- Exact native adapter with the original factor TWO, source motion and
UNWRAPPED original angle difference. The representative branch disappears by proof. -/
theorem doublingInteriorBoundaryValue_eq_jetSeries {I J : Type*}
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I) (j : J)
    (y : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 ≤ realizationCriticalHeight d+doublingOffset y i) :
    doublingInteriorBoundaryValue d i j y =
      2*boundaryPoleJetSeries 0 0 (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i) (doublingAngle y i-doublingBoundaryAngle y j) := by
  have hproper : Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i := by linarith
  have hc := realizationCriticalParameter_ge_half hd.2.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)).2
  let p : InteriorCylinderPole (realizationCriticalParameter d) :=
    ⟨(⟨realizationCriticalHeight d+doublingOffset y i,hproper.le⟩,
      (doublingAngle y i : AddCircle (2*Real.pi))),hproper⟩
  rw [doublingInteriorBoundaryValue,dite_eq_left hproper]
  have hh := interiorCylinderPoleFieldExtension_boundary_eq_jetSeries hc hc1 p hfar
    (doublingBoundaryAngle y j : AddCircle (2*Real.pi)) 0
  simp only [AddCircle.coe_zero,add_zero,sub_zero] at hh
  have ha : ((Real.Angle.toReal ((p.1.2 : AddCircle (2*Real.pi))-
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) : ℝ) : Real.Angle) =
      ((doublingAngle y i-doublingBoundaryAngle y j : ℝ) : Real.Angle) := by
    simp only [Real.Angle.coe_toReal,Real.Angle.coe_sub,p]
    rfl
  rw [boundaryPoleJetSeries_eq_of_coe_eq 0 0 _ _ _ _ ha] at hh
  exact hh

/-- Every joint original-coordinate derivative of the ACTUAL moving interior
source's boundary field value is O(d^10) on every compact source carrier.
The strict native pole domain is concluded locally before differentiating. -/
theorem doublingInteriorBoundaryValue_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I) (j : J) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryValue d i j) x‖ ≤ C*d^(10 : ℕ) := by
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  let Ki := (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) '' K
  have hKi : IsCompact Ki := hK.image hoff
  obtain ⟨B,hB⟩ := hKi.bddAbove_image continuous_abs.continuousOn
  obtain ⟨A,hA,hbound⟩ := boundaryPoleJetSeries_joint_allOrders_critical_compact_bound n 0 0 hKi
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
  let F := fun q : ℝ × ℝ => boundaryPoleJetSeries 0 0 (realizationCriticalParameter d)
    (realizationCriticalHeight d+q.1) q.2
  let V : Set (ℝ × ℝ) := {q | Real.artanh (realizationCriticalParameter d)+1 <
    realizationCriticalHeight d+q.1}
  have hV : IsOpen V := by
    change IsOpen ((fun q : ℝ × ℝ => realizationCriticalHeight d+q.1) ⁻¹'
      Ioi (Real.artanh (realizationCriticalParameter d)+1))
    exact isOpen_Ioi.preimage (by fun_prop)
  have hF : ContDiffOn ℝ ∞ F V := by
    apply (boundaryPoleJetSeries_joint_contDiffOn 0 0 hc hc1).comp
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
  have he : doublingInteriorBoundaryValue d i j =ᶠ[𝓝 x]
      (fun y => (2 : ℝ)*F (L y)) := by
    have hh : ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
        realizationCriticalHeight d+doublingOffset y i) x := continuousAt_const.add hoff.continuousAt
    filter_upwards [hh.eventually (Ioi_mem_nhds hfar)] with y hy
    exact doublingInteriorBoundaryValue_eq_jetSeries hdom i j y hy.le
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  change ‖iteratedFDeriv ℝ n (fun y => (2 : ℝ) • F (L y)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hfx.of_le (by simp)),norm_smul]
  rw [show ‖(2 : ℝ)‖ = 2 by norm_num]
  have hp : 0 ≤ A*d^10 := mul_nonneg hA.le (pow_nonneg (le_of_lt hdpos) 10)
  nlinarith only [hjet,hp]

/-- Exact adapter back to the original criticalFiniteDoublingData field,
with its native source/target carriers and field value. -/
theorem doublingInteriorBoundaryValue_eq_native {I J : Type*}
    (d : ℝ) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
      realizationCriticalHeight d+doublingOffset y i) (i : I) (j : J) :
    doublingInteriorBoundaryValue d i j y =
      interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).fullPole i)
        (boundaryCylinderPoint (realizationCriticalParameter d)
          ((criticalFiniteDoublingData d y hdom).boundaryAngle j)) := by
  rw [doublingInteriorBoundaryValue,dite_eq_left (hdom i)]
  rfl
/-- Actual joint smoothness is derived on the strict native far domain,
with both source and observation coordinates varying. -/
theorem doublingInteriorBoundaryValue_contDiffAt
    {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I) (j : J)
    (x : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) :
    ContDiffAt ℝ ∞ (doublingInteriorBoundaryValue d i j) x := by
  have hc := realizationCriticalParameter_ge_half hd.2.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)).2
  have hp : (realizationCriticalHeight d+doublingOffset x i,doublingAngle x i-doublingBoundaryAngle x j) ∈
      Ioi (Real.artanh (realizationCriticalParameter d)+1) ×ˢ (univ : Set ℝ) := ⟨hfar,mem_univ _⟩
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      boundaryPoleJetSeries 0 0 (realizationCriticalParameter d) p.1 p.2)
      (realizationCriticalHeight d+doublingOffset x i,doublingAngle x i-doublingBoundaryAngle x j) :=
    (boundaryPoleJetSeries_joint_contDiffOn 0 0 hc hc1).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
  have hg : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      (realizationCriticalHeight d+doublingOffset y i,doublingAngle y i-doublingBoundaryAngle y j)) x := by
    unfold doublingOffset doublingAngle doublingBoundaryAngle; fun_prop
  have hf : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      2*boundaryPoleJetSeries 0 0 (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i) (doublingAngle y i-doublingBoundaryAngle y j)) x :=
    by
      apply contDiffAt_const.mul
      convert! hs.comp x hg using 1
  apply hf.congr_of_eventuallyEq
  have hh : ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
      realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
  filter_upwards [hh.eventually (Ioi_mem_nhds hfar)] with y hy
  exact doublingInteriorBoundaryValue_eq_jetSeries hd i j y hy.le

/-- Original variable full source weight multiplying the ACTUAL native coefficient. -/
def doublingInteriorBoundaryWeightedValuePair {I J : Type*}
    (d : ℝ) (i : I) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ :=
  doublingFullWeight y i*doublingInteriorBoundaryValue d i j y

/-- One fixed bounded neighborhood supports smooth weighted
interior pairs and all joint-order source rates on arbitrary compact subsets. -/
theorem doublingInteriorBoundaryWeightedValuePair_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J) :
    ∃ V : Set (FiniteDoublingCoordinates I J), IsOpen V ∧ y0 ∈ V ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ∀ j : J,
        ContDiffOn ℝ ∞ (doublingInteriorBoundaryWeightedValuePair d i j) V) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ V →
      ∀ i : I, ∀ j : J, ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedValuePair d i j) x‖ ≤ C*d := by
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  obtain ⟨V,hV,hVopen,hyV⟩ := mem_nhds_iff.mp hbounded
  have hg (i : I) (j : J) : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      doublingFullWeight y i) V := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
      unfold doublingFullWeight; fun_prop
    exact h1.contDiffWithinAt
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ∀ j : J,
      ContDiffOn ℝ ∞ (doublingInteriorBoundaryValue d i j) V := by
    filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
    intro i j x hx
    exact (doublingInteriorBoundaryValue_contDiffAt ⟨hdpos,hdhalf⟩ i j x
      (hgeom (doublingOffset x i) (hV hx i)).1).contDiffWithinAt
  refine ⟨V,hVopen,hyV,?_,?_⟩
  · filter_upwards [hf] with d hd
    intro i j
    exact (hg i j).mul (hd i j)
  · intro K hK hKV i j
    have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryValue d i j) x‖ ≤ C*d := by
      intro n
      obtain ⟨C,hC,hbound⟩ := doublingInteriorBoundaryValue_allOrders_compact_rate i j n hK
      refine ⟨C,hC,?_⟩
      filter_upwards [hbound,self_mem_nhdsWithin,
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with d hd hdpos hd1
      intro x hx
      have hd0 : 0 < d := hdpos
      have hp : d^(10 : ℕ) ≤ d := by
        calc
          d^10 = d*d^9 := by ring
          _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd0.le hd1.le) hd0.le
          _ = d := mul_one d
      exact (hd x hx).trans (mul_le_mul_of_nonneg_left hp hC.le)
    exact compactSmoothMultiplier_allOrders_linear_rate hVopen hK hKV (hg i j)
      (hf.mono (fun d hd => hd i j)) hr

/-- Complete original weighted contribution of ALL interior sources to
one boundary height. -/
def doublingInteriorBoundaryWeightedValue {I J : Type*} [Fintype I]
    (d : ℝ) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ :=
  ∑ i, doublingInteriorBoundaryWeightedValuePair d i j y

/-- Every joint derivative of the ENTIRE weighted interior-source sum is
O(d), uniformly over boundary observations on compact subsets of one fixed neighborhood. -/
theorem doublingInteriorBoundaryWeightedValue_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J) :
    ∃ V : Set (FiniteDoublingCoordinates I J), IsOpen V ∧ y0 ∈ V ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j : J,
        ContDiffOn ℝ ∞ (doublingInteriorBoundaryWeightedValue d j) V) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ V →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j : J,
          ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedValue d j) x‖ ≤ C*d := by
  obtain ⟨V,hV,hyV,hsmooth,hpair⟩ := doublingInteriorBoundaryWeightedValuePair_open_allOrders_rate y0
  refine ⟨V,hV,hyV,?_,?_⟩
  · filter_upwards [hsmooth] with d hd
    intro j
    exact ContDiffOn.sum (fun i _ => hd i j)
  · intro K hK hKV n
    choose A hA hbound using (fun p : I × J => hpair K hK hKV p.1 p.2 n)
    let D := (∑ p : I × J, A p)+1
    have hsum : 0 ≤ ∑ p : I × J, A p := Finset.sum_nonneg (fun p _ => (hA p).le)
    have hD : 0 < D := by dsimp [D]; linarith
    refine ⟨(Fintype.card I+1 : ℝ)*D,by positivity,?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound,hsmooth,self_mem_nhdsWithin] with d hd hs hdpos
    intro x hx j
    have hterm (i : I) (_ : i ∈ Finset.univ) :
        ContDiffAt ℝ n (doublingInteriorBoundaryWeightedValuePair d i j) x :=
      ((hs i j).contDiffAt (hV.mem_nhds (hKV hx))).of_le (by simp)
    change ‖iteratedFDeriv ℝ n (fun y => ∑ i, doublingInteriorBoundaryWeightedValuePair d i j y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hterm]
    have hb (i : I) : ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedValuePair d i j) x‖ ≤ D*d := by
      have hle : A (i,j) ≤ ∑ p : I × J, A p := Finset.single_le_sum
        (fun p _ => (hA p).le) (Finset.mem_univ _)
      exact (hd (i,j) x hx).trans (mul_le_mul_of_nonneg_right
        (show A (i,j) ≤ D by dsimp [D]; linarith) (le_of_lt hdpos))
    calc
      _ ≤ ∑ i, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedValuePair d i j) x‖ := norm_sum_le _ _
      _ ≤ ∑ i : I, D*d := Finset.sum_le_sum (fun i _ => hb i)
      _ ≤ (Fintype.card I+1 : ℝ)*D*d := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        nlinarith only [mul_pos hD (show 0 < d from hdpos)]


/-- The complete original INTERIOR-source contribution to the scaled boundary
height error, with its original external d and all variable full source weights. -/
def doublingInteriorBoundaryHeightError {I J : Type*} [Fintype I]
    (d : ℝ) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ :=
  d*doublingInteriorBoundaryWeightedValue d j y

/-- Exact adapter to the interior-source height terms of the original
critical residual decomposition, with native source/target carriers unchanged. -/
theorem doublingInteriorBoundaryHeightError_eq_native {I J : Type*} [Fintype I]
    (d : ℝ) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (j : J) :
    doublingInteriorBoundaryHeightError d j y =
      ∑ i, doublingFullWeight y i*(d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).fullPole i)
        (boundaryCylinderPoint (realizationCriticalParameter d)
          ((criticalFiniteDoublingData d y hdom).boundaryAngle j))) := by
  unfold doublingInteriorBoundaryHeightError doublingInteriorBoundaryWeightedValue doublingInteriorBoundaryWeightedValuePair
  simp_rw [doublingInteriorBoundaryValue_eq_native d y hdom]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- EVERY joint order of the ENTIRE original scaled weighted interior-source
boundary height sum is O(d) on compact subsets of ONE fixed source neighborhood. -/
theorem doublingInteriorBoundaryHeightError_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J) :
    ∃ V : Set (FiniteDoublingCoordinates I J), IsOpen V ∧ y0 ∈ V ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j : J,
        ContDiffOn ℝ ∞ (doublingInteriorBoundaryHeightError d j) V) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ V →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j : J,
          ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryHeightError d j) x‖ ≤ C*d := by
  obtain ⟨V,hV,hyV,hsmooth,hrate⟩ := doublingInteriorBoundaryWeightedValue_open_allOrders_rate y0
  refine ⟨V,hV,hyV,?_,?_⟩
  · filter_upwards [hsmooth] with d hd
    intro j
    exact contDiffOn_const.mul (hd j)
  · intro K hK hKV n
    obtain ⟨C,hC,hbound⟩ := hrate K hK hKV n
    refine ⟨C,hC,?_⟩
    filter_upwards [hbound,hsmooth,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hd hs hdpos hd1
    intro x hx j
    change ‖iteratedFDeriv ℝ n (fun y => (d : ℝ) • doublingInteriorBoundaryWeightedValue d j y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (((hs j).contDiffAt (hV.mem_nhds (hKV hx))).of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < d from hdpos)]
    exact (mul_le_mul_of_nonneg_left (hd x hx j) (le_of_lt hdpos)).trans
      (mul_le_of_le_one_left (mul_nonneg hC.le (le_of_lt hdpos)) hd1.le)

/-- Literal original boundary logarithmic matching term. -/
def doublingBoundaryMatchingLog {I J : Type*} (d : ℝ) (j : J)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  d*doublingBoundaryWeight y j*Real.log (2*realizationCriticalParameter d/doublingBoundaryWeight y j)

/-- COMPLETE original boundary height error, with all native source families,
self-diagonal regular part and original physical matching correction. -/
def doublingCompleteBoundaryHeightError {I J : Type*} [Fintype I] [Fintype J]
    (d : ℝ) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ :=
  doublingBoundaryWeightedHeightError d j y+doublingInteriorBoundaryHeightError d j y+
    doublingBoundarySelfHeightError d j y-doublingBoundaryMatchingLog d j y

/-- Exact equality with the original complete boundary height residual minus
its literal limit on the original native moving domain. -/
theorem doublingCompleteBoundaryHeightError_eq_native {I J : Type*} [Fintype I] [Fintype J]
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (j : J) :
    finiteDoublingBoundaryHeightResidual (doublingVarsigma y) d (criticalFiniteDoublingData d y hdom) j-
      limitingDoublingBoundaryHeight y j = doublingCompleteBoundaryHeightError d j y := by
  classical
  rw [criticalBoundaryHeight_error_decomposition hd y hdom j]
  dsimp only [doublingCompleteBoundaryHeightError,doublingBoundaryWeightedHeightError,
    doublingBoundaryPairHeightError,doublingBoundarySelfHeightError,doublingBoundaryMatchingLog]
  rw [doublingInteriorBoundaryHeightError_eq_native d y hdom j]
  rfl

/-- Every joint Frechet order of the COMPLETE original boundary HEIGHT error
is O(d) on compact subsets of ONE fixed original source neighborhood. -/
theorem doublingCompleteBoundaryHeight_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U,
        (∀ j, 0 < doublingBoundaryWeight x j) ∧
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i)) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j : J,
          ‖iteratedFDeriv ℝ n (doublingCompleteBoundaryHeightError d j) x‖ ≤ C*d := by
  obtain ⟨Ub,hUb,hyUb,hsb,hbrate⟩ := doublingBoundaryWeightedHeight_open_allOrders_rate y0 hinj
  obtain ⟨Vi,hVi,hyVi,hsi,hirate⟩ := doublingInteriorBoundaryHeightError_open_allOrders_rate y0
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  have hw : ∀ j, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) y0 := by
    intro j; unfold doublingBoundaryWeight; fun_prop
  have hp : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0, ∀ j, 0 < doublingBoundaryWeight y j :=
    Filter.eventually_all.mpr (fun j => (hw j).eventually (Ioi_mem_nhds (hpos j)))
  have hgood : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0,
      (∀ i, |doublingOffset y i| ≤ M) ∧ (∀ j, 0 < doublingBoundaryWeight y j) := by
    filter_upwards [hbounded,hp] with y hb hp
    exact ⟨hb,hp⟩
  obtain ⟨Q,hQ,hQopen,hyQ⟩ := mem_nhds_iff.mp hgood
  let U := (Ub ∩ Vi) ∩ Q
  have hU : IsOpen U := (hUb.inter hVi).inter hQopen
  refine ⟨U,hU,⟨⟨hyUb,hyVi⟩,hyQ⟩,?_,?_⟩
  · obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
    filter_upwards [hgeometry M hM] with d hd
    intro x hx
    exact ⟨(hQ hx.2).2,fun i => (hd (doublingOffset x i) ((hQ hx.2).1 i)).1⟩
  · intro K hK hKU n
    obtain ⟨Cb,hCb,hbbound⟩ := hbrate K hK (fun x hx => (hKU hx).1.1) n
    obtain ⟨Ci,hCi,hibound⟩ := hirate K hK (fun x hx => (hKU hx).1.2) n
    choose As hAs hsrate using (fun j : J => doublingBoundarySelfHeightError_allOrders_compact_rate j hK n)
    choose Al hAl hlrate using (fun j : J => boundaryMatchingLog_joint_allOrders_compact_rate j hK
      (fun x hx => (hQ (hKU hx).2).2 j) n)
    let Ds := (∑ j : J, As j)+1
    let Dl := (∑ j : J, Al j)+1
    have hDs : 0 < Ds := by
      have hh := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hAs j).le)
      dsimp [Ds]; linarith
    have hDl : 0 < Dl := by
      have hh := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hAl j).le)
      dsimp [Dl]; linarith
    refine ⟨Cb+Ci+Ds+Dl,by positivity,?_⟩
    filter_upwards [hbbound,hibound,Filter.eventually_all.mpr hsrate,Filter.eventually_all.mpr hlrate,
      hsb,hsi,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hi hsr hlr hbs his hdpos hdhalf
    intro x hx j
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    have hweight : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    have hcb := (hbs j).contDiffAt (hUb.mem_nhds (hKU hx).1.1)
    have hci := (his j).contDiffAt (hVi.mem_nhds (hKU hx).1.2)
    have hcs : ContDiffAt ℝ ∞ (doublingBoundarySelfHeightError d j) x := by
      have he : doublingBoundarySelfHeightError d j =
          (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j*
            (d*(realizationCriticalParameter d/(2*criticality (realizationCriticalParameter d))+
              boundaryArticleRegularDiagonal (realizationCriticalParameter d))-realizationCriticalParameter 0/2)) := by
        funext y
        exact congrArg (fun z : ℝ => doublingBoundaryWeight y j*(d*z-realizationCriticalParameter 0/2))
          (boundaryCylinderPoleRegularPart_self_eq hc.1 hc.2 _)
      rw [he]
      exact hweight.mul contDiffAt_const
    have hposx := (hQ (hKU hx).2).2 j
    have hcl : ContDiffAt ℝ ∞ (doublingBoundaryMatchingLog d j) x := by
      have hquot : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
          2*realizationCriticalParameter d/doublingBoundaryWeight y j) x :=
        contDiffAt_const.div hweight (ne_of_gt hposx)
      exact (contDiffAt_const.mul hweight).mul
        (hquot.log (div_ne_zero (mul_ne_zero (by norm_num) hc.1.ne') (ne_of_gt hposx)))
    have hsbound : ‖iteratedFDeriv ℝ n (doublingBoundarySelfHeightError d j) x‖ ≤ Ds*d := by
      have hle : As j ≤ ∑ k : J, As k := Finset.single_le_sum (fun k _ => (hAs k).le) (Finset.mem_univ j)
      exact (hsr j x hx).trans (mul_le_mul_of_nonneg_right
        (show As j ≤ Ds by dsimp [Ds]; linarith) (le_of_lt hdpos))
    have hlbound : ‖iteratedFDeriv ℝ n (doublingBoundaryMatchingLog d j) x‖ ≤ Dl*d := by
      have hle : Al j ≤ ∑ k : J, Al k := Finset.single_le_sum (fun k _ => (hAl k).le) (Finset.mem_univ j)
      exact (hlr j x hx).trans (mul_le_mul_of_nonneg_right
        (show Al j ≤ Dl by dsimp [Dl]; linarith) (le_of_lt hdpos))
    change ‖iteratedFDeriv ℝ n (fun y => doublingBoundaryWeightedHeightError d j y+
      doublingInteriorBoundaryHeightError d j y+doublingBoundarySelfHeightError d j y-
      doublingBoundaryMatchingLog d j y) x‖ ≤ _
    rw [fun_iteratedFDeriv_sub_apply (f := fun y => doublingBoundaryWeightedHeightError d j y+
      doublingInteriorBoundaryHeightError d j y+doublingBoundarySelfHeightError d j y)
      (g := doublingBoundaryMatchingLog d j) (((hcb.add hci).add hcs).of_le (by simp)) (hcl.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (f := fun y => doublingBoundaryWeightedHeightError d j y+
        doublingInteriorBoundaryHeightError d j y) (g := doublingBoundarySelfHeightError d j)
        ((hcb.add hci).of_le (by simp)) (hcs.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (f := doublingBoundaryWeightedHeightError d j)
        (g := doublingInteriorBoundaryHeightError d j) (hcb.of_le (by simp)) (hci.of_le (by simp))]
    have hh1 := norm_sub_le
      (iteratedFDeriv ℝ n (doublingBoundaryWeightedHeightError d j) x+
        iteratedFDeriv ℝ n (doublingInteriorBoundaryHeightError d j) x+
        iteratedFDeriv ℝ n (doublingBoundarySelfHeightError d j) x)
      (iteratedFDeriv ℝ n (doublingBoundaryMatchingLog d j) x)
    have hh2 := norm_add_le
      (iteratedFDeriv ℝ n (doublingBoundaryWeightedHeightError d j) x+
        iteratedFDeriv ℝ n (doublingInteriorBoundaryHeightError d j) x)
      (iteratedFDeriv ℝ n (doublingBoundarySelfHeightError d j) x)
    have hh3 := norm_add_le (iteratedFDeriv ℝ n (doublingBoundaryWeightedHeightError d j) x)
      (iteratedFDeriv ℝ n (doublingInteriorBoundaryHeightError d j) x)
    nlinarith only [hh1,hh2,hh3,hb x hx j,hi x hx j,hsbound,hlbound]

end SteklovLean.Realization.Finite


