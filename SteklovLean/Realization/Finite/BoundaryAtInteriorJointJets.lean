module

public import SteklovLean.Realization.Finite.InteriorBoundaryHeightJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Joint original-coordinate jets of the actual radial zero-mode error,
with its sharp d^20 decay on every compact source carrier. -/
theorem oneSubRadialW_originalCoordinates_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        1-radialW (realizationCriticalHeight d+doublingOffset y i)) x‖ ≤ C*d^(20 : ℕ) := by
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  obtain ⟨M,hM⟩ := (hK.image hoff).bddAbove_image continuous_abs.continuousOn
  obtain ⟨A,hA,hbound⟩ := one_sub_radialW_critical_allOrders_bound n
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingOffset y i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := hoff }
  refine ⟨A*Real.exp (2*max M 0)*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hdpos
  intro x hx
  have hxb : |doublingOffset x i| ≤ max M 0 :=
    (hM (mem_image_of_mem abs (mem_image_of_mem _ hx))).trans (le_max_left M 0)
  have hf : ContDiffOn ℝ ∞ (fun t : ℝ => 1-radialW (realizationCriticalHeight d+t)) univ :=
    (contDiff_const.sub (radialW_contDiff.comp (contDiff_const.add contDiff_id))).contDiffOn
  have hh := scalarLinearPullback_iteratedFDeriv_bound L isOpen_univ hf n (x := x) (mem_univ (L x))
  have hb := hbound d (max M 0) (doublingOffset x i) hdpos hxb
  have hm := mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg L) n)
  have hp : 0 ≤ A*Real.exp (2*max M 0)*d^20 := by positivity
  exact hh.trans (hm.trans (by nlinarith only [hp]))

/-- Actual boundary-source contribution to a full height error, expressed by
the proved native I/P reciprocity, including its radial zero mode. -/
def doublingBoundaryAtInteriorHeightError {I J : Type*} (d : ℝ) (i : I) (j : J)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  (d/2)*doublingInteriorBoundaryValue d i j y-
    (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+doublingOffset y i))

/-- Exact adapter to the ORIGINAL boundary pole field at the ORIGINAL full
pole, with limit 1/2 and both native carriers retained. -/
theorem doublingBoundaryAtInteriorHeightError_eq_native
    {I J : Type*} {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i : I) (j : J) :
    doublingBoundaryAtInteriorHeightError d i j y =
      d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).boundaryAngle j)
        ((criticalFiniteDoublingData d y hdom).fullPole i).1-1/2 := by
  let A := criticalFiniteDoublingData d y hdom
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hh := interiorCylinderPoleField_boundary_eq_centered_boundaryPole hc.1 hc.2
    (A.fullPole i) (A.boundaryAngle j)
  unfold doublingBoundaryAtInteriorHeightError
  rw [doublingInteriorBoundaryValue_eq_native d y hdom i j]
  rw [interiorCylinderPoleFieldExtension,dite_eq_right
    (boundaryCylinderPoint_ne_interiorPole _ (A.fullPole i) (A.boundaryAngle j)),
    boundaryCylinderPoleFieldExtension,dite_eq_right
      (boundaryCylinderPoint_ne_interiorPole _ (A.fullPole i) (A.boundaryAngle j)).symm]
  rw [hh,realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])]
  change (d/2)*(2*(_-radialW (realizationCriticalHeight d+doublingOffset y i)/(2*d)))-
    (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+doublingOffset y i)) = _
  dsimp only [A]
  field_simp [ne_of_gt hd.1]
  ring

/-- Every joint source-coordinate jet of the ORIGINAL boundary-at-interior
height coefficient has O(d), without assuming derivatives or native membership. -/
theorem doublingBoundaryAtInteriorHeightError_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I) (j : J) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBoundaryAtInteriorHeightError d i j) x‖ ≤ C*d := by
  obtain ⟨Ci,hCi,hirate⟩ := doublingInteriorBoundaryValue_allOrders_compact_rate i j n hK
  obtain ⟨Cw,hCw,hwrate⟩ := oneSubRadialW_originalCoordinates_allOrders_rate i n hK
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  obtain ⟨M,hM⟩ := (hK.image hoff).bddAbove_image continuous_abs.continuousOn
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨Ci+Cw,add_pos hCi hCw,?_⟩
  filter_upwards [hirate,hwrate,hgeometry (max M 0) (le_max_right _ _),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hi hw hgeom hdpos hdhalf
  intro x hx
  have hd0 : 0 < d := hdpos
  have hxb : |doublingOffset x i| ≤ max M 0 :=
    (hM (mem_image_of_mem abs (mem_image_of_mem _ hx))).trans (le_max_left M 0)
  have hIv := doublingInteriorBoundaryValue_contDiffAt ⟨hdpos,hdhalf⟩ i j x
    (hgeom (doublingOffset x i) hxb).1
  have hW : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      1-radialW (realizationCriticalHeight d+doublingOffset y i)) x := by
    unfold doublingOffset
    fun_prop
  change ‖iteratedFDeriv ℝ n (fun y => (d/2)*doublingInteriorBoundaryValue d i j y-
    (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+doublingOffset y i))) x‖ ≤ _
  rw [fun_iteratedFDeriv_sub_apply
    (f := fun y => (d/2)*doublingInteriorBoundaryValue d i j y)
    (g := fun y => (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+doublingOffset y i)))
    ((contDiffAt_const.mul hIv).of_le (by simp)) ((contDiffAt_const.mul hW).of_le (by simp))]
  have hpow (m : ℕ) (hm : 1 ≤ m) : d^m ≤ d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add,pow_one]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hd0.le (by linarith : d ≤ 1)) hd0.le).trans_eq (mul_one d)
  have hIb : ‖iteratedFDeriv ℝ n (fun y => (d/2)*doublingInteriorBoundaryValue d i j y) x‖ ≤ Ci*d := by
    change ‖iteratedFDeriv ℝ n (fun y => (d/2 : ℝ) • doublingInteriorBoundaryValue d i j y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hIv.of_le (by simp)),norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < d/2)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (by linarith : d/2 ≤ 1)).trans (hi x hx)).trans
      (mul_le_mul_of_nonneg_left (hpow 10 (by norm_num)) hCi.le)
  have hWb : ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+doublingOffset y i))) x‖ ≤ Cw*d := by
    change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      (1/2 : ℝ) • (1-radialW (realizationCriticalHeight d+doublingOffset y i))) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hW.of_le (by simp)),norm_smul]
    have hh : ‖(1/2 : ℝ)‖ ≤ 1 := by norm_num
    exact ((mul_le_of_le_one_left (norm_nonneg _) hh).trans (hw x hx)).trans
      (mul_le_mul_of_nonneg_left (hpow 20 (by norm_num)) hCw.le)
  exact (norm_sub_le _ _).trans ((add_le_add hIb hWb).trans_eq (by ring))

/-- Complete original boundary-source contribution to a FULL height error. -/
def doublingBoundaryAtInteriorWeightedHeightError {I J : Type*} [Fintype J]
    (d : ℝ) (i : I) (y : FiniteDoublingCoordinates I J) : ℝ :=
  ∑ j, doublingBoundaryWeight y j*doublingBoundaryAtInteriorHeightError d i j y

/-- Exact equality with the boundary-source terms of the original full-height
residual decomposition, including the ORIGINAL zero-mode limit 1/2. -/
theorem doublingBoundaryAtInteriorWeightedHeightError_eq_native
    {I J : Type*} [Fintype J] {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i : I) :
    doublingBoundaryAtInteriorWeightedHeightError d i y =
      ∑ j, doublingBoundaryWeight y j*(d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).boundaryAngle j)
        ((criticalFiniteDoublingData d y hdom).fullPole i).1-1/2) := by
  unfold doublingBoundaryAtInteriorWeightedHeightError
  apply Finset.sum_congr rfl
  intro j hj
  rw [doublingBoundaryAtInteriorHeightError_eq_native hd y hdom i j]

/-- ALL joint source-coordinate jets of the ENTIRE variable-weighted boundary
source height error are O(d) on compact subsets of ONE fixed neighborhood.
No separation between full and boundary angles is required. -/
theorem doublingBoundaryAtInteriorWeightedHeight_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I,
        ContDiffOn ℝ ∞ (doublingBoundaryAtInteriorWeightedHeightError d i) U) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I,
          ‖iteratedFDeriv ℝ n (doublingBoundaryAtInteriorWeightedHeightError d i) x‖ ≤ C*d := by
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
      ContDiffOn ℝ ∞ (doublingBoundaryAtInteriorHeightError d i j) U := by
    filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
    intro i j x hx
    have hIv := doublingInteriorBoundaryValue_contDiffAt ⟨hdpos,hdhalf⟩ i j x
      (hgeom (doublingOffset x i) (hdata hx i)).1
    have hW : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        1-radialW (realizationCriticalHeight d+doublingOffset y i)) x := by
      unfold doublingOffset; fun_prop
    exact ((contDiffAt_const.mul hIv).sub (contDiffAt_const.mul hW)).contDiffWithinAt
  refine ⟨U,hU,hyU,?_,?_⟩
  · filter_upwards [hsmooth] with d hd
    intro i
    exact ContDiffOn.sum (fun j _ => (hg j).mul (hd i j))
  · intro K hK hKU n
    have hpair : ∀ p : I × J, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y p.2*doublingBoundaryAtInteriorHeightError d p.1 p.2 y) x‖ ≤ C*d := by
      intro p
      exact compactSmoothMultiplier_allOrders_linear_rate hU hK hKU (hg p.2)
        (hsmooth.mono (fun d hd => hd p.1 p.2))
        (fun m => doublingBoundaryAtInteriorHeightError_allOrders_compact_rate p.1 p.2 m hK) n
    choose A hA hbound using hpair
    let C0 := (∑ p : I × J, A p)+1
    have hsum : 0 ≤ ∑ p : I × J, A p := Finset.sum_nonneg (fun p _ => (hA p).le)
    have hC0 : 0 < C0 := by dsimp [C0]; linarith
    refine ⟨(Fintype.card J+1 : ℝ)*C0,by positivity,?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound,hsmooth,self_mem_nhdsWithin] with d hd hs hdpos
    intro x hx i
    have hterm (j : J) (_ : j ∈ Finset.univ) : ContDiffAt ℝ n
        (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y j*doublingBoundaryAtInteriorHeightError d i j y) x :=
      (((hg j).contDiffAt (hU.mem_nhds (hKU hx))).mul
        ((hs i j).contDiffAt (hU.mem_nhds (hKU hx)))).of_le (by simp)
    change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      ∑ j, doublingBoundaryWeight y j*doublingBoundaryAtInteriorHeightError d i j y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hterm]
    have hb (j : J) : ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        doublingBoundaryWeight y j*doublingBoundaryAtInteriorHeightError d i j y) x‖ ≤ C0*d := by
      have hle : A (i,j) ≤ ∑ p : I × J, A p := Finset.single_le_sum
        (fun p _ => (hA p).le) (Finset.mem_univ _)
      exact (hd (i,j) x hx).trans (mul_le_mul_of_nonneg_right
        (show A (i,j) ≤ C0 by dsimp [C0]; linarith) (le_of_lt hdpos))
    calc
      _ ≤ ∑ j, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y j*doublingBoundaryAtInteriorHeightError d i j y) x‖ := norm_sum_le _ _
      _ ≤ ∑ j : J, C0*d := Finset.sum_le_sum (fun j _ => hb j)
      _ ≤ (Fintype.card J+1 : ℝ)*C0*d := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        nlinarith only [mul_pos hC0 (show 0 < d from hdpos)]

end SteklovLean.Realization.Finite


