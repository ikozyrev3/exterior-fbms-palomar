module

public import SteklovLean.Realization.Finite.BoundaryForceWeightedJets
public import SteklovLean.Realization.Finite.BoundaryHeightNeighborhoodRate
public import SteklovLean.Realization.Finite.InteriorBoundaryForceJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual joint smoothness is derived on the strict native far domain,
with both source and observation coordinates varying. -/
theorem doublingInteriorBoundaryForceCoefficient_contDiffAt
    {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I) (j : J)
    (x : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) :
    ContDiffAt ℝ ∞ (doublingInteriorBoundaryForceCoefficient d i j) x := by
  have hc := realizationCriticalParameter_ge_half hd.2.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)).2
  have hp : (realizationCriticalHeight d+doublingOffset x i,doublingAngle x i-doublingBoundaryAngle x j) ∈
      Ioi (Real.artanh (realizationCriticalParameter d)+1) ×ˢ (univ : Set ℝ) := ⟨hfar,mem_univ _⟩
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      boundaryPoleJetSeries 0 1 (realizationCriticalParameter d) p.1 p.2)
      (realizationCriticalHeight d+doublingOffset x i,doublingAngle x i-doublingBoundaryAngle x j) :=
    (boundaryPoleJetSeries_joint_contDiffOn 0 1 hc hc1).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
  have hg : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      (realizationCriticalHeight d+doublingOffset y i,doublingAngle y i-doublingBoundaryAngle y j)) x := by
    unfold doublingOffset doublingAngle doublingBoundaryAngle; fun_prop
  have hf : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      -2*boundaryPoleJetSeries 0 1 (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i) (doublingAngle y i-doublingBoundaryAngle y j)) x :=
    by
      apply contDiffAt_const.mul
      convert! hs.comp x hg using 1
  apply hf.congr_of_eventuallyEq
  have hh : ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
      realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
  filter_upwards [hh.eventually (Ioi_mem_nhds hfar)] with y hy
  exact doublingInteriorBoundaryForceCoefficient_eq_jetSeries hd i j y hy.le

/-- Original variable full source weight and inverse boundary observation
waist multiplying the ACTUAL native coefficient. -/
def doublingInteriorBoundaryWeightedPair {I J : Type*}
    (d : ℝ) (i : I) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ :=
  (doublingFullWeight y i/doublingBoundaryWeight y j)*doublingInteriorBoundaryForceCoefficient d i j y

/-- One fixed positive bounded neighborhood supports smooth normalized
interior pairs and all joint-order source rates on arbitrary compact subsets. -/
theorem doublingInteriorBoundaryWeightedPair_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j) :
    ∃ V : Set (FiniteDoublingCoordinates I J), IsOpen V ∧ y0 ∈ V ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ∀ j : J,
        ContDiffOn ℝ ∞ (doublingInteriorBoundaryWeightedPair d i j) V) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ V →
      ∀ i : I, ∀ j : J, ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedPair d i j) x‖ ≤ C*d := by
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  have hweight : ∀ j, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) y0 := by
    intro j; unfold doublingBoundaryWeight; fun_prop
  have hpositive : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0,
      ∀ j, 0 < doublingBoundaryWeight y j :=
    Filter.eventually_all.mpr (fun j => (hweight j).eventually (Ioi_mem_nhds (hpos j)))
  have hgood : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0,
      (∀ i, |doublingOffset y i| ≤ M) ∧ (∀ j, 0 < doublingBoundaryWeight y j) := by
    filter_upwards [hbounded,hpositive] with y hb hp
    exact ⟨hb,hp⟩
  obtain ⟨V,hV,hVopen,hyV⟩ := mem_nhds_iff.mp hgood
  have hg (i : I) (j : J) : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      doublingFullWeight y i/doublingBoundaryWeight y j) V := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
      unfold doublingFullWeight; fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    exact (h1.div h2 (ne_of_gt ((hV hx).2 j))).contDiffWithinAt
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ∀ j : J,
      ContDiffOn ℝ ∞ (doublingInteriorBoundaryForceCoefficient d i j) V := by
    filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
    intro i j x hx
    exact (doublingInteriorBoundaryForceCoefficient_contDiffAt ⟨hdpos,hdhalf⟩ i j x
      (hgeom (doublingOffset x i) ((hV hx).1 i)).1).contDiffWithinAt
  refine ⟨V,hVopen,hyV,?_,?_⟩
  · filter_upwards [hf] with d hd
    intro i j
    exact (hg i j).mul (hd i j)
  · intro K hK hKV i j
    have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryForceCoefficient d i j) x‖ ≤ C*d := by
      intro n
      obtain ⟨C,hC,hbound⟩ := doublingInteriorBoundaryForceCoefficient_allOrders_compact_rate i j n hK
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

/-- Complete original normalized contribution of ALL interior sources to
one boundary force. -/
def doublingInteriorBoundaryWeightedForce {I J : Type*} [Fintype I]
    (d : ℝ) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ :=
  ∑ i, doublingInteriorBoundaryWeightedPair d i j y

/-- Every joint derivative of the ENTIRE normalized interior-source sum is
O(d), uniformly over boundary observations on compact subsets of one fixed neighborhood. -/
theorem doublingInteriorBoundaryWeightedForce_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j) :
    ∃ V : Set (FiniteDoublingCoordinates I J), IsOpen V ∧ y0 ∈ V ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j : J,
        ContDiffOn ℝ ∞ (doublingInteriorBoundaryWeightedForce d j) V) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ V →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j : J,
          ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedForce d j) x‖ ≤ C*d := by
  obtain ⟨V,hV,hyV,hsmooth,hpair⟩ := doublingInteriorBoundaryWeightedPair_open_allOrders_rate y0 hpos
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
        ContDiffAt ℝ n (doublingInteriorBoundaryWeightedPair d i j) x :=
      ((hs i j).contDiffAt (hV.mem_nhds (hKV hx))).of_le (by simp)
    change ‖iteratedFDeriv ℝ n (fun y => ∑ i, doublingInteriorBoundaryWeightedPair d i j y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hterm]
    have hb (i : I) : ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedPair d i j) x‖ ≤ D*d := by
      have hle : A (i,j) ≤ ∑ p : I × J, A p := Finset.single_le_sum
        (fun p _ => (hA p).le) (Finset.mem_univ _)
      exact (hd (i,j) x hx).trans (mul_le_mul_of_nonneg_right
        (show A (i,j) ≤ D by dsimp [D]; linarith) (le_of_lt hdpos))
    calc
      _ ≤ ∑ i, ‖iteratedFDeriv ℝ n (doublingInteriorBoundaryWeightedPair d i j) x‖ := norm_sum_le _ _
      _ ≤ ∑ i : I, D*d := Finset.sum_le_sum (fun i _ => hb i)
      _ ≤ (Fintype.card I+1 : ℝ)*D*d := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        nlinarith only [mul_pos hD (show 0 < d from hdpos)]

/-- Genuine smoothness of the complete normalized boundary-source error. -/
theorem doublingBoundaryWeightedForce_contDiffAt
    {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (x : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight x j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle x j : AddCircle (2*Real.pi))))
    (j : J) : ContDiffAt ℝ ∞ (doublingBoundaryWeightedForceError d j) x := by
  classical
  apply ContDiffAt.sum
  intro k hk
  have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
  have h1 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y k) x := by
    unfold doublingBoundaryWeight; fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
    unfold doublingBoundaryWeight; fun_prop
  exact (h1.div h2 (ne_of_gt (hpos j))).mul
    (doublingBoundaryPairForceError_contDiffAt j k hd x (fun h => hjk (hinj h)))

/-- Complete original boundary force error, with both native source families
and their prescribed source weights and observation-waist normalization. -/
def doublingCompleteBoundaryForceError {I J : Type*} [Fintype I] [Fintype J]
    (d : ℝ) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ :=
  doublingBoundaryWeightedForceError d j y+doublingInteriorBoundaryWeightedForce d j y

/-- Exact identification with the COMPLETE original boundary force minus its
literal limit, on the original native moving domain. -/
theorem doublingCompleteBoundaryForceError_eq_native
    {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y j : AddCircle (2*Real.pi))))
    (hfar : ∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ realizationCriticalHeight d+doublingOffset y i)
    (j : J) :
    finiteDoublingBoundaryForce d (criticalFiniteDoublingData d y hdom) j-
      @limitingDoublingBoundaryForce I J inferInstance (Classical.decEq J) y j =
        doublingCompleteBoundaryForceError d j y := by
  classical
  have hh := criticalBoundaryForce_error_decomposition hd y hdom hinj hfar j
  have hlim (a b : DecidableEq J) : @limitingDoublingBoundaryForce I J inferInstance a y j =
      @limitingDoublingBoundaryForce I J inferInstance b y j :=
    congrArg (fun dec : DecidableEq J => @limitingDoublingBoundaryForce I J inferInstance dec y j)
      (Subsingleton.elim _ _)
  rw [hlim _ (Classical.decEq J)] at hh
  rw [hh]
  dsimp only [doublingCompleteBoundaryForceError,doublingBoundaryWeightedForceError,
    doublingInteriorBoundaryWeightedForce,doublingInteriorBoundaryWeightedPair,doublingBoundaryPairForceError]
  simp_rw [doublingInteriorBoundaryForceCoefficient_eq_native d y hdom]
  dsimp only [criticalFiniteDoublingData]
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  exact add_div _ _ _

/-- ALL joint Frechet orders of the COMPLETE original boundary force error
are O(d) on compact subsets of ONE fixed source neighborhood. The original
moving far domain, positivity and native injectivity are conclusions there. -/
theorem doublingCompleteBoundaryForce_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U,
        (∀ j, 0 < doublingBoundaryWeight x j) ∧
        Function.Injective (fun j => (doublingBoundaryAngle x j : AddCircle (2*Real.pi))) ∧
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i)) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j : J,
          ‖iteratedFDeriv ℝ n (doublingCompleteBoundaryForceError d j) x‖ ≤ C*d := by
  obtain ⟨Ub,hUb,hyUb,hbrate⟩ := doublingBoundaryWeightedForce_open_allOrders_rate y0 hpos hinj
  obtain ⟨Vi,hVi,hyVi,hsmoothi,hirate⟩ := doublingInteriorBoundaryWeightedForce_open_allOrders_rate y0 hpos
  obtain ⟨W,hW,hyW,hwdata,_⟩ := doublingBoundaryWeightedPairForce_open_allOrders_rate y0 hpos hinj
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  obtain ⟨Q,hQ,hQopen,hyQ⟩ := mem_nhds_iff.mp hbounded
  let U := (Ub ∩ Vi) ∩ (W ∩ Q)
  have hU : IsOpen U := (hUb.inter hVi).inter (hW.inter hQopen)
  refine ⟨U,hU,⟨⟨hyUb,hyVi⟩,hyW,hyQ⟩,?_,?_⟩
  · obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
    filter_upwards [hgeometry M hM] with d hd
    intro x hx
    exact ⟨(hwdata x hx.2.1).1,(hwdata x hx.2.1).2,
      fun i => (hd (doublingOffset x i) (hQ hx.2.2 i)).1⟩
  · intro K hK hKU n
    obtain ⟨Cb,hCb,hbbound⟩ := hbrate K hK (fun x hx => (hKU hx).1.1) n
    obtain ⟨Ci,hCi,hibound⟩ := hirate K hK (fun x hx => (hKU hx).1.2) n
    refine ⟨Cb+Ci,add_pos hCb hCi,?_⟩
    filter_upwards [hbbound,hibound,hsmoothi,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hi hs hdpos hdhalf
    intro x hx j
    have hxd := hwdata x (hKU hx).2.1
    have hcb := doublingBoundaryWeightedForce_contDiffAt ⟨hdpos,hdhalf⟩ x hxd.1 hxd.2 j
    have hci := (hs j).contDiffAt (hVi.mem_nhds (hKU hx).1.2)
    change ‖iteratedFDeriv ℝ n (fun y => doublingBoundaryWeightedForceError d j y+
      doublingInteriorBoundaryWeightedForce d j y) x‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply (f := doublingBoundaryWeightedForceError d j)
      (g := doublingInteriorBoundaryWeightedForce d j) (hcb.of_le (by simp)) (hci.of_le (by simp))]
    exact (norm_add_le _ _).trans ((add_le_add (hb x hx j) (hi x hx j)).trans_eq (by ring))

end SteklovLean.Realization.Finite


