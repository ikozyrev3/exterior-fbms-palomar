module

public import SteklovLean.Realization.Finite.BoundaryHeightNeighborhoodRate
public import SteklovLean.Realization.Finite.InteriorHeightJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Literal moving-source interior height interaction in all original coordinates. -/
def doublingInteriorPairHeight (d : ℝ) (i k : I) (y : FiniteDoublingCoordinates I J) : ℝ :=
  d*interiorCylinderTwoAnglePullback (realizationCriticalParameter d) 0
    (realizationCriticalHeight d+doublingOffset y i) (realizationCriticalHeight d+doublingOffset y k)
    (doublingAngle y i) (doublingAngle y k)

/-- The native strict carrier and original complex separation give actual joint
smoothness; no derivative through an outside-carrier branch is taken. -/
theorem doublingInteriorPairHeight_contDiffAt {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (i k : I) (y : FiniteDoublingCoordinates I J)
    (hi : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i)
    (hk : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y k)
    (hsep : doublingComplexPoint y i ≠ doublingComplexPoint y k) :
    ContDiffAt ℝ ∞ (doublingInteriorPairHeight d i k) y := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])]
    exact ne_of_gt hd.1
  have hh := interiorCylinderTwoAnglePullback_joint_contDiffAt hc.1 hc.2 hcrit 0
    ((doublingOffset y i,doublingOffset y k),(doublingAngle y i,doublingAngle y k)) hi hk hsep
  have hm : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates I J =>
      ((doublingOffset z i,doublingOffset z k),(doublingAngle z i,doublingAngle z k))) y := by
    unfold doublingOffset doublingAngle; fun_prop
  have hv : ContDiffAt ℝ ∞ (fun z : FiniteDoublingCoordinates I J =>
      interiorCylinderTwoAnglePullback (realizationCriticalParameter d) 0
        (realizationCriticalHeight d+doublingOffset z i) (realizationCriticalHeight d+doublingOffset z k)
        (doublingAngle z i) (doublingAngle z k)) y := by
    convert! hh.comp y hm using 1
  exact contDiffAt_const.mul hv

/-- Every joint original-coordinate derivative of a native interior HEIGHT
pair is O(d) on each compact original complex off-diagonal. -/
theorem doublingInteriorPairHeight_allOrders_compact_rate (i k : I) (n : ℕ)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, doublingComplexPoint y i ≠ doublingComplexPoint y k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingInteriorPairHeight d i k) x‖ ≤ C*d := by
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
  obtain ⟨C,hC,hbound⟩ := criticalInteriorOffDiagonal_height_joint_linear_rate n (hK.image L.continuous) hLsep
  have hfar := twoPointCriticalCoordinates_eventually_far
    (hK.image (show Continuous (fun y : FiniteDoublingCoordinates I J =>
      ((doublingOffset y i,doublingOffset y k),doublingAngle y i-doublingAngle y k)) by
        unfold doublingOffset doublingAngle; fun_prop))
  refine ⟨C*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hbound,hfar,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdf hdpos hdhalf
  intro x hx
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  have hfz := hdf ((doublingOffset x i,doublingOffset x k),doublingAngle x i-doublingAngle x k)
    (mem_image_of_mem _ hx)
  have hn := interiorCylinderTwoAnglePullback_joint_contDiffAt hc.1 hc.2 hcrit 0 (L x)
    hfz.1 hfz.2 (hLsep (L x) (mem_image_of_mem _ hx))
  have hf : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      d*interiorCylinderTwoAnglePullback (realizationCriticalParameter d) 0
        (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2) (L x) :=
    contDiffAt_const.mul hn
  have hb := linearPullback_iteratedFDeriv_norm_bound_at L n x hf
  have hm := mul_le_mul_of_nonneg_right (hd 0 (L x) (mem_image_of_mem _ hx))
    (pow_nonneg (norm_nonneg L) n)
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    d*interiorCylinderTwoAnglePullback (realizationCriticalParameter d) 0
      (realizationCriticalHeight d+doublingOffset y i) (realizationCriticalHeight d+doublingOffset y k)
      (doublingAngle y i) (doublingAngle y k)) x‖ ≤ _
  have hh : ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    d*interiorCylinderTwoAnglePullback (realizationCriticalParameter d) 0
      (realizationCriticalHeight d+doublingOffset y i) (realizationCriticalHeight d+doublingOffset y k)
      (doublingAngle y i) (doublingAngle y k)) x‖ ≤ (C*d)*‖L‖^n := by
    simpa [L] using hb.trans hm
  have hp := mul_nonneg hC.le (show 0 ≤ d from le_of_lt hdpos)
  nlinarith only [hh,hp]

/-- Exact adapter to the original strict-source field extension in the height residual. -/
theorem doublingInteriorPairHeight_eq_native {d : ℝ}
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i k : I) (hsep : doublingComplexPoint y i ≠ doublingComplexPoint y k) :
    doublingInteriorPairHeight d i k y =
      d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).fullPole k)
        ((criticalFiniteDoublingData d y hdom).fullPole i).1 := by
  have hn := (twoAngleComplexPoints_ne_iff_relative
    (realizationCriticalHeight d+doublingOffset y i) (realizationCriticalHeight d+doublingOffset y k)
    (doublingAngle y i) (doublingAngle y k)).mpr
    (relativeComplexPoints_translate_ne (realizationCriticalHeight d) (doublingOffset y i) (doublingOffset y k)
      (doublingAngle y i-doublingAngle y k)
      ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hsep))
  have he : interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
      (twoPointNativePole (realizationCriticalParameter d) (0+(doublingAngle y k : AddCircle (2*Real.pi)))
        (realizationCriticalHeight d+doublingOffset y k) (hdom k))
      (twoPointNativeEvaluation (realizationCriticalParameter d) 0
        (realizationCriticalHeight d+doublingOffset y i) (hdom i).le (doublingAngle y i)) =
      interiorCylinderTwoAnglePullback (realizationCriticalParameter d) 0
        (realizationCriticalHeight d+doublingOffset y i) (realizationCriticalHeight d+doublingOffset y k)
        (doublingAngle y i) (doublingAngle y k) := by
    rw [interiorCylinderPoleFieldExtension,dite_eq_right (twoAngleNativeEvaluation_ne 0 (hdom i).le (hdom k) hn),
      ← interiorCylinderTwoAnglePullback_eq_native 0 (hdom i).le (hdom k) hn]
  have hh := congrArg (fun a : ℝ => d*a) he.symm
  simpa only [doublingInteriorPairHeight,twoPointNativePole,twoPointNativeEvaluation,
    criticalFiniteDoublingData,zero_add] using hh

/-- Entire other-interior-source contribution to the original full height. -/
def doublingInteriorWeightedHeight [DecidableEq I] (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*doublingInteriorPairHeight d i k y

/-- Variable weights and the complete erased source sum retain O(d) at ALL
joint orders on compact subsets of ONE original separated neighborhood. -/
theorem doublingInteriorWeightedHeight_open_allOrders_rate [DecidableEq I]
    (y0 : FiniteDoublingCoordinates I J) (hinj : Function.Injective (doublingComplexPoint y0)) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ y ∈ U, Function.Injective (doublingComplexPoint y)) ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ContDiffOn ℝ ∞ (doublingInteriorWeightedHeight d i) U) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I, ‖iteratedFDeriv ℝ n (doublingInteriorWeightedHeight d i) x‖ ≤ C*d := by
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
      ContDiffOn ℝ ∞ (doublingInteriorPairHeight d i k) U := by
    filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
    intro i k hne x hx
    exact (doublingInteriorPairHeight_contDiffAt ⟨hdpos,hdhalf⟩ i k x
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
          doublingFullWeight y p.1.2*doublingInteriorPairHeight d p.1.1 p.1.2 y) x‖ ≤ C*d := by
      intro p
      exact compactSmoothMultiplier_allOrders_linear_rate hU hK hKU (hg p.1.2)
        (hsmooth.mono (fun d hd => hd p.1.1 p.1.2 p.2))
        (fun m => doublingInteriorPairHeight_allOrders_compact_rate p.1.1 p.1.2 m hK
          (fun y hy he => p.2 ((hdata (hKU hy)).2 he))) n
    choose A hA hbound using hpair
    let C0 := (∑ p : P, A p)+1
    have hsum : 0 ≤ ∑ p : P, A p := Finset.sum_nonneg (fun p _ => (hA p).le)
    have hC0 : 0 < C0 := by dsimp [C0]; linarith
    refine ⟨(Fintype.card I+1 : ℝ)*C0,by positivity,?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound,hsmooth,self_mem_nhdsWithin] with d hd hs hdpos
    intro x hx i
    have hterm (k : I) (hk : k ∈ Finset.univ.erase i) : ContDiffAt ℝ n
        (fun y : FiniteDoublingCoordinates I J =>
          doublingFullWeight y k*doublingInteriorPairHeight d i k y) x :=
      (((hg k).contDiffAt (hU.mem_nhds (hKU hx))).mul
        ((hs i k (Ne.symm (Finset.mem_erase.mp hk).1)).contDiffAt (hU.mem_nhds (hKU hx)))).of_le (by simp)
    change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*doublingInteriorPairHeight d i k y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hterm]
    have hb (k : I) (hk : k ∈ Finset.univ.erase i) :
        ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingFullWeight y k*doublingInteriorPairHeight d i k y) x‖ ≤ C0*d := by
      let p : P := ⟨(i,k),Ne.symm (Finset.mem_erase.mp hk).1⟩
      have hle : A p ≤ ∑ q : P, A q := Finset.single_le_sum
        (fun q _ => (hA q).le) (Finset.mem_univ _)
      exact (hd p x hx).trans (mul_le_mul_of_nonneg_right
        (show A p ≤ C0 by dsimp [C0]; linarith) (le_of_lt hdpos))
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase i, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingFullWeight y k*doublingInteriorPairHeight d i k y) x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.univ.erase i, C0*d := Finset.sum_le_sum hb
      _ ≤ ∑ k : I, C0*d := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun k _ _ => mul_nonneg hC0.le (le_of_lt hdpos))
      _ ≤ (Fintype.card I+1 : ℝ)*C0*d := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        nlinarith only [mul_pos hC0 (show 0 < d from hdpos)]

/-- Exact finite-family adapter; no weights or other source terms are dropped. -/
theorem doublingInteriorWeightedHeight_eq_native [DecidableEq I] {d : ℝ}
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hinj : Function.Injective (doublingComplexPoint y)) (i : I) :
    doublingInteriorWeightedHeight d i y =
      ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
        (d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d)
          ((criticalFiniteDoublingData d y hdom).fullPole k)
          ((criticalFiniteDoublingData d y hdom).fullPole i).1) := by
  unfold doublingInteriorWeightedHeight
  apply Finset.sum_congr rfl
  intro k hk
  rw [doublingInteriorPairHeight_eq_native y hdom i k
    (fun he => (Finset.mem_erase.mp hk).1 (hinj he).symm)]

end SteklovLean.Realization.Finite


