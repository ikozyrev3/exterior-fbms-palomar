module

public import SteklovLean.Realization.Finite.BoundaryAtInteriorJointJets
public import SteklovLean.Realization.Finite.InteriorHeightOriginalJets
public import SteklovLean.Realization.Finite.InteriorSelfJointJets
public import SteklovLean.Realization.Finite.PhysicalMatchingJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- All five ORIGINAL full-height error contributions, retaining variable
background, both source families, own regular part and physical matching log. -/
def doublingCompleteFullHeightError (d : ℝ) (i : I) (y : FiniteDoublingCoordinates I J) : ℝ :=
  doublingBackgroundHeightError d i y+doublingBoundaryAtInteriorWeightedHeightError d i y+
    doublingInteriorWeightedHeight d i y+doublingFullSelfHeightError d i y-doublingFullMatchingLog d i y

/-- Exact equality with the original full-height residual minus its literal limit. -/
theorem doublingCompleteFullHeightError_eq_native {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hinj : Function.Injective (doublingComplexPoint y)) (i : I) :
    doublingCompleteFullHeightError d i y =
      finiteDoublingFullHeightResidual (doublingVarsigma y) d (criticalFiniteDoublingData d y hdom) i-
        limitingDoublingFullHeight y i := by
  rw [criticalFullHeight_error_decomposition hd.1.ne' y hdom i]
  unfold doublingCompleteFullHeightError
  rw [doublingBoundaryAtInteriorWeightedHeightError_eq_native hd y hdom i,
    doublingInteriorWeightedHeight_eq_native y hdom hinj i,
    doublingFullSelfHeightError_eq_native hd y hdom i]
  rfl

/-- The COMPLETE original full-height error has the source rate at EVERY
joint Frechet order on compact subsets of ONE positive separated original
neighborhood, uniformly over all original observation indices. -/
theorem doublingCompleteFullHeight_open_allOrders_rate
    (y0 : FiniteDoublingCoordinates I J) (hpos : ∀ i, 0 < doublingFullWeight y0 i)
    (hinj : Function.Injective (doublingComplexPoint y0)) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ y ∈ U, (∀ i, 0 < doublingFullWeight y i) ∧ Function.Injective (doublingComplexPoint y)) ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U,
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) ∧
        (∀ i, ContDiffAt ℝ ∞ (doublingCompleteFullHeightError d i) x)) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I,
          ‖iteratedFDeriv ℝ n (doublingCompleteFullHeightError d i) x‖ ≤ C*d*Real.log (1/d) := by
  obtain ⟨V,hV,hyV,hvinj,hvs,hvrate⟩ := doublingInteriorWeightedHeight_open_allOrders_rate y0 hinj
  obtain ⟨W,hW,hyW,hws,hwrate⟩ := doublingBoundaryAtInteriorWeightedHeight_open_allOrders_rate y0
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  have hw : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) y0 := by
    intro i; unfold doublingFullWeight; fun_prop
  have hp : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0, ∀ i, 0 < doublingFullWeight y i :=
    Filter.eventually_all.mpr (fun i => (hw i).eventually (Ioi_mem_nhds (hpos i)))
  obtain ⟨Q,hQ,hQo,hyQ⟩ := mem_nhds_iff.mp (hbounded.and hp)
  let U := (V ∩ W) ∩ Q
  have hU : IsOpen U := (hV.inter hW).inter hQo
  have hpositive : ∀ x ∈ U, ∀ i, 0 < doublingFullWeight x i := fun x hx => (hQ hx.2).2
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hfar : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U, ∀ i,
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i := by
    filter_upwards [hgeometry M hM] with d hd
    intro x hx i
    exact (hd (doublingOffset x i) ((hQ hx.2).1 i)).1
  have hbg (d : ℝ) (i : I) (x : FiniteDoublingCoordinates I J) :
      ContDiffAt ℝ ∞ (doublingBackgroundHeightError d i) x := by
    have ho : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
    have hb : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBackground y) x := by
      unfold doublingBackground; fun_prop
    exact hb.mul (((upsilon_contDiff _).contDiffAt.comp x ho).sub contDiffAt_const)
  have hsmooth : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U, ∀ i,
      ContDiffAt ℝ ∞ (doublingCompleteFullHeightError d i) x := by
    filter_upwards [hfar,hvs,hws,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hfd hvsd hwsd hdpos hdhalf
    intro x hx i
    exact ((((hbg d i x).add ((hwsd i).contDiffAt (hW.mem_nhds hx.1.2))).add
      ((hvsd i).contDiffAt (hV.mem_nhds hx.1.1))).add
      (doublingFullSelfHeightError_contDiffAt ⟨hdpos,hdhalf⟩ i x (hfd x hx i))).sub
      (doublingFullMatchingLog_contDiffAt ⟨hdpos,hdhalf⟩ i x (hpositive x hx i))
  refine ⟨U,hU,⟨⟨hyV,hyW⟩,hyQ⟩,fun y hy => ⟨hpositive y hy,hvinj y hy.1.1⟩,?_,?_⟩
  · filter_upwards [hfar,hsmooth] with d hf hs
    exact fun x hx => ⟨hf x hx,hs x hx⟩
  · intro K hK hKU n
    obtain ⟨Cv,hCv,hvr⟩ := hvrate K hK (fun x hx => (hKU hx).1.1) n
    obtain ⟨Cw,hCw,hwr⟩ := hwrate K hK (fun x hx => (hKU hx).1.2) n
    choose Ab hAb hbr using (fun i : I => doublingBackgroundHeightError_allOrders_compact_rate i hK n)
    choose As hAs hsr using (fun i : I => doublingFullSelfHeightError_allOrders_compact_rate i hK n)
    choose Al hAl hlr using (fun i : I => doublingFullMatchingLog_allOrders_compact_rate i hK
      (fun x hx => hpositive x (hKU hx) i) n)
    let Db := (∑ i, Ab i)+1
    let Ds := (∑ i, As i)+1
    let Dl := (∑ i, Al i)+1
    have hDb : 0 < Db := by
      have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hAb i).le)
      dsimp [Db]; linarith
    have hDs : 0 < Ds := by
      have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hAs i).le)
      dsimp [Ds]; linarith
    have hDl : 0 < Dl := by
      have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hAl i).le)
      dsimp [Dl]; linarith
    have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
      filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
      rw [one_div,Real.log_inv]; linarith
    refine ⟨Db+Cw+Cv+Ds+Dl,by positivity,?_⟩
    filter_upwards [hvr,hwr,Filter.eventually_all.mpr hbr,Filter.eventually_all.mpr hsr,
      Filter.eventually_all.mpr hlr,hfar,hvs,hws,hlog,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hvd hwd hbd hsd hld hfd hvsd hwsd hlogd hdpos hdhalf
    intro x hx i
    have hcb := hbg d i x
    have hcw := (hwsd i).contDiffAt (hW.mem_nhds (hKU hx).1.2)
    have hcv := (hvsd i).contDiffAt (hV.mem_nhds (hKU hx).1.1)
    have hcs := doublingFullSelfHeightError_contDiffAt ⟨hdpos,hdhalf⟩ i x (hfd x (hKU hx) i)
    have hcl := doublingFullMatchingLog_contDiffAt ⟨hdpos,hdhalf⟩ i x (hpositive x (hKU hx) i)
    have hb : ‖iteratedFDeriv ℝ n (doublingBackgroundHeightError d i) x‖ ≤ Db*d*Real.log (1/d) := by
      have he : Ab i ≤ ∑ k, Ab k := Finset.single_le_sum (fun k _ => (hAb k).le) (Finset.mem_univ i)
      have he' : Ab i ≤ Db := by dsimp [Db]; linarith
      exact (hbd i x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (le_of_lt hdpos)) (le_trans (by norm_num) hlogd))
    have hs : ‖iteratedFDeriv ℝ n (doublingFullSelfHeightError d i) x‖ ≤ Ds*d*Real.log (1/d) := by
      have he : As i ≤ ∑ k, As k := Finset.single_le_sum (fun k _ => (hAs k).le) (Finset.mem_univ i)
      have he' : As i ≤ Ds := by dsimp [Ds]; linarith
      have hh := (hsd i x hx).trans (mul_le_mul_of_nonneg_right he' (le_of_lt hdpos))
      exact hh.trans (by nlinarith [mul_nonneg (mul_nonneg hDs.le (le_of_lt hdpos)) (sub_nonneg.mpr hlogd)])
    have hl : ‖iteratedFDeriv ℝ n (doublingFullMatchingLog d i) x‖ ≤ Dl*d*Real.log (1/d) := by
      have he : Al i ≤ ∑ k, Al k := Finset.single_le_sum (fun k _ => (hAl k).le) (Finset.mem_univ i)
      have he' : Al i ≤ Dl := by dsimp [Dl]; linarith
      exact (hld i x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (le_of_lt hdpos)) (le_trans (by norm_num) hlogd))
    have hv : ‖iteratedFDeriv ℝ n (doublingInteriorWeightedHeight d i) x‖ ≤ Cv*d*Real.log (1/d) :=
      (hvd x hx i).trans (by nlinarith [mul_nonneg (mul_nonneg hCv.le (le_of_lt hdpos)) (sub_nonneg.mpr hlogd)])
    have hw : ‖iteratedFDeriv ℝ n (doublingBoundaryAtInteriorWeightedHeightError d i) x‖ ≤ Cw*d*Real.log (1/d) :=
      (hwd x hx i).trans (by nlinarith [mul_nonneg (mul_nonneg hCw.le (le_of_lt hdpos)) (sub_nonneg.mpr hlogd)])
    change ‖iteratedFDeriv ℝ n (fun y => doublingBackgroundHeightError d i y+
      doublingBoundaryAtInteriorWeightedHeightError d i y+doublingInteriorWeightedHeight d i y+
      doublingFullSelfHeightError d i y-doublingFullMatchingLog d i y) x‖ ≤ _
    rw [fun_iteratedFDeriv_sub_apply (f := fun y => doublingBackgroundHeightError d i y+
      doublingBoundaryAtInteriorWeightedHeightError d i y+doublingInteriorWeightedHeight d i y+doublingFullSelfHeightError d i y)
      (g := doublingFullMatchingLog d i) ((((hcb.add hcw).add hcv).add hcs).of_le (by simp)) (hcl.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (f := fun y => doublingBackgroundHeightError d i y+
        doublingBoundaryAtInteriorWeightedHeightError d i y+doublingInteriorWeightedHeight d i y)
        (g := doublingFullSelfHeightError d i) (((hcb.add hcw).add hcv).of_le (by simp)) (hcs.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (f := fun y => doublingBackgroundHeightError d i y+
        doublingBoundaryAtInteriorWeightedHeightError d i y) (g := doublingInteriorWeightedHeight d i)
        ((hcb.add hcw).of_le (by simp)) (hcv.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (f := doublingBackgroundHeightError d i)
        (g := doublingBoundaryAtInteriorWeightedHeightError d i) (hcb.of_le (by simp)) (hcw.of_le (by simp))]
    have h1 := norm_sub_le
      (iteratedFDeriv ℝ n (doublingBackgroundHeightError d i) x+
        iteratedFDeriv ℝ n (doublingBoundaryAtInteriorWeightedHeightError d i) x+
        iteratedFDeriv ℝ n (doublingInteriorWeightedHeight d i) x+
        iteratedFDeriv ℝ n (doublingFullSelfHeightError d i) x)
      (iteratedFDeriv ℝ n (doublingFullMatchingLog d i) x)
    have h2 := norm_add_le
      (iteratedFDeriv ℝ n (doublingBackgroundHeightError d i) x+
        iteratedFDeriv ℝ n (doublingBoundaryAtInteriorWeightedHeightError d i) x+
        iteratedFDeriv ℝ n (doublingInteriorWeightedHeight d i) x)
      (iteratedFDeriv ℝ n (doublingFullSelfHeightError d i) x)
    have h3 := norm_add_le
      (iteratedFDeriv ℝ n (doublingBackgroundHeightError d i) x+
        iteratedFDeriv ℝ n (doublingBoundaryAtInteriorWeightedHeightError d i) x)
      (iteratedFDeriv ℝ n (doublingInteriorWeightedHeight d i) x)
    have h4 := norm_add_le (iteratedFDeriv ℝ n (doublingBackgroundHeightError d i) x)
      (iteratedFDeriv ℝ n (doublingBoundaryAtInteriorWeightedHeightError d i) x)
    nlinarith only [h1,h2,h3,h4,hb,hw,hv,hs,hl]

end SteklovLean.Realization.Finite


