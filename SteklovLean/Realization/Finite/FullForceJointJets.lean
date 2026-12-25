module

public import SteklovLean.Realization.Finite.BoundaryAtInteriorForceJointJets
public import SteklovLean.Realization.Finite.InteriorForceJointJets
public import SteklovLean.Realization.Finite.InteriorSelfJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {I J : Type*} [Fintype I] [Fintype J]
local instance localInstance_a58f1a0c_1 : DecidableEq I := Classical.decEq I

/-- The complete original source interaction force error divided by the
ORIGINAL variable own waist. True selects radial, false angular. -/
def doublingFullInteractionForceError (radial : Bool) (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  (doublingBoundaryAtInteriorWeightedForce radial d i y+
    doublingInteriorWeightedForceError d i (if radial then ((1,0),(0,0)) else ((0,0),(1,0))) y)/
    doublingFullWeight y i

/-- Dividing BOTH complete source sums by the original variable own waist
preserves every joint source-rate estimate on ONE positive original
neighborhood selected before compact subsets and derivative orders. -/
theorem doublingFullInteractionForceError_open_allOrders_rate (radial : Bool)
    (y0 : FiniteDoublingCoordinates I J) (hpos : ∀ i, 0 < doublingFullWeight y0 i)
    (hinj : Function.Injective (doublingComplexPoint y0)) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ y ∈ U, (∀ i, 0 < doublingFullWeight y i) ∧ Function.Injective (doublingComplexPoint y)) ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ContDiffOn ℝ ∞ (doublingFullInteractionForceError radial d i) U) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I,
          ‖iteratedFDeriv ℝ n (doublingFullInteractionForceError radial d i) x‖ ≤ C*(d*Real.log (1/d)) := by
  let v : (ℝ × ℝ) × (ℝ × ℝ) := if radial then ((1,0),(0,0)) else ((0,0),(1,0))
  obtain ⟨V,hV,hyV,hvinj,hvs,hvrate⟩ := doublingInteriorWeightedForceError_open_allOrders_rate v y0 hinj
  obtain ⟨W,hW,hyW,hws,hwrate⟩ := doublingBoundaryAtInteriorWeightedForce_open_allOrders_rate radial y0
  have hw : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) y0 := by
    intro i; unfold doublingFullWeight; fun_prop
  have hp : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0, ∀ i, 0 < doublingFullWeight y i :=
    Filter.eventually_all.mpr (fun i => (hw i).eventually (Ioi_mem_nhds (hpos i)))
  obtain ⟨Q,hQ,hQo,hyQ⟩ := mem_nhds_iff.mp hp
  let U := (V ∩ W) ∩ Q
  have hU : IsOpen U := (hV.inter hW).inter hQo
  have hpositive : ∀ x ∈ U, ∀ i, 0 < doublingFullWeight x i := fun x hx => hQ hx.2
  have hg (i : I) : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      (doublingFullWeight y i)⁻¹) U := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
      unfold doublingFullWeight; fun_prop
    exact (hh.inv (ne_of_gt (hpositive x hx i))).contDiffWithinAt
  let F := fun d (i : I) (y : FiniteDoublingCoordinates I J) =>
    doublingBoundaryAtInteriorWeightedForce radial d i y+doublingInteriorWeightedForceError d i v y
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : I, ContDiffOn ℝ ∞ (F d i) U := by
    filter_upwards [hvs,hws] with d hv hw
    intro i
    exact ((hw i).mono (fun x hx => hx.1.2)).add ((hv i).mono (fun x hx => hx.1.1))
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]; linarith
  have he (d : ℝ) (i : I) : doublingFullInteractionForceError radial d i =
      (fun y : FiniteDoublingCoordinates I J => (doublingFullWeight y i)⁻¹*F d i y) := by
    funext y
    simp only [doublingFullInteractionForceError,F,v,div_eq_mul_inv,mul_comm]
  refine ⟨U,hU,⟨⟨hyV,hyW⟩,hyQ⟩,fun x hx => ⟨hpositive x hx,hvinj x hx.1.1⟩,?_,?_⟩
  · filter_upwards [hs] with d hd
    intro i
    rw [he]
    exact (hg i).mul (hd i)
  · intro K hK hKU n
    have hr : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I, ‖iteratedFDeriv ℝ m (F d i) x‖ ≤ C*(d*Real.log (1/d)) := by
      intro m
      obtain ⟨Cv,hCv,hvr⟩ := hvrate K hK (fun x hx => (hKU hx).1.1) m
      obtain ⟨Cw,hCw,hwr⟩ := hwrate K hK (fun x hx => (hKU hx).1.2) m
      refine ⟨Cv+Cw,by positivity,?_⟩
      filter_upwards [hvr,hwr,hvs,hws,hlog,self_mem_nhdsWithin] with d hv hw hvsm hwsm hld hdpos
      intro x hx i
      have hcv := (hvsm i).contDiffAt (hV.mem_nhds (hKU hx).1.1)
      have hcw := (hwsm i).contDiffAt (hW.mem_nhds (hKU hx).1.2)
      change ‖iteratedFDeriv ℝ m (fun y : FiniteDoublingCoordinates I J =>
        doublingBoundaryAtInteriorWeightedForce radial d i y+doublingInteriorWeightedForceError d i v y) x‖ ≤ _
      rw [fun_iteratedFDeriv_add_apply (hcw.of_le (by simp)) (hcv.of_le (by simp))]
      have hb : ‖iteratedFDeriv ℝ m (doublingBoundaryAtInteriorWeightedForce radial d i) x‖ ≤
          Cw*(d*Real.log (1/d)) := by
        have hm := mul_le_mul_of_nonneg_left hld (mul_nonneg hCw.le (show 0 ≤ d from le_of_lt hdpos))
        exact (hw x hx i).trans (by simpa only [mul_one,mul_assoc] using hm)
      have hh := norm_add_le
        (iteratedFDeriv ℝ m (doublingBoundaryAtInteriorWeightedForce radial d i) x)
        (iteratedFDeriv ℝ m (doublingInteriorWeightedForceError d i v) x)
      nlinarith only [hh,hb,hv x hx i]
    have hi : ∀ i : I, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingFullInteractionForceError radial d i) x‖ ≤ C*(d*Real.log (1/d)) := by
      intro i
      obtain ⟨C,hC,hbound⟩ := compactSmoothMultiplier_allOrders_source_rate hU hK hKU (hg i)
        realizationCriticalErrorScale_eventually_nonneg (hs.mono (fun d hd => hd i))
        (fun m => by
          obtain ⟨C,hC,hbound⟩ := hr m
          exact ⟨C,hC,hbound.mono (fun d hd x hx => hd x hx i)⟩) n
      refine ⟨C,hC,?_⟩
      filter_upwards [hbound] with d hd
      intro x hx
      rw [he]
      exact hd x hx
    choose A hA hbound using hi
    let C0 := (∑ i, A i)+1
    have hC0 : 0 < C0 := by
      have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hA i).le)
      dsimp [C0]; linarith
    refine ⟨C0,hC0,?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound,realizationCriticalErrorScale_eventually_nonneg]
      with d hd hscale
    intro x hx i
    have hle : A i ≤ ∑ k, A k := Finset.single_le_sum (fun k _ => (hA k).le) (Finset.mem_univ i)
    exact (hd i x hx).trans (mul_le_mul_of_nonneg_right
      (show A i ≤ C0 by dsimp [C0]; linarith) hscale)

/-- Genuine joint smoothness of the normalized original radial background. -/
theorem doublingBackgroundRadialError_contDiffAt (d : ℝ) (i : I)
    (x : FiniteDoublingCoordinates I J) (hw : 0 < doublingFullWeight x i) :
    ContDiffAt ℝ ∞ (doublingBackgroundRadialError d i) x := by
  have hb : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBackground y) x := by
    unfold doublingBackground; fun_prop
  have hweight : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
    unfold doublingFullWeight; fun_prop
  have ho : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
  have hh : ContDiff ℝ ∞ (deriv (upsilon (realizationCriticalParameter d))) :=
    (contDiff_infty_iff_deriv.mp (upsilon_contDiff _)).2
  exact (hb.div hweight hw.ne').mul (((hh.contDiffAt.comp x ho).div_const d).add contDiffAt_const)

/-- Actual corrected radial self force is jointly smooth on its native far carrier. -/
theorem doublingFullSelfRadialError_contDiffAt {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2))
    (i : I) (x : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) :
    ContDiffAt ℝ ∞ (doublingFullSelfRadialError d i) x := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith [hd.2])]
    exact hd.1.ne'
  have hs := (interiorPoleRadialSelfForce_centered_contDiffOn_far hc.1 hc.2 hcrit).contDiffAt
    (isOpen_Ioi.mem_nhds hfar)
  have ho : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
  have hcenter : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      interiorPoleRadialSelfForce (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)-(1/2 : ℝ)) x := by
    convert! hs.comp x ho using 1
  have hw : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+doublingOffset y i))) x := by
    unfold doublingOffset; fun_prop
  have he : doublingFullSelfRadialError d i = (fun y : FiniteDoublingCoordinates I J =>
      (interiorPoleRadialSelfForce (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)-(1/2 : ℝ))+
        (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+doublingOffset y i))) := by
    funext y; unfold doublingFullSelfRadialError; ring
  rw [he]
  exact hcenter.add hw

/-- Complete original radial/angular full-force error. Angular own and
background terms vanish by the proved native identities. -/
def doublingCompleteFullForceError (radial : Bool) (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  if radial then doublingBackgroundRadialError d i y+doublingFullInteractionForceError true d i y+
    doublingFullSelfRadialError d i y else doublingFullInteractionForceError false d i y

/-- Exact equality to BOTH original full-force residual errors, retaining
the source-fixed self force, all denominators, and original complex signs. -/
theorem doublingCompleteFullForceError_eq_native (radial : Bool) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (hinj : Function.Injective (doublingComplexPoint y))
    (hfar : ∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset y i)
    (i : I) (hw : 0 < doublingFullWeight y i) :
    let A := criticalFiniteDoublingData d y hdom
    doublingCompleteFullForceError radial d i y = if radial then
      finiteDoublingFullRadialForce d A i-(limitingDoublingFullForce y i).re
      else finiteDoublingFullAngularForce d A i+(limitingDoublingFullForce y i).im := by
  have hi := doublingInteriorWeightedForceError_eq_native hd y hdom hfar hinj i
  dsimp only
  cases radial
  · rw [if_neg Bool.false_ne_true,criticalFullAngularForce_error_decomposition hd y hdom hinj i (hfar i).le]
    unfold doublingCompleteFullForceError doublingFullInteractionForceError
    simp only [Bool.false_eq_true,ite_false]
    rw [doublingBoundaryAtInteriorWeightedForce_eq_native false hd y hdom i (hfar i),hi.2]
    rfl
  · rw [if_pos rfl,criticalFullRadialForce_error_decomposition hd y hdom hinj i (hfar i) hw.ne']
    unfold doublingCompleteFullForceError doublingFullInteractionForceError
    simp only [ite_true]
    rw [doublingBoundaryAtInteriorWeightedForce_eq_native true hd y hdom i (hfar i),hi.1]
    unfold doublingBackgroundRadialError doublingFullSelfRadialError
    simp only [ite_true,div_eq_mul_inv]
    dsimp only [criticalFiniteDoublingData]
    ring

/-- BOTH COMPLETE original full-force errors are jointly smooth and have
O(d log(1/d)) at every joint order on compact subsets of ONE positive
separated original neighborhood selected before orders. -/
theorem doublingCompleteFullForceError_open_allOrders_rate (radial : Bool)
    (y0 : FiniteDoublingCoordinates I J) (hpos : ∀ i, 0 < doublingFullWeight y0 i)
    (hinj : Function.Injective (doublingComplexPoint y0)) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ y ∈ U, (∀ i, 0 < doublingFullWeight y i) ∧ Function.Injective (doublingComplexPoint y)) ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U,
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) ∧
        (∀ i, ContDiffAt ℝ ∞ (doublingCompleteFullForceError radial d i) x)) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ i : I,
          ‖iteratedFDeriv ℝ n (doublingCompleteFullForceError radial d i) x‖ ≤ C*(d*Real.log (1/d)) := by
  obtain ⟨V,hV,hyV,hgood,hvs,hvrate⟩ := doublingFullInteractionForceError_open_allOrders_rate radial y0 hpos hinj
  have hoff : ∀ i, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) y0 := by
    intro i; unfold doublingOffset; fun_prop
  obtain ⟨M,hM,hbounded⟩ := finiteRealParameters_eventually_bounded hoff
  obtain ⟨Q,hQ,hQo,hyQ⟩ := mem_nhds_iff.mp hbounded
  let U := V ∩ Q
  have hU : IsOpen U := hV.inter hQo
  have hpositive : ∀ x ∈ U, ∀ i, 0 < doublingFullWeight x i := fun x hx => (hgood x hx.1).1
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hfar : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ U, ∀ i,
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i := by
    filter_upwards [hgeometry M hM] with d hd
    intro x hx i
    exact (hd (doublingOffset x i) (hQ hx.2 i)).1
  refine ⟨U,hU,⟨hyV,hyQ⟩,fun x hx => hgood x hx.1,?_,?_⟩
  · filter_upwards [hvs,hfar,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hv hf hdpos hdhalf
    intro x hx
    refine ⟨hf x hx,?_⟩
    intro i
    have hn := (hv i).contDiffAt (hV.mem_nhds hx.1)
    cases radial
    · exact hn
    · exact ((doublingBackgroundRadialError_contDiffAt d i x (hpositive x hx i)).add hn).add
        (doublingFullSelfRadialError_contDiffAt ⟨hdpos,hdhalf⟩ i x (hf x hx i))
  · intro K hK hKU n
    obtain ⟨Cn,hCn,hnrate⟩ := hvrate K hK (fun x hx => (hKU hx).1) n
    choose Ab hAb hbr using (fun i : I => doublingBackgroundRadialError_allOrders_compact_rate i hK
      (fun x hx => hpositive x (hKU hx) i) n)
    choose As hAs hsr using (fun i : I => doublingFullSelfRadialError_allOrders_compact_rate i hK n)
    let Db := (∑ i, Ab i)+1
    let Ds := (∑ i, As i)+1
    have hDb : 0 < Db := by
      have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hAb i).le)
      dsimp [Db]; linarith
    have hDs : 0 < Ds := by
      have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hAs i).le)
      dsimp [Ds]; linarith
    refine ⟨Cn+Db+Ds,by positivity,?_⟩
    filter_upwards [hnrate,Filter.eventually_all.mpr hbr,Filter.eventually_all.mpr hsr,
      hvs,hfar,realizationCriticalErrorScale_eventually_nonneg,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hn hb hs hv hf hscale hdpos hdhalf
    intro x hx i
    have hnb := hn x hx i
    have hbb : ‖iteratedFDeriv ℝ n (doublingBackgroundRadialError d i) x‖ ≤ Db*(d*Real.log (1/d)) := by
      have hle : Ab i ≤ ∑ k, Ab k := Finset.single_le_sum (fun k _ => (hAb k).le) (Finset.mem_univ i)
      have hh : Ab i ≤ Db := by dsimp [Db]; linarith
      have he := mul_le_mul_of_nonneg_right hh hscale
      exact (hb i x hx).trans (by simpa only [mul_assoc] using he)
    have hsb : ‖iteratedFDeriv ℝ n (doublingFullSelfRadialError d i) x‖ ≤ Ds*(d*Real.log (1/d)) := by
      have hle : As i ≤ ∑ k, As k := Finset.single_le_sum (fun k _ => (hAs k).le) (Finset.mem_univ i)
      have hh : As i ≤ Ds := by dsimp [Ds]; linarith
      have he := mul_le_mul_of_nonneg_right hh hscale
      exact (hs i x hx).trans (by simpa only [mul_assoc] using he)
    have hnc := (hv i).contDiffAt (hV.mem_nhds (hKU hx).1)
    cases radial
    · change ‖iteratedFDeriv ℝ n (doublingFullInteractionForceError false d i) x‖ ≤ _
      nlinarith only [hnb,mul_nonneg hDb.le hscale,mul_nonneg hDs.le hscale]
    · have hbc := doublingBackgroundRadialError_contDiffAt d i x (hpositive x (hKU hx) i)
      have hsc := doublingFullSelfRadialError_contDiffAt ⟨hdpos,hdhalf⟩ i x (hf x (hKU hx) i)
      change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        doublingBackgroundRadialError d i y+doublingFullInteractionForceError true d i y+
        doublingFullSelfRadialError d i y) x‖ ≤ _
      rw [fun_iteratedFDeriv_add_apply (f := fun y => doublingBackgroundRadialError d i y+
        doublingFullInteractionForceError true d i y) (g := doublingFullSelfRadialError d i)
          ((hbc.add hnc).of_le (by simp)) (hsc.of_le (by simp)),
        fun_iteratedFDeriv_add_apply (f := doublingBackgroundRadialError d i)
          (g := doublingFullInteractionForceError true d i) (hbc.of_le (by simp)) (hnc.of_le (by simp))]
      have h1 := norm_add_le
        (iteratedFDeriv ℝ n (doublingBackgroundRadialError d i) x+
          iteratedFDeriv ℝ n (doublingFullInteractionForceError true d i) x)
        (iteratedFDeriv ℝ n (doublingFullSelfRadialError d i) x)
      have h2 := norm_add_le (iteratedFDeriv ℝ n (doublingBackgroundRadialError d i) x)
        (iteratedFDeriv ℝ n (doublingFullInteractionForceError true d i) x)
      nlinarith only [h1,h2,hbb,hnb,hsb]

end SteklovLean.Realization.Finite


