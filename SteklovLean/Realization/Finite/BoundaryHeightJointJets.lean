module

public import SteklovLean.Realization.Finite.BoundaryForceWeightedJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Original scaled native other-boundary height coefficient error. -/
def doublingBoundaryPairHeightError {I J : Type*} (d : ℝ) (j k : J)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
    (doublingBoundaryAngle y k : AddCircle (2*Real.pi))
    (boundaryCylinderPoint (realizationCriticalParameter d)
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi)))-realizationCriticalParameter 0/2

/-- Exact native height germ when BOTH boundary source and target vary.
The fixed representative shift is certified in the original circle. -/
theorem doublingBoundaryPairHeightError_germ {I J : Type*} [Fintype I] [Fintype J]
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2)) (j k : J) (a : ℝ)
    (ha : (a : AddCircle (2*Real.pi)) = 0) (x : FiniteDoublingCoordinates I J)
    (hx : a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k) ∈ Ioo (0 : ℝ) (2*Real.pi)) :
    doublingBoundaryPairHeightError d j k =ᶠ[𝓝 x]
      (fun y => d*boundaryArticleKernel (realizationCriticalParameter d)
        (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))-realizationCriticalParameter 0/2) := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcont : ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
      a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k)) x := by
    unfold doublingBoundaryAngle; fun_prop
  filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds hx)] with y hy
  have hangle : (doublingBoundaryAngle y j : AddCircle (2*Real.pi)) =
      (doublingBoundaryAngle y k : AddCircle (2*Real.pi))+
        ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) : AddCircle (2*Real.pi)) := by
    simp only [AddCircle.coe_add,AddCircle.coe_sub,ha,zero_add]
    abel
  unfold doublingBoundaryPairHeightError
  rw [hangle,boundaryCylinderPoleFieldExtension_positive_chart hc.1 hc.2 hy]

/-- All joint operator norms of the SCALED height kernel after an arbitrary
affine angular pullback satisfy O(d), including order zero and the zero mode. -/
theorem criticalBoundaryHeightKernel_affine_allOrders_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a : ℝ) (n : ℕ) {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ioo (0 : ℝ) (2*Real.pi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x : E, a+L x ∈ K →
        ‖iteratedFDeriv ℝ n (fun y : E => d*boundaryArticleKernel (realizationCriticalParameter d)
          (a+L y)-realizationCriticalParameter 0/2) x‖ ≤ C*d := by
  obtain ⟨A,hA,hbound⟩ := boundaryArticleKernel_scaled_allOrders_linear_rate n hK hsub
  refine ⟨A*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hdhalf
  intro x hx
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hf : ContDiffOn ℝ ∞ (fun t => d*boundaryArticleKernel (realizationCriticalParameter d) t-
      realizationCriticalParameter 0/2) (Ioo (0 : ℝ) (2*Real.pi)) := by
    intro t ht
    exact ((contDiffAt_const.mul (boundaryArticleKernel_contDiffAt hc.1 hc.2 ht)).sub
      contDiffAt_const).contDiffWithinAt
  have hb := scalarAffinePullback_iteratedFDeriv_bound L a isOpen_Ioo hf n (hsub hx)
  exact hb.trans ((mul_le_mul_of_nonneg_right (hd (a+L x) hx)
    (pow_nonneg (norm_nonneg L) n)).trans (by nlinarith only [mul_pos hA (show 0 < d from hdpos)]))

/-- A fixed open native-separated pair neighborhood supports genuine joint
smoothness and all Frechet orders of its actual height error, BEFORE weights. -/
theorem doublingBoundaryPairHeightError_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (j k : J)
    (y0 : FiniteDoublingCoordinates I J)
    (hne : (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)) ≠
      (doublingBoundaryAngle y0 k : AddCircle (2*Real.pi))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (doublingBoundaryPairHeightError d j k) U) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ U, ‖iteratedFDeriv ℝ n (doublingBoundaryPairHeightError d j k) x‖ ≤ C*d := by
  obtain ⟨theta,ht,he⟩ := angle_exists_positive_representative
    ((doublingBoundaryAngle y0 j : Real.Angle)-(doublingBoundaryAngle y0 k : Real.Angle))
    (sub_ne_zero.mpr hne)
  let a := theta-(doublingBoundaryAngle y0 j-doublingBoundaryAngle y0 k)
  have ha : (a : AddCircle (2*Real.pi)) = 0 := by
    change (a : Real.Angle) = 0
    dsimp [a]
    simp only [he,sub_self]
  let lo := theta/2
  let hi := (theta+2*Real.pi)/2
  let U : Set (FiniteDoublingCoordinates I J) :=
    {x | a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k) ∈ Ioo lo hi}
  have hopen : IsOpen U := isOpen_Ioo.preimage (by unfold doublingBoundaryAngle; fun_prop)
  have hpoint : y0 ∈ U := by
    change a+(doublingBoundaryAngle y0 j-doublingBoundaryAngle y0 k) ∈ Ioo lo hi
    dsimp [a,lo,hi]
    constructor <;> linarith [ht.1,ht.2]
  have hsub : Icc lo hi ⊆ Ioo (0 : ℝ) (2*Real.pi) := by
    intro t htm
    dsimp [lo,hi] at htm
    constructor <;> linarith [ht.1,ht.2,htm.1,htm.2]
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingBoundaryAngle y j-doublingBoundaryAngle y k
          map_add' := by intros; simp [doublingBoundaryAngle]; ring
          map_smul' := by intros; simp [doublingBoundaryAngle,mul_sub] }
      cont := by unfold doublingBoundaryAngle; fun_prop }
  refine ⟨U,hopen,hpoint,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hdpos hdhalf
    intro x hx
    have hxd := hsub ⟨hx.1.le,hx.2.le⟩
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    have hg : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k)) x := by
      unfold doublingBoundaryAngle; fun_prop
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        d*boundaryArticleKernel (realizationCriticalParameter d)
          (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))-realizationCriticalParameter 0/2) x := by
      apply ContDiffAt.sub _ contDiffAt_const
      apply contDiffAt_const.mul
      convert! (boundaryArticleKernel_contDiffAt hc.1 hc.2 hxd).comp x hg using 1
    exact (hh.congr_of_eventuallyEq
      (doublingBoundaryPairHeightError_germ ⟨hdpos,hdhalf⟩ j k a ha x hxd)).contDiffWithinAt
  · intro n
    obtain ⟨C,hC,hbound⟩ := criticalBoundaryHeightKernel_affine_allOrders_rate L a n isCompact_Icc hsub
    refine ⟨C,hC,?_⟩
    filter_upwards [hbound,self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hd hdpos hdhalf
    intro x hx
    have he := doublingBoundaryPairHeightError_germ ⟨hdpos,hdhalf⟩ j k a ha x (hsub ⟨hx.1.le,hx.2.le⟩)
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hd x ⟨hx.1.le,hx.2.le⟩

/-- Complete OTHER-boundary-source contribution to the original boundary
height error, retaining the original variable boundary source weights. -/
def doublingBoundaryWeightedHeightError {I J : Type*} [Fintype J]
    (d : ℝ) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ := by
  classical
  exact ∑ k ∈ Finset.univ.erase j, doublingBoundaryWeight y k*doublingBoundaryPairHeightError d j k y

/-- One fixed original neighborhood supports ALL joint orders of the ENTIRE
weighted other-boundary height error, uniformly over observations and compact carriers. -/
theorem doublingBoundaryWeightedHeight_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j : J, ContDiffOn ℝ ∞ (doublingBoundaryWeightedHeightError d j) U) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ U →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j : J, ‖iteratedFDeriv ℝ n (doublingBoundaryWeightedHeightError d j) x‖ ≤ C*d := by
  classical
  let P := {p : J × J // p.1 ≠ p.2}
  have hp : ∀ p : P, ∃ U : Set (FiniteDoublingCoordinates I J), IsOpen U ∧ y0 ∈ U ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (doublingBoundaryPairHeightError d p.1.1 p.1.2) U) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ U, ‖iteratedFDeriv ℝ n (doublingBoundaryPairHeightError d p.1.1 p.1.2) x‖ ≤ C*d := by
    intro p
    exact doublingBoundaryPairHeightError_open_allOrders_rate _ _ y0 (fun h => p.2 (hinj h))
  choose V hV hyV hs hr using hp
  let U := ⋂ p : P, V p
  have hU : IsOpen U := isOpen_iInter_of_finite hV
  have hsub (p : P) : U ⊆ V p := fun x hx => mem_iInter.mp hx p
  have hg (k : J) : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y k) U := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y k) x := by
      unfold doublingBoundaryWeight; fun_prop
    exact hh.contDiffWithinAt
  have hsmooth : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p : P,
      ContDiffOn ℝ ∞ (doublingBoundaryPairHeightError d p.1.1 p.1.2) U := by
    filter_upwards [Filter.eventually_all.mpr hs] with d hd
    intro p
    exact (hd p).mono (hsub p)
  refine ⟨U,hU,mem_iInter.mpr hyV,?_,?_⟩
  · filter_upwards [hsmooth] with d hd
    intro j x hx
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    intro k hk
    let p : P := ⟨(j,k),(Finset.mem_erase.mp hk).1.symm⟩
    exact ((hg k).contDiffAt (hU.mem_nhds hx)).mul
      ((hd p).contDiffAt (hU.mem_nhds hx))
  · intro K hK hKU n
    have hpair : ∀ p : P, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y p.1.2*doublingBoundaryPairHeightError d p.1.1 p.1.2 y) x‖ ≤ C*d := by
      intro p
      have hcoeff : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
          ∀ x ∈ K, ‖iteratedFDeriv ℝ m (doublingBoundaryPairHeightError d p.1.1 p.1.2) x‖ ≤ C*d := by
        intro m
        obtain ⟨C,hC,hbound⟩ := hr p m
        exact ⟨C,hC,hbound.mono (fun d hd x hx => hd x (hsub p (hKU hx)))⟩
      exact compactSmoothMultiplier_allOrders_linear_rate hU hK hKU (hg p.1.2)
        (hsmooth.mono (fun d hd => hd p)) hcoeff n
    choose A hA hbound using hpair
    let D := (∑ p : P, A p)+1
    have hsum : 0 ≤ ∑ p : P, A p := Finset.sum_nonneg (fun p _ => (hA p).le)
    have hD : 0 < D := by dsimp [D]; linarith
    refine ⟨(Fintype.card J+1 : ℝ)*D,by positivity,?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound,hsmooth,self_mem_nhdsWithin] with d hd hs hdpos
    intro x hx j
    have hterm : ∀ k ∈ Finset.univ.erase j, ContDiffAt ℝ n
        (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y k*doublingBoundaryPairHeightError d j k y) x := by
      intro k hk
      let p : P := ⟨(j,k),(Finset.mem_erase.mp hk).1.symm⟩
      exact (((hg k).contDiffAt (hU.mem_nhds (hKU hx))).mul
        ((hs p).contDiffAt (hU.mem_nhds (hKU hx)))).of_le (by simp)
    change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
      ∑ k ∈ Finset.univ.erase j, doublingBoundaryWeight y k*doublingBoundaryPairHeightError d j k y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hterm]
    have hpoint : ∀ k ∈ Finset.univ.erase j,
        ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          doublingBoundaryWeight y k*doublingBoundaryPairHeightError d j k y) x‖ ≤ D*d := by
      intro k hk
      let p : P := ⟨(j,k),(Finset.mem_erase.mp hk).1.symm⟩
      have hle : A p ≤ ∑ q : P, A q := Finset.single_le_sum (fun q _ => (hA q).le) (Finset.mem_univ p)
      exact (hd p x hx).trans (mul_le_mul_of_nonneg_right
        (show A p ≤ D by dsimp [D]; linarith) (le_of_lt hdpos))
    calc
      _ ≤ ∑ k ∈ Finset.univ.erase j, ‖iteratedFDeriv ℝ n
          (fun y : FiniteDoublingCoordinates I J =>
            doublingBoundaryWeight y k*doublingBoundaryPairHeightError d j k y) x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.univ.erase j, D*d := Finset.sum_le_sum hpoint
      _ ≤ (Fintype.card J+1 : ℝ)*D*d := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hc : ((Finset.univ.erase j).card : ℝ) ≤ Fintype.card J := by
          exact_mod_cast Finset.card_le_card (Finset.erase_subset j Finset.univ)
        have hdd : 0 ≤ D*d := mul_nonneg hD.le (le_of_lt hdpos)
        nlinarith only [mul_le_mul_of_nonneg_right hc hdd,hdd]

end SteklovLean.Realization.Finite


