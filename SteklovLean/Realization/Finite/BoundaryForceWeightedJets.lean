module

public import SteklovLean.Realization.Finite.BoundaryForceJointNeighborhood

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Genuine joint smoothness of the actual native boundary coefficient error
away from coincidence, including variation of the source angle. -/
theorem doublingBoundaryPairForceError_contDiffAt
    {I J : Type*} [Fintype I] [Fintype J] (j k : J) {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (x : FiniteDoublingCoordinates I J)
    (hne : (doublingBoundaryAngle x j : AddCircle (2*Real.pi)) ≠
      (doublingBoundaryAngle x k : AddCircle (2*Real.pi))) :
    ContDiffAt ℝ ∞ (doublingBoundaryPairForceError d j k) x := by
  obtain ⟨theta,htheta,heq⟩ := angle_exists_positive_representative
    ((doublingBoundaryAngle x j : Real.Angle)-(doublingBoundaryAngle x k : Real.Angle))
    (sub_ne_zero.mpr hne)
  let a := theta-(doublingBoundaryAngle x j-doublingBoundaryAngle x k)
  have ha : (a : AddCircle (2*Real.pi)) = 0 := by
    change (a : Real.Angle) = 0
    dsimp [a]
    simp only [heq,sub_self]
  have ht : a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k) ∈ Ioo (0 : ℝ) (2*Real.pi) := by
    simpa only [a,sub_add_cancel] using htheta
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hcont : ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
      a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k)) x := by
    unfold doublingBoundaryAngle; fun_prop
  have he : (fun y : FiniteDoublingCoordinates I J =>
        deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension (realizationCriticalParameter d)
          (doublingBoundaryAngle y k : AddCircle (2*Real.pi))
          (boundaryCylinderPoint (realizationCriticalParameter d)
            ((doublingBoundaryAngle y j : AddCircle (2*Real.pi))+(phi : AddCircle (2*Real.pi))))) 0-
        deriv boundaryStarKernel (doublingBoundaryAngle y j-doublingBoundaryAngle y k)) =ᶠ[𝓝 x]
      (fun y => deriv (boundaryArticleKernel (realizationCriticalParameter d))
        (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))-
        deriv boundaryStarKernel (a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k))) := by
    filter_upwards [hcont.eventually (isOpen_Ioo.mem_nhds ht)] with y hy
    have hangle : ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) :
        AddCircle (2*Real.pi)) = (doublingBoundaryAngle y j : AddCircle (2*Real.pi))-
        (doublingBoundaryAngle y k : AddCircle (2*Real.pi)) := by
      simp only [AddCircle.coe_add,AddCircle.coe_sub,ha,zero_add]
    have hw : (doublingBoundaryAngle y j : AddCircle (2*Real.pi)) =
        (doublingBoundaryAngle y k : AddCircle (2*Real.pi))+
          ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) : AddCircle (2*Real.pi)) := by
      rw [hangle]; abel
    rw [boundaryOtherSource_trace_deriv_eq hc.1 hc.2 hy _ _ hw]
    have hs : ((doublingBoundaryAngle y j-doublingBoundaryAngle y k : ℝ) : Real.Angle) =
        ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) : Real.Angle) := by
      have heq : ((a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k) : ℝ) : Real.Angle) =
          ((doublingBoundaryAngle y j-doublingBoundaryAngle y k : ℝ) : Real.Angle) := by
        convert! hangle using 1
      exact heq.symm
    rw [boundaryStarKernel_deriv_eq_of_coe_eq _ _ hs]
  have h1 : ContDiffAt ℝ ∞ (deriv (boundaryArticleKernel (realizationCriticalParameter d)))
      (a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k)) :=
    (boundaryArticleKernel_contDiffAt hc.1 hc.2 ht).derivWithin (m := ∞) (by simp)
  have hs : ContDiffAt ℝ ∞ boundaryStarKernel
      (a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k)) :=
    contDiffAt_const.mul ((boundaryShiftKernel_contDiffAt (by norm_num : (-1 : ℝ) < 0) ht.1 ht.2).add
      (boundaryShiftKernel_contDiffAt (by linarith [Real.sqrt_nonneg (2 : ℝ)] : -1 < Real.sqrt 2) ht.1 ht.2))
  have h2 : ContDiffAt ℝ ∞ (deriv boundaryStarKernel)
      (a+(doublingBoundaryAngle x j-doublingBoundaryAngle x k)) :=
    hs.derivWithin (m := ∞) (by simp)
  have hg : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      a+(doublingBoundaryAngle y j-doublingBoundaryAngle y k)) x := by
    unfold doublingBoundaryAngle; fun_prop
  have hh := (h1.sub h2).comp x hg
  exact hh.congr_of_eventuallyEq he

/-- Multiplication by a fixed smooth multiplier preserves all-order errors at a nonnegative source scale
errors on compact subsets of an open domain. All multiplier jet bounds are
concluded by compactness; the source error bounds are reusable hypotheses. -/
theorem compactSmoothMultiplier_allOrders_source_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) {f : ℝ → E → ℝ}
    {scale : ℝ → ℝ} (hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ scale d)
    (hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (f d) U)
    (hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (f d) x‖ ≤ C*scale d) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y => g y*f d y) x‖ ≤ C*scale d := by
  have hb : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ m g x‖ ≤ B := by
    intro m
    have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ m g x‖) K := by
      intro x hx
      exact ((hg.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
    obtain ⟨B,hB⟩ := hK.bddAbove_image hc
    refine ⟨max B 0+1,by positivity,?_⟩
    intro x hx
    exact (hB (mem_image_of_mem _ hx)).trans (by linarith [le_max_left B 0])
  choose B hBpos hB using hb
  choose A hApos hA using hr
  intro n
  let S := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*B i*A (n-i)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBpos i).le) (hApos (n-i)).le)
  refine ⟨S+1,by linarith,?_⟩
  have he : ∀ i : Fin (n+1), ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ (n-i.1) (f d) x‖ ≤ A (n-i.1)*scale d := fun i => hA (n-i.1)
  filter_upwards [hf,Filter.eventually_all.mpr he,hscale] with d hd hrates hspos
  intro x hx
  have hp := norm_iteratedFDerivWithin_mul_le hg hd hU.uniqueDiffOn (hKU hx)
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU (hKU hx)] at hp
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
      ‖iteratedFDeriv ℝ i g x‖*‖iteratedFDeriv ℝ (n-i) (f d) x‖) ≤ S*scale d := by
    dsimp only [S]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hh := hB i x hx
    have he := hrates ⟨i,Finset.mem_range.mp hi⟩ x hx
    calc
      _ ≤ (n.choose i : ℝ)*B i*(A (n-i)*scale d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) he
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hBpos i).le)
      _ = _ := by ring
  exact hp.trans (hs.trans (by nlinarith only [hspos]))

/-- Multiplication by a fixed smooth multiplier preserves all-order O(d)
errors on compact subsets of an open domain. All multiplier jet bounds are
concluded by compactness; the source error bounds are reusable hypotheses. -/
theorem compactSmoothMultiplier_allOrders_linear_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) {f : ℝ → E → ℝ}
    (hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (f d) U)
    (hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (f d) x‖ ≤ C*d) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y => g y*f d y) x‖ ≤ C*d := by
  have hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ d := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact le_of_lt hd
  exact compactSmoothMultiplier_allOrders_source_rate hU hK hKU hg hscale hf hr

/-- The actual boundary-pair force error with its ORIGINAL variable source
weight and inverse observation waist has every joint derivative O(d) on
compact subsets of ONE fixed positive separated neighborhood. -/
theorem doublingBoundaryWeightedPairForce_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ V : Set (FiniteDoublingCoordinates I J), IsOpen V ∧ y0 ∈ V ∧
      (∀ x ∈ V, (∀ j, 0 < doublingBoundaryWeight x j) ∧
        Function.Injective (fun j => (doublingBoundaryAngle x j : AddCircle (2*Real.pi)))) ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ V →
      ∀ j k : J, j ≠ k → ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
          (doublingBoundaryWeight y k/doublingBoundaryWeight y j)*
            doublingBoundaryPairForceError d j k y) x‖ ≤ C*d := by
  obtain ⟨U,hU,hy0,hrate⟩ := doublingBoundaryPairForces_open_allOrders_rate y0 hinj
  have hweight : ∀ j, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) y0 := by
    intro j; unfold doublingBoundaryWeight; fun_prop
  have hpositive : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0,
      ∀ j, 0 < doublingBoundaryWeight y j :=
    Filter.eventually_all.mpr (fun j => (hweight j).eventually (Ioi_mem_nhds (hpos j)))
  have hangle : ∀ j, ContinuousAt (fun y : FiniteDoublingCoordinates I J =>
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) y0 := by
    intro j
    apply ContinuousAt.comp (g := fun t : ℝ => (t : AddCircle (2*Real.pi)))
    · exact (AddCircle.continuous_mk' (2*Real.pi)).continuousAt
    · unfold doublingBoundaryAngle; fun_prop
  have hi := finiteCentres_eventually_injective
    (fun y : FiniteDoublingCoordinates I J => fun j =>
      (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) y0 hangle hinj
  have hgood : ∀ᶠ y : FiniteDoublingCoordinates I J in 𝓝 y0,
      y ∈ U ∧ (∀ j, 0 < doublingBoundaryWeight y j) ∧
      Function.Injective (fun j => (doublingBoundaryAngle y j : AddCircle (2*Real.pi))) := by
    filter_upwards [hU.mem_nhds hy0,hpositive,hi] with y hy hp hi
    exact ⟨hy,hp,hi⟩
  obtain ⟨V,hV,hVopen,hyV⟩ := mem_nhds_iff.mp hgood
  refine ⟨V,hVopen,hyV,(fun x hx => (hV hx).2),?_⟩
  intro K hK hKV j k hjk
  have hg : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      doublingBoundaryWeight y k/doublingBoundaryWeight y j) V := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y k) x := by
      unfold doublingBoundaryWeight; fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    exact (h1.div h2 (ne_of_gt ((hV hx).2.1 j))).contDiffWithinAt
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (doublingBoundaryPairForceError d j k) V := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hdpos hdhalf
    intro x hx
    exact (doublingBoundaryPairForceError_contDiffAt j k ⟨hdpos,hdhalf⟩ x
      (fun h => hjk ((hV hx).2.2 h))).contDiffWithinAt
  have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBoundaryPairForceError d j k) x‖ ≤ C*d := by
    intro n
    obtain ⟨C,hC,hbound⟩ := hrate n
    refine ⟨C,hC,?_⟩
    filter_upwards [hbound] with d hd
    intro x hx
    exact hd x (hV (hKV hx)).1 j k hjk
  exact compactSmoothMultiplier_allOrders_linear_rate hVopen hK hKV hg hf hr

/-- Complete normalized contribution of the other boundary sources to the
force error, retaining every original source weight and observation waist. -/
def doublingBoundaryWeightedForceError {I J : Type*} [Fintype J]
    (d : ℝ) (j : J) (y : FiniteDoublingCoordinates I J) : ℝ := by
  classical
  exact ∑ k ∈ Finset.univ.erase j, (doublingBoundaryWeight y k/doublingBoundaryWeight y j)*
    doublingBoundaryPairForceError d j k y

/-- The ENTIRE normalized boundary-source sum has all joint Frechet orders
O(d) on compact subsets of a SINGLE fixed positive separated neighborhood. -/
theorem doublingBoundaryWeightedForce_open_allOrders_rate
    {I J : Type*} [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hpos : ∀ j, 0 < doublingBoundaryWeight y0 j)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ V : Set (FiniteDoublingCoordinates I J), IsOpen V ∧ y0 ∈ V ∧
      ∀ K : Set (FiniteDoublingCoordinates I J), IsCompact K → K ⊆ V →
      ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ x ∈ K, ∀ j : J,
          ‖iteratedFDeriv ℝ n (doublingBoundaryWeightedForceError d j) x‖ ≤ C*d := by
  classical
  obtain ⟨V,hV,hyV,hdata,hpair⟩ := doublingBoundaryWeightedPairForce_open_allOrders_rate y0 hpos hinj
  refine ⟨V,hV,hyV,?_⟩
  intro K hK hKV n
  let P := {p : J × J // p.1 ≠ p.2}
  have hp : ∀ p : P, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        (doublingBoundaryWeight y p.1.2/doublingBoundaryWeight y p.1.1)*
          doublingBoundaryPairForceError d p.1.1 p.1.2 y) x‖ ≤ C*d := by
    intro p
    exact hpair K hK hKV p.1.1 p.1.2 p.2 n
  choose A hA hbound using hp
  let D := (∑ p : P, A p)+1
  have hsum : 0 ≤ ∑ p : P, A p := Finset.sum_nonneg (fun p _ => (hA p).le)
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨(Fintype.card J+1 : ℝ)*D,by positivity,?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdpos hdhalf
  intro x hx j
  have hterm : ∀ k ∈ Finset.univ.erase j, ContDiffAt ℝ n
      (fun y : FiniteDoublingCoordinates I J =>
        (doublingBoundaryWeight y k/doublingBoundaryWeight y j)*doublingBoundaryPairForceError d j k y) x := by
    intro k hk
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have h1 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y k) x := by
      unfold doublingBoundaryWeight; fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBoundaryWeight y j) x := by
      unfold doublingBoundaryWeight; fun_prop
    exact ((h1.div h2 (ne_of_gt ((hdata x (hKV hx)).1 j))).mul
      (doublingBoundaryPairForceError_contDiffAt j k ⟨hdpos,hdhalf⟩ x
        (fun h => hjk ((hdata x (hKV hx)).2 h)))).of_le (by simp)
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    ∑ k ∈ Finset.univ.erase j, (doublingBoundaryWeight y k/doublingBoundaryWeight y j)*
      doublingBoundaryPairForceError d j k y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hterm]
  have hpoint : ∀ k ∈ Finset.univ.erase j,
      ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        (doublingBoundaryWeight y k/doublingBoundaryWeight y j)*doublingBoundaryPairForceError d j k y) x‖ ≤ D*d := by
    intro k hk
    let p : P := ⟨(j,k),(Finset.mem_erase.mp hk).1.symm⟩
    have hle : A p ≤ ∑ q : P, A q := Finset.single_le_sum
      (fun q _ => (hA q).le) (Finset.mem_univ p)
    exact (hd p x hx).trans (mul_le_mul_of_nonneg_right
      (show A p ≤ D by dsimp [D]; linarith) (le_of_lt hdpos))
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase j, ‖iteratedFDeriv ℝ n
        (fun y : FiniteDoublingCoordinates I J =>
          (doublingBoundaryWeight y k/doublingBoundaryWeight y j)*doublingBoundaryPairForceError d j k y) x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.univ.erase j, D*d := Finset.sum_le_sum hpoint
    _ ≤ (Fintype.card J+1 : ℝ)*D*d := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.erase j).card : ℝ) ≤ Fintype.card J := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset j Finset.univ)
      have hdd : 0 ≤ D*d := mul_nonneg hD.le (le_of_lt hdpos)
      nlinarith only [mul_le_mul_of_nonneg_right hc hdd,hdd]

end SteklovLean.Realization.Finite


