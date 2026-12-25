module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import SteklovLean.Realization.Finite.AnnulusGraphUpperSource
public import SteklovLean.Realization.Finite.ArticleSheetNearCentre
public import SteklovLean.Realization.Finite.FieldChordJets
public import SteklovLean.Realization.Finite.FieldPatch
public import SteklovLean.Realization.Finite.UpperStripHolder

@[expose] public section

/-!
# The field of a doubling and the source on the end regions

On `t ≥ T+2` the field grows at most like `(1+t)/d`. `doubling_end_estimate` bounds the weighted normalized
curvature of the sheets in unit patches of `(t,θ)`, for every weight `e^{δt}` with `δ < 1`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError FieldChord ScaledHolder
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- Derivatives of the field above the poles. -/
theorem end_field_jets (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) →
      ∀ x : Plane, realizationCriticalHeight d+3/2 ≤ x.1 →
        ContDiffAt ℝ ∞ (StripJacobi.translated d A) x ∧
        ‖iteratedFDeriv ℝ n (StripJacobi.translated d A) x‖ ≤ M/d*(1+x.1) := by
  obtain ⟨M,hM,up⟩ := UpperStrip.uniform (I := U) (J := V) n hL
  obtain ⟨C,hC,mid⟩ := region_jets (I := U) (J := V) n
  let q := |Real.log (1/2)|
  have q0 : 0 ≤ q := abs_nonneg _
  refine ⟨M+2^n*(C*L*(1+q)),by positivity,?_⟩
  filter_upwards [up,mid,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d up mid hd hd1
  change 0 < d at hd
  intro A hp hm top x hx
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have a0 := Real.artanh_nonneg hc.1.le
  have hT : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  have x0 : 0 ≤ x.1 := by linarith
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  rcases le_total x.1 (realizationCriticalHeight d+3) with h | h
  · have reg : x ∈ chordRegion A (1/2) := by
      have hx' : Real.artanh (realizationCriticalParameter d) ≤ x.1 := by linarith
      refine ⟨hx',h,fun e => ?_⟩
      rw [cylinderPoint_eq hx']
      have h₁ : |x.1-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e)
          (⟨x.1,hx'⟩,(x.2 : AddCircle (2*Real.pi))) := le_add_of_nonneg_right (norm_nonneg _)
      linarith [(abs_le.mp h₁).2,top e]
    obtain ⟨_,s,b⟩ := mid A hp (1/2) (by norm_num) (by norm_num) x reg
    refine ⟨s,?_⟩
    have b₁ : C*mass A*(d⁻¹+q) ≤ C*L*(1+q)*d⁻¹ := by
      have h₁ : d⁻¹+q ≤ (1+q)*d⁻¹ := by linarith [le_mul_of_one_le_right q0 di]
      calc _ ≤ C*L*((1+q)*d⁻¹) := mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le) h₁ (by positivity)
            (by positivity)
        _ = _ := by ring
    have b₂ := mul_le_mul_of_nonneg_left (b.trans b₁) (by positivity : (0:ℝ) ≤ 2^n)
    have e : (2:ℝ)^n*((1/2)^n*‖iteratedFDeriv ℝ n (StripJacobi.translated d A) x‖) =
        ‖iteratedFDeriv ℝ n (StripJacobi.translated d A) x‖ := by
      rw [← mul_assoc,← mul_pow]
      norm_num
    rw [e] at b₂
    have p : 0 ≤ 2^n*(C*L*(1+q))*d⁻¹ := by positivity
    calc _ ≤ 2^n*(C*L*(1+q))*d⁻¹ := b₂.trans_eq (by ring)
      _ ≤ 2^n*(C*L*(1+q))*d⁻¹*(1+x.1) := le_mul_of_one_le_right p (by linarith)
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        have : 0 ≤ M*d⁻¹*(1+x.1) := by positivity
        linarith
  · have hm' : |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧ (∑ i, |A.fullWeight i|) ≤ L := by
      have h₁ : 0 ≤ ∑ j, |A.boundaryWeight j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h₂ : 0 ≤ ∑ i, |A.fullWeight i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      unfold mass at hm
      exact ⟨by linarith [abs_nonneg A.background],by linarith [abs_nonneg A.background],
        by linarith [abs_nonneg A.background]⟩
    obtain ⟨_,s,b⟩ := up A hp hm'.1 hm'.2.1 hm'.2.2 x.1 x.2 h x (mem_ball_self one_pos)
    refine ⟨s,b.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hd.le) (by linarith))⟩
    linarith [show 0 ≤ 2^n*(C*L*(1+q)) by positivity]

/-- **The weighted source on the ends of a doubling**, in unit patches of `(t,θ)`. -/
theorem doubling_end_estimate {δ α L : ℝ} (hδ : δ < 1) (ha : 0 < α) (ha1 : α < 1) (hL : 0 < L) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) → ∀ a : ℝ, |a| *d⁻¹ ≤ ε →
      let f := a • StripJacobi.translated d A
      (∀ x : Plane, realizationCriticalHeight d+3/2 ≤ x.1 →
        a*normalizedFiniteDoublingField d A (cylinderPoint (Real.artanh c) x) = f x) ∧
      ∀ x : Plane, realizationCriticalHeight d+2 ≤ x.1 → ContDiffAt ℝ 2 f x ∧ (ContDiffAt ℝ 2 (auxSheet c f) x ∧
        0 < detJet (jet (referenceNormal c f x.1 x.2) (auxSheet c f) x.1 x.2 1) ∧
        0 < inner ℝ (oriented (jet (referenceNormal c f x.1 x.2) (auxSheet c f) x.1 x.2 1))
          (referenceNormal c f x.1 x.2)) ∧
        |weightedAux δ c f x| ≤ C*(a*d⁻¹)^2 ∧
        ∀ y : Plane, realizationCriticalHeight d+2 ≤ y.1 → dist x y ≤ 1 →
          |weightedAux δ c f x-weightedAux δ c f y| ≤ C*(a*d⁻¹)^2*dist x y^α := by
  classical
  choose M hM jets using fun n => end_field_jets (U := U) (V := V) n hL
  let I := Finset.range 4
  let K := 1+∑ j ∈ I, M j
  have K0 : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hM j).le)
  let D := (((2:ℕ):ℝ)+1+2^(1-α))*(2*K)
  have D0 : 0 < D := by unfold D; positivity
  obtain ⟨ε,C,hε,hC,aux⟩ := polynomial_aux_end 1 hδ ha ha1
  refine ⟨min (ε/(4*D)) (1/(16*K)),4*C*D^2+1,by positivity,by positivity,?_⟩
  filter_upwards [(Filter.eventually_all_finset I).mpr fun j _ => jets j,far_radius.choose_spec.2,
    StripJacobi.translated_closed (I := U) (J := V),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d jets far hJ hd hd1
  change 0 < d at hd
  intro c A hp hm top a hs f
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  obtain ⟨_,hT,rad⟩ := far
  change Real.artanh c ≤ _ at hT
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.1.le
  let u := StripJacobi.translated d A
  have smooth (x : Plane) (hx : realizationCriticalHeight d+3/2 ≤ x.1) : ContDiffAt ℝ ∞ u x :=
    (jets 0 (by decide) A hp hm top x hx).1
  have bound (j : ℕ) (hj : j ∈ I) (x : Plane) (hx : realizationCriticalHeight d+3/2 ≤ x.1) :
      ‖iteratedFDeriv ℝ j u x‖ ≤ K/d*(1+x.1) := by
    refine (jets j hj A hp hm top x hx).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hd.le) (by linarith))
    exact (Finset.single_le_sum (s := I) (fun i _ => (hM i).le) hj).trans (le_add_of_nonneg_left zero_le_one)
  have posn (x : Plane) (hx : realizationCriticalHeight d ≤ x.1) : 4 ≤ ‖annulusPosition c x.1 x.2‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h : 4 ≤ annulusRadius c x.1 := rad x.1 hx
    rw [position_norm_sq]
    nlinarith [sq_nonneg (annulusHeight c x.1)]
  refine ⟨fun x hx => ?_,fun x hx => ?_⟩
  · have hx' : Real.artanh c < x.1 := by linarith
    have e : u x = normalizedFiniteDoublingField d A (cylinderPoint (Real.artanh c) x) := by
      have eT : realizationCriticalHeight d+((-realizationCriticalHeight d,(0:ℝ))+x).1 = x.1 := by simp
      change WholeStrip.extension d A _ = _
      rw [WholeStrip.overlap hd hd1 A hp _ (by rw [eT]; exact hx'),
        finiteDoublingNormalizedFieldChartLift,WholeStrip.target _ (by rw [eT]; exact hx'.le),
        cylinderPoint_eq hx'.le]
      congr 2
      · exact Subtype.ext eT
      · simp
    change a*_ = a*u x
    rw [e]
  · -- the patch at the point
    let S : Set Plane := ball x 1 ∩ {y | realizationCriticalHeight d+3/2 < y.1}
    let E : Set Plane := closedBall x 1 ∩ {y | realizationCriticalHeight d+2 ≤ y.1}
    have hS : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
    have cS : Convex ℝ S := (convex_ball x 1).inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _)
    have xS : x ∈ S := ⟨mem_ball_self one_pos,by change _ < x.1; linarith⟩
    have sub : E ⊆ closure S := by
      intro y hy
      have hy₁ : dist y x ≤ 1 := mem_closedBall.mp hy.1
      have hy₂ : realizationCriticalHeight d+2 ≤ y.1 := hy.2
      have seg : openSegment ℝ x y ⊆ S := by
        intro z hz
        constructor
        · exact (convex_closedBall x (1:ℝ)).openSegment_interior_closure_subset_interior
            (by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos)
            (subset_closure hy.1) hz |> fun h => by rwa [interior_closedBall _ one_ne_zero] at h
        · have cv : Convex ℝ {y : Plane | realizationCriticalHeight d+3/2 < y.1} :=
            convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _
          exact cv.openSegment_subset (show _ < x.1 by linarith) (show _ < y.1 by linarith) hz
      exact closure_mono seg (by rw [closure_openSegment]; exact right_mem_segment ℝ x y)
    have x0 : 0 ≤ x.1 := by linarith
    have ht {y : Plane} (hy : y ∈ closedBall x 1) : |y.1-x.1| ≤ 1 :=
      (le_max_left _ _).trans (mem_closedBall.mp hy)
    obtain ⟨m₁,m₂⟩ := scaled_holder_from_jets_uniform (k := 2) (u := u) cS hS ha ha1 one_pos
      (show 0 ≤ 2*K/d*(1+x.1) by positivity)
      (fun y hy z hz => by
        linarith [mem_ball.mp hy.1,mem_ball.mp hz.1,dist_triangle_right y z x])
      (fun y hy => ((smooth y (le_of_lt hy.2)).of_le (by simp)).contDiffWithinAt)
      (fun j hj y hy => by
        rw [iteratedFDerivWithin_of_isOpen _ hS hy,one_pow,one_mul]
        refine (bound j (Finset.mem_range.mpr (by omega)) y (le_of_lt hy.2)).trans ?_
        have h₁ := (abs_le.mp (ht (ball_subset_closedBall hy.1))).2
        calc K/d*(1+y.1) ≤ K/d*(2*(1+x.1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring)
    have small₁ : |a| *(D/d) ≤ ε*neckScale c := by
      have h₁ := mul_le_mul_of_nonneg_right (hs.trans (min_le_left _ _)) D0.le
      have h₂ : ε/(4*D)*D = ε*(1/4) := by field_simp
      rw [h₂] at h₁
      have h₃ := mul_le_mul_of_nonneg_left hn hε.le
      calc |a| *(D/d) = |a| *d⁻¹*D := by ring
        _ ≤ _ := h₁.trans h₃
    have hr (t : ℝ) (h : Real.artanh c ≤ t) : 1/2 ≤ annulusRadius c t :=
      (realizationCriticalParameter_ge_half hd1.le).trans (annulusRadius_ge_boundary_radius hc.1 hc.2 h)
    obtain ⟨g₁,g₂,g₃⟩ := aux (S := S) (T := E) (t := x.1) (θ := x.2) (A := D/d) (a := a) (u := u) hc.1 hc.2
      (by linarith) (hr _ (by linarith)) hS cS inter_subset_left sub m₁
      (m₂.trans_eq (by unfold D; ring)) (fun y hy => by
        have hy₂ : realizationCriticalHeight d+2 ≤ y.1 := hy.2
        have sm := smooth y (by linarith)
        exact ⟨⟨sm.of_le (by simp),hr _ (by linarith),ht hy.1,hJ A hp _ _ (by linarith) sm⟩,
          posn y (by linarith)⟩) (by positivity) small₁
    obtain ⟨p₁,p₂⟩ := patch_values g₂ g₃
    have xE : x ∈ E := ⟨mem_closedBall_self zero_le_one,hx⟩
    have val : C*(a*(D/d))^2/neckScale c ≤ (4*C*D^2+1)*(a*d⁻¹)^2 := by
      rw [div_le_iff₀ (by linarith)]
      have h₁ : 0 ≤ (4*C*D^2+1)*(a*d⁻¹)^2 := by positivity
      have h₂ := mul_le_mul_of_nonneg_left hn h₁
      have h₃ : (a*(D/d))^2 = D^2*(a*d⁻¹)^2 := by ring
      rw [h₃]
      have h₄ : 0 ≤ (a*d⁻¹)^2 := sq_nonneg _
      linarith
    have sm : ContDiffAt ℝ 2 f x := ((smooth x (by linarith)).of_le (by simp)).const_smul a
    refine ⟨sm,flat_orientation hc.1 hc.2 sm ?_ (g₁ x xE).2,(p₁ x xE).trans val,fun y hy hxy => ?_⟩
    · have b₀ := bound 0 (by decide) x (by linarith)
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at b₀
      have ch : (1+x.1)/2 ≤ Real.cosh x.1 := by
        have := cosh_square_lower x0
        nlinarith [sq_nonneg (x.1-1/2)]
      have n0 := neckScale_pos hc.1 hc.2
      have cu : curvature c x.1 ≤ 8/(1+x.1) := by
        unfold curvature annulusRadius
        rw [div_le_div_iff₀ (by have := Real.cosh_pos x.1; positivity) (by linarith)]
        have h₁ : 1 ≤ Real.cosh x.1 := Real.one_le_cosh _
        have h₂ : Real.cosh x.1 ≤ Real.cosh x.1^2 := by nlinarith
        have h₃ : 1+x.1 ≤ 8*neckScale c*Real.cosh x.1^2 := by
          have h₄ := mul_le_mul_of_nonneg_right hn (sq_nonneg (Real.cosh x.1))
          linarith
        have h₅ := mul_le_mul_of_nonneg_left h₃ n0.le
        linarith
      have cu0 : 0 ≤ curvature c x.1 := by unfold curvature; positivity
      change |a*u x*curvature c x.1| ≤ 1/2
      rw [abs_mul,abs_mul,abs_of_nonneg cu0]
      have x1 : 0 < 1+x.1 := by linarith
      have h₁ := mul_le_mul_of_nonneg_right (hs.trans (min_le_right _ _)) (by positivity : 0 ≤ 8*K)
      calc |a| *|u x| *curvature c x.1 ≤ |a| *(K/d*(1+x.1))*(8/(1+x.1)) := by gcongr
        _ = |a| *d⁻¹*(8*K) := by field_simp
        _ ≤ 1/(16*K)*(8*K) := h₁
        _ = 1/2 := by field_simp; norm_num
    · have h := p₂ x xE y ⟨mem_closedBall'.mpr hxy,hy⟩
      rw [div_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right val (Real.rpow_nonneg dist_nonneg α))

end SteklovLean.Realization.Finite.StackOuter
