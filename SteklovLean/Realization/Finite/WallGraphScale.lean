module

public import SteklovLean.Realization.Finite.EndGraphScale
public import SteklovLean.Realization.Finite.SheetSecond

@[expose] public section

/-!
# Outer graphs of a stacking as charts of bounded geometry

`wall_graph_jets`: where `|X| < 4` the auxiliary graph of a sheet field has, at distance `r ≥ √(κτ)` from the marks, first
derivatives bounded above and below by constants, and second derivative at most `K/r`. `wall_end_scale`: where `|X| ≥ 4` it
has bounded geometry at the scale `λ(t)`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder StripJacobi BridgeScale InitialError FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- **Hölder bound of the normalized sheet fields** on patches of size `r` at distance at least `r` from the marks. -/
theorem wall_holder {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ → ∀ r : ℝ, 0 < r → r ≤ 1 → κ*τ ≤ r^2 →
      ∀ S : Set Plane, IsOpen S → Convex ℝ S → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → S ⊆ wallRegion v r →
        (∀ x ∈ S, x.1 ≤ 17) →
        MemScaledHolder S 2 (1/2) r (wallField (b/τ) v (fun j => w j/τ)) ∧
        scaledHolderNorm S 2 (1/2) r (wallField (b/τ) v (fun j => w j/τ)) ≤ P*|Real.log τ|^2 := by
  choose Cn hCn hj using fun n => wallField_jets n
  let Q := ∑ n ∈ Finset.range 4, Cn n
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hCn i) (by simp)
  refine ⟨5*(Q*(19*L)*4)+1,by linarith [show 0 ≤ 5*(Q*(19*L)*4) by positivity],?_⟩
  filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (Real.log κ)] with τ ht hl' hlκ
  change 0 < τ at ht
  intro J _ b v w hb hw r hr hr1 hτ S ho hv hd hS high
  let l := |Real.log τ|
  have el : l = -Real.log τ := abs_of_nonpos (by linarith)
  have hl : 1 ≤ l := by rw [el]; linarith
  let u := wallField (b/τ) v (fun j => w j/τ)
  have low (x : Plane) (hx : x ∈ wallRegion v r) : 0 ≤ x.1 := wall_pos.trans hx.1
  have logr : |Real.log r| ≤ l := by
    have h₁ : Real.log (κ*τ) ≤ Real.log (r^2) := Real.log_le_log (by positivity) hτ
    rw [Real.log_mul hκ.ne' ht.ne',Real.log_pow] at h₁
    push_cast at h₁
    rw [abs_of_nonpos (Real.log_nonpos hr.le hr1),el]
    linarith
  have mass (x : Plane) (hx : x ∈ S) : |b/τ| *(1+x.1)+∑ j, |w j/τ| ≤ 19*L*l := by
    have h₁ : |b/τ| ≤ L*l := by
      rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; change _ ≤ L*|Real.log τ| *τ; linarith
    have h₂ : ∑ j, |w j/τ| ≤ L := by
      simp only [abs_div,abs_of_pos ht,← Finset.sum_div]
      exact (div_le_iff₀ ht).mpr hw
    have h₃ := mul_le_mul h₁ (show 1+x.1 ≤ 18 by linarith [high x hx]) (by linarith [low x (hS hx)]) (by positivity)
    have h₄ : L*1 ≤ L*l := mul_le_mul_of_nonneg_left hl hL.le
    linarith
  let N := Q*(19*L*l)*(4*l)
  have N0 : 0 ≤ N := by unfold N; positivity
  have jets (j : ℕ) (hj4 : j ≤ 2+1) (x : Plane) (hx : x ∈ S) :
      r^j*‖iteratedFDerivWithin ℝ j u S x‖ ≤ N := by
    rw [iteratedFDerivWithin_of_isOpen _ ho hx]
    have h₁ := (hj j (b/τ) v (fun j => w j/τ) hr hr1 x (hS hx)).2
    have cQ : Cn j ≤ Q := Finset.single_le_sum (f := Cn) (s := Finset.range 4)
      (fun i _ => (hCn i).le) (Finset.mem_range.mpr (by omega))
    have m0 : 0 ≤ |b/τ| *(1+x.1)+∑ j, |w j/τ| :=
      add_nonneg (mul_nonneg (abs_nonneg _) (by linarith [low x (hS hx)]))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h₂ : Cn j*(|b/τ| *(1+x.1)+∑ j, |w j/τ|) ≤ Q*(19*L*l) :=
      mul_le_mul cQ (mass x hx) m0 hQ.le
    have h₃ : r^j*sharp r j ≤ 4*l := by
      unfold sharp
      rw [mul_div_cancel₀ _ (by positivity)]; linarith
    calc _ ≤ r^j*(Cn j*(|b/τ| *(1+x.1)+∑ j, |w j/τ|)*sharp r j) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = Cn j*(|b/τ| *(1+x.1)+∑ j, |w j/τ|)*(r^j*sharp r j) := by ring
      _ ≤ _ := mul_le_mul h₂ h₃ (by unfold sharp; positivity) (by positivity)
  obtain ⟨hu,hn⟩ := scaled_holder_from_jets_uniform (a := 1/2) hv ho (by norm_num) (by norm_num) hr N0 hd
    (fun x hx => ((hj 0 _ _ _ hr hr1 x (hS hx)).1.of_le (by simp)).contDiffWithinAt) jets
  refine ⟨hu,hn.trans ?_⟩
  have h₁ : (2:ℝ)^((1:ℝ)-1/2) ≤ 2 := by
    calc (2:ℝ)^((1:ℝ)-1/2) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 5*N := mul_le_mul_of_nonneg_right (by push_cast; linarith) N0
    _ = 5*(Q*(19*L)*4)*l^2 := by simp only [N]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **The sheets in the compact part.** -/
theorem wall_graph_jets {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 < K ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ → ∀ r : ℝ, 0 < r → r ≤ r₀ → κ*τ ≤ r^2 →
      ∀ x ∈ upperHalf T₀, upperHalf T₀ ∩ closedBall x r ⊆ wallRegion v r → ‖annulusPosition (4/5) x.1 x.2‖ < 4 →
      let Φ := auxSheet (4/5) (wallField b v w)
      ContDiffAt ℝ 2 Φ x ∧ (∀ y, 1/32*‖y‖ ≤ ‖fderiv ℝ Φ x y‖ ∧ ‖fderiv ℝ Φ x y‖ ≤ 13*‖y‖) ∧
        ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ K/r := by
  obtain ⟨ρ₁,C₁,hρ₁,_,wall⟩ := wall_bound (α := 1/2) (by norm_num) (by norm_num) hL hκ hκ1
  obtain ⟨ρ₂,ε,K,hρ₂,hε,hK,second⟩ := aux_second (α := 1/2) (by norm_num) (by norm_num)
  obtain ⟨P,hP,hold⟩ := wall_holder hL hκ hκ1
  have sκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  refine ⟨min (1/2) (min (ρ₁/2) (ρ₂/4)),K*4,by positivity,by positivity,?_⟩
  filter_upwards [wall,hold,self_mem_nhdsWithin,root_log_sq_small (show 0 < ε*Real.sqrt κ/P by positivity)]
    with τ wall hold ht ⟨sm,_,_⟩
  change 0 < τ at ht
  intro J _ b v w hb hw r hr hr₀ hτ x hx reg px Φ
  have r₁ : r ≤ 1/2 := hr₀.trans (min_le_left _ _)
  have r₂ : 2*r ≤ ρ₁ := by linarith [hr₀.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have r₃ : 4*r ≤ ρ₂ := by linarith [hr₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  obtain ⟨ho,hv,hT,hb',hdi,hxT⟩ := half_ball hr hx
  have hS : interior (upperHalf T₀ ∩ closedBall x r) ⊆ wallRegion v r := interior_subset.trans reg
  -- a smaller half-ball on which `|X| ≤ 4`
  obtain ⟨t,t0,tr,pt⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ ∀ y ∈ closedBall x t, ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4 := by
    have ct : ContinuousAt (fun y : Plane => ‖annulusPosition (4/5) y.1 y.2‖) x := by
      suffices Continuous (fun y : Plane => annulusPosition (4/5) y.1 y.2) from this.norm.continuousAt
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp [annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop
    obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff_ball.mp (ct.eventually_lt_const px)
    refine ⟨min (s/2) r,by positivity,min_le_right _ _,fun y hy => (h y ?_).le⟩
    have := (mem_closedBall.mp hy).trans (min_le_left _ _)
    exact mem_ball.mpr (by linarith)
  have sub : upperHalf T₀ ∩ closedBall x t ⊆ upperHalf T₀ ∩ closedBall x r :=
    inter_subset_inter_right _ (closedBall_subset_closedBall tr)
  obtain ⟨g₁,g₂,_⟩ := wall b v w hb hw r hr r₁ hτ _ (upperHalf T₀ ∩ closedBall x t) ho hv hdi
    (fun y hy z hz => (hdi y hy z hz).trans r₂) hS (sub.trans hT) (sub.trans reg) fun y hy => pt y hy.2
  have mx : x ∈ upperHalf T₀ ∩ closedBall x t := ⟨hx,mem_closedBall_self t0.le⟩
  have smooth : ContDiffAt ℝ 2 Φ x := (g₁ x mx).2.1
  have dΦ := smooth.differentiableAt (by norm_num)
  refine ⟨smooth,fun y => ⟨half_deriv_lower t0 hx dΦ (fun z hz => ?_) y,
    half_deriv_upper t0 hx dΦ (fun z hz => (g₂ z hz x mx).2) y⟩,?_⟩
  · have := (g₂ z hz x mx).1
    linarith
  have hx' : T₀ ≤ x.1 := hx
  have x17 : x.1 ≤ 16 := height_bound_of_norm (wall_pos.trans hx') px.le
  obtain ⟨hu,hn⟩ := hold b v w hb hw r hr (by linarith) hτ _ ho hv hdi hS fun y hy => by
    have h₁ : |y.1-x.1| ≤ r := (le_max_left _ _).trans (mem_closedBall.mp (interior_subset hy).2)
    linarith [(abs_le.mp h₁).2]
  have l4 : annulusRadius (4/5) x.1 ≤ 4 := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) px.le
    rw [position_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have l1 : 1/2 ≤ annulusRadius (4/5) x.1 :=
    le_trans (by norm_num) (annulusRadius_ge_boundary_radius (by norm_num) (by norm_num) hx')
  have ef : wallField b v w = τ • wallField (b/τ) v (fun j => w j/τ) := by
    funext x
    simp only [wallField,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun j _ => by field_simp
  have small : |τ| *(P*|Real.log τ|^2) ≤ ε*r := by
    rw [abs_of_pos ht]
    have h₁ : Real.sqrt κ*Real.sqrt τ ≤ r := by
      rw [← Real.sqrt_mul hκ.le]
      exact Real.sqrt_le_iff.mpr ⟨hr.le,hτ⟩
    rw [le_div_iff₀ (by linarith)] at sm
    calc τ*(P*|Real.log τ|^2) = Real.sqrt τ*(Real.sqrt τ*|Real.log τ|^2*P) := by
          have h := Real.mul_self_sqrt ht.le
          linear_combination (-(P*|Real.log τ|^2))*h
      _ ≤ Real.sqrt τ*(ε*Real.sqrt κ) := mul_le_mul_of_nonneg_left sm (Real.sqrt_nonneg _)
      _ = ε*(Real.sqrt κ*Real.sqrt τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hε.le
  have smooth' : ContDiffAt ℝ 2 (auxSheet (4/5) (τ • wallField (b/τ) v (fun j => w j/τ))) x := by rw [← ef]; exact smooth
  have two := second (by norm_num) (by norm_num) hx' l1 ho hv (hb'.trans (ball_subset_ball (by linarith))) (hT hxT) hdi
    (by linarith) hu hn ((wallField_solution _ v _ hr (by linarith) (reg hxT)).1.of_le (by simp)) small smooth'
  rw [← ef] at two
  refine two.trans ?_
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l4 hK.le) hr.le

/-- **The sheets on the ends.** -/
theorem wall_end_scale : ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 0 < L → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ)
      (v w : J → ℝ), |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ → ∀ x : Plane, T₀+1 ≤ x.1 →
      4 ≤ ‖annulusPosition (4/5) x.1 x.2‖ →
      chartScale (auxSheet (4/5) (wallField b v w)) x (annulusRadius (4/5) x.1) C := by
  obtain ⟨η,C,hη,hC,graph⟩ := end_graph_scale
  refine ⟨C,hC,?_⟩
  intro L hL
  choose Cn hCn hj using fun n => wallField_jets n
  let Q := ∑ n ∈ Finset.range 3, Cn n
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hCn i) (by simp)
  filter_upwards [root_log_sq_small (show 0 < η/(48*(Q*L)) by positivity),self_mem_nhdsWithin] with τ ⟨sm,hl,t1⟩ ht
  change 0 < τ at ht
  intro J _ b v w hb hw x hx px
  let l := |Real.log τ|
  change 1 ≤ l at hl
  have x0 : 0 ≤ x.1 := by linarith [wall_pos]
  have mem : x ∈ wallRegion v 1 := ⟨by linarith,fun j => by
    have : 0 ≤ angleChord ((-v j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
    linarith⟩
  have n0 := stack_neck
  have ch : 1+x.1 ≤ 8*annulusRadius (4/5) x.1 := by
    have h₁ := Real.add_one_le_exp x.1
    have h₂ := Real.exp_pos (-x.1)
    have h₃ : 1+x.1 ≤ 2*Real.cosh x.1 := by rw [Real.cosh_eq]; linarith
    have h₄ := mul_le_mul_of_nonneg_right n0 (Real.cosh_pos x.1).le
    unfold annulusRadius
    linarith
  have tl : τ*l ≤ η/(48*(Q*L)) := by
    refine le_trans ?_ sm
    have h₁ : l ≤ l^2 := le_self_pow₀ hl (by norm_num)
    have h₂ : τ ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left ht.le t1.le)
    exact mul_le_mul h₂ h₁ (by linarith) (Real.sqrt_nonneg _)
  refine graph (by norm_num) (by norm_num) (by linarith)
    (le_trans (by norm_num) (annulusRadius_ge_boundary_radius (by norm_num) (by norm_num) (by linarith))) px
    ((hj 0 b v w one_pos le_rfl x mem).1.of_le (by simp)) fun i hi => ?_
  have h := (hj i b v w one_pos le_rfl x mem).2
  have e : sharp 1 i = 3 := by simp [sharp]
  rw [e] at h
  have cQ : Cn i ≤ Q := Finset.single_le_sum (f := Cn) (s := Finset.range 3)
    (fun i _ => (hCn i).le) (Finset.mem_range.mpr (by omega))
  have t0 : 0 ≤ τ*l := by positivity
  have mass : |b| *(1+x.1)+∑ j, |w j| ≤ 2*L*(τ*l)*(1+x.1) := by
    have h₁ : |b| *(1+x.1) ≤ L*(τ*l)*(1+x.1) := mul_le_mul_of_nonneg_right hb (by linarith)
    have h₂ : L*τ ≤ L*(τ*l)*(1+x.1) := by
      have : τ ≤ τ*l := le_mul_of_one_le_right ht.le hl
      calc L*τ ≤ L*(τ*l) := mul_le_mul_of_nonneg_left this hL.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have m0 : 0 ≤ |b| *(1+x.1)+∑ j, |w j| := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [le_div_iff₀ (by positivity)] at tl
  calc _ ≤ Cn i*(|b| *(1+x.1)+∑ j, |w j|)*3 := h
    _ ≤ Q*(2*L*(τ*l)*(1+x.1))*3 := mul_le_mul_of_nonneg_right (mul_le_mul cQ mass m0 hQ.le) (by norm_num)
    _ ≤ Q*(2*L*(τ*l)*(8*annulusRadius (4/5) x.1))*3 := by gcongr
    _ = τ*l*(48*(Q*L))*annulusRadius (4/5) x.1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right tl (by linarith)

end SteklovLean.Realization.Finite.StackOuter
