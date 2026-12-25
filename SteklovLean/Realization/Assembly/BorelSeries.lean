module

public import Mathlib
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Borel's theorem with a parameter

For smooth functions `c_k` with compact support there is a smooth function `E(t,s)` on the plane with `∂_t^k E(0,s) = c_k(s)` for all `k`.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ

/-- The derivatives after an affine map. -/
theorem affine_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : F → G} (hf : ContDiff ℝ ∞ f) (T : E →L[ℝ] F) (x : F) (i : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ i (fun y => f (x+T y)) y‖ ≤ ‖iteratedFDeriv ℝ i f (x+T y)‖*‖T‖^i := by
  have hg : ContDiff ℝ ∞ fun z => f (x+z) := hf.comp (contDiff_const.add contDiff_id)
  have e := T.iteratedFDeriv_comp_right (f := fun z => f (x+z)) hg y (i := i) (by exact_mod_cast le_top)
  have e' : iteratedFDeriv ℝ i (fun z => f (x+z)) (T y) = iteratedFDeriv ℝ i f (x+T y) := by
    rw [iteratedFDeriv_comp_add_left]
  change ‖iteratedFDeriv ℝ i ((fun z => f (x+z)) ∘ T) y‖ ≤ _
  rw [e,← e']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- **The terms of the series.** -/
theorem borel_term (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (cs : HasCompactSupport c) (j : ℕ) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ᶠ t in 𝓝 0, g t = t^j/j.factorial) ∧ ∀ i < j, ∀ y : Plane, ‖iteratedFDeriv ℝ i (fun y : Plane => c y.2*g y.1) y‖ ≤ (1/2)^j := by
  let χ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let F : Plane → ℝ := fun y => c y.2*(y.1^j/j.factorial*χ y.1)
  have sF : ContDiff ℝ ∞ F := (hc.comp contDiff_snd).mul (((contDiff_fst.pow j).div_const _).mul (χ.contDiff.comp contDiff_fst))
  have cF : HasCompactSupport F := by
    refine HasCompactSupport.intro (χ.hasCompactSupport.isCompact.prod cs.isCompact) fun y hy => ?_
    rw [mem_prod,not_and_or] at hy
    rcases hy with h | h
    · simp only [F]; rw [image_eq_zero_of_notMem_tsupport h]; ring
    · simp only [F]; rw [image_eq_zero_of_notMem_tsupport h]; ring
  have bd (i : ℕ) : ∃ C, ∀ y, ‖iteratedFDeriv ℝ i F y‖ ≤ C :=
    (cF.iteratedFDeriv i).exists_bound_of_continuous (sF.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using bd
  let B := ∑ i ∈ Finset.range (j+1),|C i|
  have B0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let l := 1+2^j*B
  have l1 : 1 ≤ l := by simp only [l]; linarith [(by positivity : 0 ≤ 2^j*B)]
  have l0 : 0 < l := by linarith
  let g : ℝ → ℝ := fun t => t^j/j.factorial*χ (l*t)
  refine ⟨g,((contDiff_id.pow j).div_const _).mul (χ.contDiff.comp (contDiff_const.mul contDiff_id)),?_,fun i hi y => ?_⟩
  · filter_upwards [ball_mem_nhds (0:ℝ) (by positivity : 0 < 1/l)] with t ht
    have : l*t ∈ closedBall (0:ℝ) χ.rIn := by
      rw [mem_ball_zero_iff,Real.norm_eq_abs,lt_div_iff₀ l0] at ht
      rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_mul,abs_of_pos l0]
      change _ ≤ (1:ℝ)
      linarith
    simp only [g]
    rw [χ.one_of_mem_closedBall this,mul_one]
  · let T : Plane →L[ℝ] Plane := (l • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have nT : ‖T‖ ≤ l := by
      refine T.opNorm_le_bound l0.le fun z => max_le ?_ ?_
      · change ‖l*z.1‖ ≤ _
        rw [norm_mul,Real.norm_of_nonneg l0.le]
        gcongr; exact norm_fst_le z
      · change ‖z.2‖ ≤ _
        have := norm_snd_le z
        nlinarith [norm_nonneg z]
    have e : (fun y : Plane => c y.2*g y.1) = fun y => (l^j)⁻¹ • F (0+T y) := by
      funext y
      have : T y = (l*y.1,y.2) := rfl
      simp only [zero_add,this,F,g,smul_eq_mul,mul_pow]
      field_simp
    have s : ContDiff ℝ ∞ fun y => F (0+T y) := sF.comp (contDiff_const.add T.contDiff)
    rw [e,iteratedFDeriv_const_smul_apply' (s.contDiffAt.of_le (by exact_mod_cast le_top)),norm_smul,Real.norm_of_nonneg (by positivity)]
    have b := affine_bound sF T 0 i y
    have Ci : ‖iteratedFDeriv ℝ i F (0+T y)‖ ≤ B := (hC i _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))))
    have li : l^i*l ≤ l^j := by rw [← pow_succ]; exact pow_le_pow_right₀ l1 hi
    have k₁ : ‖iteratedFDeriv ℝ i (fun y => F (0+T y)) y‖ ≤ B*l^i := b.trans (by gcongr)
    rw [inv_mul_le_iff₀ (by positivity)]
    have two : (2:ℝ)^j*(1/2)^j = 1 := by rw [← mul_pow]; norm_num
    have k₂ : B ≤ l*(1/2)^j := by
      simp only [l]
      have : (1+2^j*B)*(1/2)^j = (1/2)^j+B*(2^j*(1/2)^j) := by ring
      rw [this,two]
      linarith [(by positivity : (0:ℝ) ≤ (1/2)^j)]
    calc _ ≤ B*l^i := k₁
      _ ≤ l*(1/2)^j*l^i := by gcongr
      _ = l^i*l*(1/2)^j := by ring
      _ ≤ _ := by gcongr

theorem iteratedDeriv_monomial (k j : ℕ) : iteratedDeriv k (fun t : ℝ => t^j/j.factorial) 0 = if j = k then 1 else 0 := by
  have : (fun t : ℝ => t^j/j.factorial) = fun t => (j.factorial:ℝ)⁻¹*t^j := by funext t; ring
  rw [this,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  split_ifs with h h' h'
  · field_simp
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · simp

/-- **Borel's theorem with a parameter.** -/
theorem borel_series (c : ℕ → ℝ → ℝ) (hc : ∀ k, ContDiff ℝ ∞ (c k)) (cs : ∀ k, HasCompactSupport (c k)) :
    ∃ E : Plane → ℝ, ContDiff ℝ ∞ E ∧ ∀ k s, iteratedDeriv k (fun t => E (t,s)) 0 = c k s := by
  choose g sg eg bg using fun j => borel_term (c j) (hc j) (cs j) j
  let f (j : ℕ) (y : Plane) : ℝ := c j y.2*g j y.1
  have sf (j : ℕ) : ContDiff ℝ ∞ (f j) := ((hc j).comp contDiff_snd).mul ((sg j).comp contDiff_fst)
  have sum : Summable fun j : ℕ => (1/2:ℝ)^j := summable_geometric_two
  have val (y : Plane) : Summable fun j => f j y := by
    refine Summable.of_norm_bounded_eventually_nat sum ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have := bg j 0 hj y
    rwa [norm_iteratedFDeriv_zero] at this
  refine ⟨fun y => ∑' j,f j y,?_,fun k s => ?_⟩
  · refine contDiff_tsum_of_eventually (v := fun _ j => (1/2:ℝ)^j) sf (fun _ _ => sum) fun i _ => ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop i] with j hj y using bg j i hj y
  · -- the terms on the line
    let h (j : ℕ) (t : ℝ) : ℝ := f j (t,s)
    have sh (j : ℕ) : ContDiff ℝ ∞ (h j) := (sf j).comp (contDiff_id.prodMk contDiff_const)
    have dh (j : ℕ) : iteratedDeriv k (h j) 0 = if j = k then c k s else 0 := by
      have ev : h j =ᶠ[𝓝 0] fun t => c j s*(t^j/j.factorial) := by
        filter_upwards [eg j] with t ht
        simp only [h,f,ht]
      rw [ev.iteratedDeriv_eq,iteratedDeriv_const_mul_field,iteratedDeriv_monomial]
      split_ifs with q
      · rw [q,mul_one]
      · ring
    have bh (j i : ℕ) (hj : i < j) (t : ℝ) : ‖iteratedFDeriv ℝ i (h j) t‖ ≤ (1/2)^j := by
      have a := affine_bound (sf j) (ContinuousLinearMap.inl ℝ ℝ ℝ) (0,s) i t
      have e : (fun t => f j ((0,s)+ContinuousLinearMap.inl ℝ ℝ ℝ t)) = h j := by funext t; simp [h]
      rw [e] at a
      refine a.trans ?_
      have n : ‖ContinuousLinearMap.inl ℝ ℝ ℝ‖^i ≤ 1 := pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ ℝ ℝ)
      calc _ ≤ (1/2:ℝ)^j*1 := by gcongr; exact bg j i hj _
        _ = _ := mul_one _
    let tail (t : ℝ) : ℝ := ∑' j,h (j+(k+1)) t
    have split : (fun t => ∑' j,f j (t,s)) = fun t => (∑ j ∈ Finset.range (k+1),h j t)+tail t := by
      funext t
      exact ((val (t,s)).sum_add_tsum_nat_add (k+1)).symm
    have sum' : Summable fun j : ℕ => (1/2:ℝ)^(j+(k+1)) := (summable_nat_add_iff (k+1)).mpr sum
    have st : ContDiff ℝ k tail := by
      refine contDiff_tsum (N := (k:ℕ∞)) (v := fun _ j => (1/2:ℝ)^(j+(k+1))) (fun j => (sh _).of_le (by exact_mod_cast le_top)) (fun _ _ => sum')
        fun i j t hi => bh _ i (by have : i ≤ k := by exact_mod_cast hi
                                   omega) t
    have dt : iteratedDeriv k tail 0 = 0 := by
      have e := iteratedFDeriv_tsum_apply (N := (k:ℕ∞)) (v := fun _ j => (1/2:ℝ)^(j+(k+1))) (f := fun j => h (j+(k+1)))
        (fun j => (sh _).of_le (by exact_mod_cast le_top)) (fun _ _ => sum')
        (fun i j t hi => bh _ i (by have : i ≤ k := by exact_mod_cast hi
                                    omega) t) (k := k) le_rfl 0
      rw [iteratedDeriv_eq_iteratedFDeriv]
      change (iteratedFDeriv ℝ k (fun t => ∑' j,h (j+(k+1)) t) 0) _ = 0
      rw [e]
      have z (j : ℕ) : iteratedFDeriv ℝ k (h (j+(k+1))) 0 = 0 := by
        have := dh (j+(k+1))
        rw [ite_eq_right (by omega)] at this
        rw [← norm_eq_zero,norm_iteratedFDeriv_eq_norm_iteratedDeriv,this,norm_zero]
      simp [z]
    rw [split]
    have sfin : ContDiff ℝ k fun t => ∑ j ∈ Finset.range (k+1),h j t := ContDiff.sum fun j _ => (sh j).of_le (by exact_mod_cast le_top)
    rw [iteratedDeriv_fun_add sfin.contDiffAt st.contDiffAt,dt,add_zero,
      iteratedDeriv_fun_sum fun j _ => ((sh j).of_le (by exact_mod_cast le_top)).contDiffAt]
    simp [dh]

end SteklovLean.Realization.Assembly
