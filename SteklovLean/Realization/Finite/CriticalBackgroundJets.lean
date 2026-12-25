module

public import SteklovLean.Realization.Finite.CriticalBackgroundForce

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every ACTUAL derivative of an affine factor, including zero/first order.
This is a derivative theorem, not a proposed jet definition. -/
theorem affine_iteratedDeriv_eq (m : ℕ) (A B x : ℝ) :
    iteratedDeriv m (fun u : ℝ => A+B*u) x =
      if m = 0 then A+B*x else if m = 1 then B else 0 := by
  cases m with
  | zero => simp
  | succ n =>
    have he : deriv (fun u : ℝ => A+B*u) = (fun _ => B) := by
      funext u
      convert! (((hasDerivAt_id u).const_mul B).const_add A).deriv using 1 <;> simp
    rw [iteratedDeriv_succ',he,iteratedDeriv_const]
    by_cases hn : n = 0
    · subst n; simp
    · simp [hn]

/-- A common bound for EVERY genuine affine derivative, without restrictions
on the order. Vanishing of higher derivatives is proved above. -/
theorem affine_iteratedDeriv_bound (m : ℕ) (A B x : ℝ) :
    |iteratedDeriv m (fun u : ℝ => A+B*u) x| ≤ |A+B*x|+|B| := by
  rw [affine_iteratedDeriv_eq]
  split_ifs <;> (try rw [abs_zero]) <;> linarith [abs_nonneg (A+B*x),abs_nonneg B]

/-- Every ACTUAL derivative of 1-w^2 at original critical moving heights
has the exact uniform d^20 rate, via the genuine sech-squared jets. -/
theorem one_sub_radialW_sq_critical_allOrders_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d M x : ℝ, 0 < d → |x| ≤ M →
      |iteratedDeriv m (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) x| ≤
        C*Real.exp (2*M)*d^(20 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := radialSech_sq_iteratedDeriv_exp_bound m
  refine ⟨C,hC,?_⟩
  intro d M x hd hx
  have he : (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) =
      (fun u : ℝ => radialSech (realizationCriticalHeight d+u)^2) := by
    funext u
    linarith [radialSech_sq_add_radialW_sq (realizationCriticalHeight d+u)]
  rw [he]
  have hs := congrFun (iteratedDeriv_comp_const_add m (fun t : ℝ => radialSech t^2)
    (realizationCriticalHeight d)) x
  rw [hs]
  exact (hbound _).trans (by
    have hh := mul_le_mul_of_nonneg_left (realizationCriticalHeight_exp_uniform hd hx) hC.le
    simpa only [mul_assoc] using hh)

/-- ALL genuine affine-factor jets share an explicit critical bound. -/
theorem criticalBackgroundAffineJet_bound (k : ℕ) {d M x : ℝ}
    (hd : 0 < d) (hh : d ≤ (1/2 : ℝ)) (hL : 1 ≤ Real.log (1/d)) (hx : |x| ≤ M) :
    |iteratedDeriv k (fun u : ℝ => 2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u)) x| ≤
      2/d+10*Real.log (1/d)+M+1 := by
  have hp := realizationCriticalParameter_ge_half hh
  have hlt := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hc : |2*realizationCriticalParameter d| ≤ 2 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*realizationCriticalParameter d)]
    linarith
  have hcd : |2*realizationCriticalParameter d/d| ≤ 2/d := by
    rw [abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right hc hd.le
  have hxx := abs_add_le (10*Real.log (1/d)) x
  rw [abs_of_nonneg (by linarith : 0 ≤ 10*Real.log (1/d))] at hxx
  have hcoef : |2*realizationCriticalParameter d/d-(10*Real.log (1/d)+x)| ≤
      2/d+10*Real.log (1/d)+M := by
    have hsub := abs_sub (2*realizationCriticalParameter d/d) (10*Real.log (1/d)+x)
    linarith
  have he : (fun u : ℝ => 2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u)) =
      (fun u : ℝ => (2*realizationCriticalParameter d/d-10*Real.log (1/d))+(-1)*u) := by
    funext u; ring
  rw [he]
  have hb := affine_iteratedDeriv_bound k (2*realizationCriticalParameter d/d-10*Real.log (1/d)) (-1) x
  have heq : (2*realizationCriticalParameter d/d-10*Real.log (1/d))+(-1)*x =
      2*realizationCriticalParameter d/d-(10*Real.log (1/d)+x) := by ring
  rw [heq] at hb
  simp only [abs_neg,abs_one] at hb
  linarith

/-- EVERY actual offset derivative of the ORIGINAL normalized background
force error has the PRECISE source O(d log(1/d)) rate, uniformly on every
bounded offset interval. All order-dependent constants are DERIVED. -/
theorem upsilon_critical_normalized_derivative_allOrders_source_rate (m : ℕ)
    {M : ℝ} (hM : 0 ≤ M) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x : ℝ, |x| ≤ M →
        |iteratedDeriv m (fun u : ℝ => deriv (fun z : ℝ => upsilon (realizationCriticalParameter d)
          (realizationCriticalHeight d+z)) u/d+1) x| ≤ A*d*Real.log (1/d) := by
  obtain ⟨C0,hC0,hW0⟩ := one_sub_radialW_critical_allOrders_bound m
  choose C hC hW using (fun n : ℕ => one_sub_radialW_sq_critical_allOrders_bound n)
  let S : ℝ := ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*C (m-k)
  have hS : 0 < S := by
    have hs := Finset.single_le_sum (s := Finset.range (m+1))
      (f := fun k => (m.choose k : ℝ)*C (m-k))
      (fun k hk => mul_nonneg (Nat.cast_nonneg _) (hC (m-k)).le)
      (show 0 ∈ Finset.range (m+1) by simp)
    have hh : C m ≤ S := by simpa [S] using hs
    exact (hC m).trans_le hh
  refine ⟨(C0+(13+M)*S)*Real.exp (2*M),by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,hlog]
      with d hd0 hdhalf hL
  intro x hx
  have hd : 0 < d := hd0
  have hd1 : d ≤ 1 := by linarith
  have hQ : 0 ≤ 2/d+10*Real.log (1/d)+M+1 := by positivity
  have hsum : |∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*
      iteratedDeriv k (fun u : ℝ => 2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u)) x*
      iteratedDeriv (m-k) (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) x| ≤
      (2/d+10*Real.log (1/d)+M+1)*S*Real.exp (2*M)*d^(20 : ℕ) := by
    calc
      _ ≤ ∑ k ∈ Finset.range (m+1), |(m.choose k : ℝ)*
          iteratedDeriv k (fun u : ℝ => 2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u)) x*
          iteratedDeriv (m-k) (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (m+1),
          ((2/d+10*Real.log (1/d)+M+1)*Real.exp (2*M)*d^(20 : ℕ))*((m.choose k : ℝ)*C (m-k)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        have hh := mul_le_mul (criticalBackgroundAffineJet_bound k hd hdhalf.le hL hx)
          (hW (m-k) d M x hd hx) (abs_nonneg _) hQ
        have hc := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (m.choose k))
        convert hc using 1 <;> ring
      _ = _ := by rw [← Finset.mul_sum]; dsimp [S]; ring
  have hp20 : d^(20 : ℕ) ≤ d^(19 : ℕ) := by
    calc
      _ = d^(19 : ℕ)*d := by ring
      _ ≤ d^(19 : ℕ)*1 := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd.le _)
      _ = _ := by ring
  have hp19 : d^(19 : ℕ) ≤ d := by
    calc
      _ = d*d^(18 : ℕ) := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1) hd.le
      _ = _ := by ring
  rw [upsilon_critical_normalized_derivative_allOrders_eq m hd hd1]
  have htotal := abs_add_le
    (iteratedDeriv m (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)) x)
    (∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*
      iteratedDeriv k (fun u : ℝ => 2*realizationCriticalParameter d/d-(10*Real.log (1/d)+u)) x*
      iteratedDeriv (m-k) (fun u : ℝ => 1-radialW (realizationCriticalHeight d+u)^2) x)
  calc
    _ ≤ C0*Real.exp (2*M)*d^(20 : ℕ)+
        (2/d+10*Real.log (1/d)+M+1)*S*Real.exp (2*M)*d^(20 : ℕ) := by
      linarith [hW0 d M x hd hx]
    _ = C0*Real.exp (2*M)*d^(20 : ℕ)+2*S*Real.exp (2*M)*d^(19 : ℕ)+
        (10*Real.log (1/d)+M+1)*S*Real.exp (2*M)*d^(20 : ℕ) := by field_simp; ring
    _ ≤ C0*Real.exp (2*M)*d^(19 : ℕ)+2*S*Real.exp (2*M)*d^(19 : ℕ)+
        (10*Real.log (1/d)+M+1)*S*Real.exp (2*M)*d^(19 : ℕ) := by
      have ha := mul_le_mul_of_nonneg_left hp20 (show 0 ≤ C0*Real.exp (2*M) by positivity)
      have hb := mul_le_mul_of_nonneg_left hp20
        (show 0 ≤ (10*Real.log (1/d)+M+1)*S*Real.exp (2*M) by positivity)
      linarith
    _ ≤ (C0+(13+M)*S)*Real.exp (2*M)*Real.log (1/d)*d^(19 : ℕ) := by
      have hh := mul_nonneg (show 0 ≤ (C0+(3+M)*S)*Real.exp (2*M)*d^(19 : ℕ) by positivity)
        (sub_nonneg.mpr hL)
      nlinarith
    _ ≤ (C0+(13+M)*S)*Real.exp (2*M)*Real.log (1/d)*d :=
      mul_le_mul_of_nonneg_left hp19 (by positivity)
    _ = _ := by ring

/-- Exact relation between EVERY positive-order height jet and the genuine
normalized radial error jet. The constant first-derivative term is retained. -/
theorem upsilon_critical_height_succ_normalized_error_eq (m : ℕ) (d x : ℝ) :
    iteratedDeriv (m+1) (fun u : ℝ => upsilon (realizationCriticalParameter d)
      (realizationCriticalHeight d+u)-2*realizationCriticalParameter 0) x/d+
      iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) x =
      iteratedDeriv m (fun u : ℝ => deriv (fun z : ℝ => upsilon (realizationCriticalParameter d)
        (realizationCriticalHeight d+z)) u/d+1) x := by
  have hF : ContDiff ℝ ∞ (fun u : ℝ => upsilon (realizationCriticalParameter d)
      (realizationCriticalHeight d+u)) :=
    (upsilon_contDiff _).comp (contDiff_const.add contDiff_id)
  have hD := (contDiff_infty_iff_deriv.mp hF).2
  have hN := ((hD.div_const d).contDiffAt (x := x)).of_le
    (show (m : WithTop ℕ∞) ≤ ∞ by simp)
  have he : (fun u : ℝ => upsilon (realizationCriticalParameter d)
      (realizationCriticalHeight d+u)-2*realizationCriticalParameter 0) =
      (fun u : ℝ => -2*realizationCriticalParameter 0+
        upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+u)) := by
    funext u; ring
  rw [he,iteratedDeriv_const_add (by omega : 0 < m+1),iteratedDeriv_succ',
    iteratedDeriv_fun_add hN contDiffAt_const,iteratedDeriv_div_const]

/-- ALL genuine background-height derivatives have the PRECISE source
uniform O(d log(1/d)) estimate, on every bounded offset interval. -/
theorem upsilon_critical_height_allOrders_source_rate (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      |iteratedDeriv m (fun u : ℝ => upsilon (realizationCriticalParameter d)
        (realizationCriticalHeight d+u)-2*realizationCriticalParameter 0) x| ≤ A*d*Real.log (1/d) := by
  cases m with
  | zero => simpa only [iteratedDeriv_zero] using upsilon_critical_height_uniform_source_rate hM
  | succ m =>
    obtain ⟨A,hA,hbound⟩ := upsilon_critical_normalized_derivative_allOrders_source_rate m hM
    have hscale : Tendsto (fun d : ℝ => A*d*Real.log (1/d)) (𝓝[>] 0) (𝓝 0) := by
      convert! realizationCriticalErrorScale_tendsto_zero.const_mul A using 1 <;> simp [mul_assoc]
    have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
      filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
      rw [one_div,Real.log_inv]
      linarith
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [hbound,hscale.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      self_mem_nhdsWithin,hlog] with d hd hsmall hd0 hL
    intro x hx
    have hdpos : 0 < d := hd0
    let H := iteratedDeriv (m+1) (fun u : ℝ => upsilon (realizationCriticalParameter d)
      (realizationCriticalHeight d+u)-2*realizationCriticalParameter 0) x
    let E := iteratedDeriv m (fun u : ℝ => deriv (fun z : ℝ => upsilon (realizationCriticalParameter d)
      (realizationCriticalHeight d+z)) u/d+1) x
    let K := iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) x
    have he : H/d+K = E := upsilon_critical_height_succ_normalized_error_eq m d x
    have hE : |E| ≤ 1 := (hd x hx).trans hsmall.le
    have hK : |K| ≤ 1 := by
      dsimp [K]
      rw [iteratedDeriv_const]
      split_ifs <;> norm_num
    have hmul : H = (E-K)*d := (div_eq_iff hdpos.ne').mp (by linarith [he])
    change |H| ≤ 2*d*Real.log (1/d)
    calc
      _ = |E-K| *d := by rw [hmul,abs_mul,abs_of_pos hdpos]
      _ ≤ (|E|+|K|)*d := mul_le_mul_of_nonneg_right (abs_sub _ _) hdpos.le
      _ ≤ (1+1)*d := mul_le_mul_of_nonneg_right (add_le_add hE hK) hdpos.le
      _ ≤ _ := by nlinarith


end SteklovLean.Realization.Finite


