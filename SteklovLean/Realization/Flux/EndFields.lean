module

public import SteklovLean.Realization.Finite.DoublingEndPatch
public import SteklovLean.Realization.Flux.CylinderJets

@[expose] public section

/-!
# The fields of the pregluings on the ends

The fields of the stackings and of the doublings solve the Jacobi equation `f_tt + f_θθ + 2f/cosh² t = 0` above the poles and all
their derivatives grow at most linearly. Hence they have the expansion `f = Bt + C + O(e^{-t})` with all derivatives.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.CylinderEnd
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StripJacobi
local notation "Plane" => ℝ × ℝ

/-! ### The potential -/

theorem sech_deriv (P : Polynomial ℝ) (t : ℝ) : HasDerivAt (fun t => P.eval (Real.tanh t)*(Real.cosh t^2)⁻¹)
    ((P.derivative*(1-Polynomial.X^2)-2*Polynomial.X*P).eval (Real.tanh t)*(Real.cosh t^2)⁻¹) t := by
  have c0 := (Real.cosh_pos t).ne'
  have id := Real.cosh_sq t
  have d₁ : HasDerivAt Real.tanh ((Real.cosh t^2)⁻¹) t := by
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) c0
    have e : Real.tanh = Real.sinh/Real.cosh := funext fun t => Real.tanh_eq_sinh_div_cosh t
    rw [e]
    refine h.congr_deriv ?_
    rw [← one_div]
    congr 1
    linarith
  have d₂ := ((Real.hasDerivAt_cosh t).pow 2).inv (pow_ne_zero 2 c0)
  refine (((P.hasDerivAt (Real.tanh t)).comp t d₁).mul d₂).congr_deriv ?_
  have q : (Real.cosh t^2)⁻¹ = 1-Real.tanh t^2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  have h : -(↑2*Real.cosh t^(2-1)*Real.sinh t)/(Real.cosh t^2)^2 = -(2*Real.tanh t)*(Real.cosh t^2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    norm_num
    ring
  simp only [Function.comp_apply,Pi.pow_apply,Pi.inv_apply,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat] at h ⊢
  push_cast at h ⊢
  rw [h,← q]
  ring

theorem sech_iterated (n : ℕ) : ∃ P : Polynomial ℝ, iteratedDeriv n (fun t => (Real.cosh t^2)⁻¹) =
    fun t => P.eval (Real.tanh t)*(Real.cosh t^2)⁻¹ := by
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨P,e⟩ := ih
    refine ⟨P.derivative*(1-Polynomial.X^2)-2*Polynomial.X*P,?_⟩
    rw [iteratedDeriv_succ,e]
    exact funext fun t => (sech_deriv P t).deriv

theorem sech_le (t : ℝ) : (Real.cosh t^2)⁻¹ ≤ 4*Real.exp (-(2*t)) := by
  have h : Real.exp t/2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have h₂ : Real.exp (2*t)/4 ≤ Real.cosh t^2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [div_pow,← Real.exp_nat_mul] at this
    norm_num at this ⊢
    exact this
  refine (inv_anti₀ (by positivity) h₂).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

theorem sech_jets (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane,
    ‖iteratedFDeriv ℝ n (fun x : Plane => (Real.cosh x.1^2)⁻¹) x‖ ≤ C*Real.exp (-(2*x.1)) := by
  obtain ⟨P,e⟩ := sech_iterated n
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) P.continuous.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  refine ⟨M*4,by positivity,fun x => ?_⟩
  have sm : ContDiff ℝ n fun t : ℝ => (Real.cosh t^2)⁻¹ := (Real.contDiff_cosh.pow 2).inv fun t => (pow_pos (Real.cosh_pos t) 2).ne'
  have c := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right sm x le_rfl
  have c' : iteratedFDeriv ℝ n (fun x : Plane => (Real.cosh x.1^2)⁻¹) x = _ := c
  rw [c']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have p : ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
  refine (mul_le_of_le_one_right (norm_nonneg _) p).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,e]
  simp only [ContinuousLinearMap.coe_fst']
  rw [norm_mul,mul_assoc]
  have tm : Real.tanh x.1 ∈ Icc (-1:ℝ) 1 := ⟨(Real.neg_one_lt_tanh _).le,(Real.tanh_lt_one _).le⟩
  refine mul_le_mul (hM _ tm) ?_ (norm_nonneg _) M0
  rw [Real.norm_of_nonneg (by positivity)]
  exact sech_le x.1

/-! ### Solutions of the Jacobi equation -/

theorem linear_exp {t : ℝ} (_ : 0 ≤ t) : (1+t)*Real.exp (-(2*t)) ≤ 2*Real.exp (-(3/2*t)) := by
  have h : 1+t ≤ 2*Real.exp (t/2) := by linarith [Real.add_one_le_exp (t/2)]
  have e : Real.exp (t/2)*Real.exp (-(2*t)) = Real.exp (-(3/2*t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← e]
  calc _ ≤ 2*Real.exp (t/2)*Real.exp (-(2*t)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by ring

/-- Solutions of the Jacobi equation with derivatives of linear growth belong to the class of the expansion. -/
theorem jacobi_endClass {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {h : Plane → ℝ} (sol : ∀ x : Plane, T ≤ x.1 → Solution x.1 x.2 h)
    (per : ∀ s θ, T ≤ s → h (s,θ+2*Real.pi) = h (s,θ))
    (grow : ∀ n ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, T ≤ x.1 → ‖iteratedFDeriv ℝ n h x‖ ≤ C*(1+x.1)) : endClass m (T+1) h := by
  refine ⟨fun x hx => (sol x (by linarith)).1,fun s θ hs => per s θ (by linarith),fun n hn => ?_,fun n hn => ?_⟩
  · obtain ⟨C,hC,b⟩ := grow n hn
    exact ⟨C,hC,fun x hx => b x (by linarith)⟩
  choose A hA a using sech_jets
  have grow' (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (n ≤ m → ∀ x : Plane, T ≤ x.1 → ‖iteratedFDeriv ℝ n h x‖ ≤ C*(1+x.1)) := by
    by_cases hn : n ≤ m
    · obtain ⟨C,hC,b⟩ := grow n hn
      exact ⟨C,hC,fun _ => b⟩
    · exact ⟨0,le_rfl,fun h => absurd h hn⟩
  choose B hB b using grow'
  refine ⟨2*(∑ i ∈ Finset.range (n+1),(n.choose i:ℝ)*A i*B (n-i))*2,?_,fun x hx => ?_⟩
  · exact mul_nonneg (mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i)) (hB _))) two_pos.le
  have ev : lap' h =ᶠ[𝓝 x] fun x => (-2:ℝ) • ((Real.cosh x.1^2)⁻¹*h x) := by
    filter_upwards [(open_half T).mem_nhds (show T < x.1 by linarith)] with y hy
    have e := (sol y (le_of_lt hy)).2
    rw [← lap_eq (T := T) (fun z hz => (sol z hz.le).1) hy]
    unfold cylinderJacobi at e
    unfold lap
    rw [smul_eq_mul]
    rw [div_eq_mul_inv] at e
    linarith
  have sh : ContDiffAt ℝ n h x := (sol x (by linarith)).1.of_le (by exact_mod_cast le_top)
  have ss : ContDiffAt ℝ n (fun x : Plane => (Real.cosh x.1^2)⁻¹) x :=
    (((Real.contDiff_cosh.comp contDiff_fst).pow 2).inv fun t => (pow_pos (Real.cosh_pos _) 2).ne').contDiffAt
  rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_smul_apply' (ss.mul sh),norm_smul]
  have x0 : 0 ≤ x.1 := by linarith
  have xU : x ∈ {x : Plane | T < x.1} := show T < x.1 by linarith
  have oh : ContDiffOn ℝ n h {x : Plane | T < x.1} := fun y hy => ((sol y (le_of_lt hy)).1.of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have os : ContDiff ℝ n (fun x : Plane => (Real.cosh x.1^2)⁻¹) :=
    ((Real.contDiff_cosh.comp contDiff_fst).pow 2).inv fun t => (pow_pos (Real.cosh_pos _) 2).ne'
  have m := norm_iteratedFDerivWithin_mul_le (N := n) (n := n) os.contDiffOn oh (open_half T).uniqueDiffOn xU le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ (open_half T) xU] at m
  have t : ∑ i ∈ Finset.range (n+1),(n.choose i:ℝ)*‖iteratedFDeriv ℝ i (fun x : Plane => (Real.cosh x.1^2)⁻¹) x‖*‖iteratedFDeriv ℝ (n-i) h x‖ ≤
      (∑ i ∈ Finset.range (n+1),(n.choose i:ℝ)*A i*B (n-i))*((1+x.1)*Real.exp (-(2*x.1))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (a i x) (by positivity)) (b (n-i) (by omega) x (by linarith)) (norm_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg (hA i) (Real.exp_pos _).le))).trans_eq ?_
    ring
  have S0 : 0 ≤ ∑ i ∈ Finset.range (n+1),(n.choose i:ℝ)*A i*B (n-i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i)) (hB _)
  have := (m.trans t).trans (mul_le_mul_of_nonneg_left (linear_exp x0) S0)
  norm_num
  linarith

/-! ### The fields -/

theorem expansion_slope {h : Plane → ℝ} {α B C L : ℝ} (d : EndDecay.dec α 0 1 fun x => h x-(B*x.1+C))
    (l : Tendsto (fun t => h (t,0)/t) atTop (𝓝 L)) : B = L := by
  obtain ⟨K,T,hK,-,b⟩ := d
  have z : Tendsto (fun t : ℝ => K*Real.exp (-(1*t))) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
  have u : Tendsto (fun t : ℝ => h (t,0)-(B*t+C)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_ge_atTop T] with t ht using (b t ht (t,0) (t,0) le_rfl le_rfl).1
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have v : Tendsto (fun t : ℝ => (h (t,0)-(B*t+C))*t⁻¹+B+C*t⁻¹) atTop (𝓝 B) := by
    simpa using ((u.mul i).add_const B).add (i.const_mul C)
  refine tendsto_nhds_unique (v.congr' ?_) l
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  ring

open StackOuter in
/-- The fields of a stacking. -/
theorem wall_endClass (m : ℕ) {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) :
    endClass m (Real.artanh (4/5 : ℝ)+1+1) (wallField b v w) := by
  have T0 := wall_pos
  have reg (x : Plane) (hx : Real.artanh (4/5 : ℝ)+1 ≤ x.1) : x ∈ wallRegion v 1 := by
    refine ⟨by linarith,fun j => ?_⟩
    have : 0 ≤ angleChord ((-v j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
    linarith
  refine jacobi_endClass (by linarith) (fun x hx => wallField_solution b v w one_pos le_rfl (reg x hx)) (fun s θ hs => ?_) fun n _ => ?_
  · unfold wallField
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ := (reg (s,θ) hs).2 j
    have h₂ := (reg (s,θ+2*Real.pi) hs).2 j
    simp only at h₁ h₂ ⊢
    rw [kernel_native (by linarith) one_pos h₁ 0,kernel_native (by linarith) one_pos h₂ 0]
    congr 1
    unfold boundaryCylinderPolePullback
    have e : ((-v j+(θ+2*Real.pi) : ℝ) : AddCircle (2*Real.pi)) = ((-v j+θ : ℝ) : AddCircle (2*Real.pi)) := by
      rw [← add_assoc,AddCircle.coe_add_period]
    rw [e]
  · obtain ⟨C,hC,h⟩ := wallField_jets n
    refine ⟨C*(|b|+∑ j, |w j|)*sharp 1 n,?_,fun x hx => ?_⟩
    · have := (zero_le_one.trans (sharp_one one_pos le_rfl n))
      have : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    · refine (h b v w one_pos le_rfl x (reg x hx)).2.trans ?_
      have s1 := (zero_le_one.trans (sharp_one one_pos le_rfl n))
      have W : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have x0 : 0 ≤ x.1 := by linarith
      have : |b| *(1+x.1)+∑ j, |w j| ≤ (|b|+∑ j, |w j|)*(1+x.1) := by nlinarith [mul_nonneg W x0]
      calc _ ≤ C*((|b|+∑ j, |w j|)*(1+x.1))*sharp 1 n := by gcongr
        _ = _ := by ring

variable {U V : Type} [Fintype U] [Fintype V]

open StackOuter BridgeScale AnnulusGraph InitialError FieldChord ScaledHolder in
/-- The fields of a doubling. -/
theorem doubling_endClass (m : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) →
      0 ≤ realizationCriticalHeight d ∧ endClass m (realizationCriticalHeight d+2+1) (translated d A) := by
  choose M hM jets using fun n => end_field_jets (U := U) (V := V) n hL
  filter_upwards [(Filter.eventually_all_finset (Finset.range (m+1))).mpr fun n _ => jets n,translated_solution (I := U) (J := V),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d jets sol hd hd1
  change 0 < d at hd
  intro A hp hm top
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have a0 := Real.artanh_nonneg hc.1.le
  have hT : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  refine ⟨a0.trans hT,jacobi_endClass (by linarith) (fun x hx => ?_) (fun s θ hs => ?_) fun n hn => ?_⟩
  · exact sol A hp x.1 x.2 (by linarith) fun i => .inl (by linarith [(abs_le.mp (hp i)).2])
  · rw [UpperStrip.native hd hd1 A hp s _ (by linarith),UpperStrip.native hd hd1 A hp s _ (by linarith),AddCircle.coe_add_period]
  · refine ⟨M n/d,by have := hM n; positivity,fun x hx => ?_⟩
    exact (jets n (Finset.mem_range.mpr (by omega)) A hp hm top x (by linarith)).2

end SteklovLean.Realization.Flux.CylinderEnd
