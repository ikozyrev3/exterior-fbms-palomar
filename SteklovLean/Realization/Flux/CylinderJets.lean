module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.Prod
public import SteklovLean.Realization.Flux.CylinderEnd
public import SteklovLean.Realization.Flux.EndDecay

@[expose] public section

/-!
# The expansion on the end of a cylinder with all derivatives

`smooth_expansion`: if `h` is smooth and periodic, the derivatives of `h` of order at most `k+1` are `O(1+s)` and those of `Δh` are
`O(e^{-3s/2})`, then `h = Bs + C + O(e^{-s})` in `C^{k,α}`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SteklovLean.Realization.Flux.CylinderEnd
open EndDecay
local notation "Plane" => ℝ × ℝ

/-- The derivative in the direction `e`. -/
def pd (e : Plane) (h : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ h x e

def lap' (h : Plane → ℝ) (x : Plane) : ℝ := pd (1,0) (pd (1,0) h) x+pd (0,1) (pd (0,1) h) x

theorem open_half (T : ℝ) : IsOpen {x : Plane | T < x.1} := isOpen_lt continuous_const continuous_fst

theorem pd_smooth {h : Plane → ℝ} {x : Plane} (e : Plane) (s : ContDiffAt ℝ ∞ h x) : ContDiffAt ℝ ∞ (pd e h) x :=
  (s.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem pd_comm {h : Plane → ℝ} {x : Plane} (a b : Plane) (s : ContDiffAt ℝ ∞ h x) : pd a (pd b h) x = pd b (pd a h) x := by
  have d : DifferentiableAt ℝ (fderiv ℝ h) x := (s.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e (a b : Plane) : pd a (pd b h) x = fderiv ℝ (fderiv ℝ h) x a b := by
    unfold pd
    rw [fderiv_clm_apply d (differentiableAt_const b)]
    simp
  rw [e,e]
  exact (s.isSymmSndFDerivAt (by simp)) a b

theorem lap_eq {h : Plane → ℝ} {T : ℝ} (s : ∀ x : Plane, T < x.1 → ContDiffAt ℝ ∞ h x) {x : Plane} (hx : T < x.1) : lap h x = lap' h x := by
  have a {g : Plane → ℝ} {x : Plane} (d : ContDiffAt ℝ ∞ g x) : HasDerivAt (fun t => g (t,x.2)) (pd (1,0) g x) x.1 :=
    (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,x.2)) x.1
      ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  have b {g : Plane → ℝ} {x : Plane} (d : ContDiffAt ℝ ∞ g x) : HasDerivAt (fun t => g (x.1,t)) (pd (0,1) g x) x.2 :=
    (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (x.1,t)) x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  have e₁ : (deriv fun t => h (t,x.2)) =ᶠ[𝓝 x.1] fun t => pd (1,0) h (t,x.2) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using (a (s (t,x.2) ht)).deriv
  have e₂ : (deriv fun t => h (x.1,t)) = fun t => pd (0,1) h (x.1,t) := funext fun t => (b (s (x.1,t) hx)).deriv
  unfold lap lap'
  rw [e₁.deriv_eq,(a (pd_smooth _ (s x hx))).deriv,e₂,(b (pd_smooth _ (s x hx))).deriv]

/-- Smooth periodic functions with `h = O(1+s)` and `Δh = O(e^{-3s/2})`, with the derivatives of order at most `m`. -/
structure endClass (m : ℕ) (T : ℝ) (h : Plane → ℝ) : Prop where
  smooth : ∀ x : Plane, T ≤ x.1 → ContDiffAt ℝ ∞ h x
  per : ∀ s θ, T ≤ s → h (s,θ+2*Real.pi) = h (s,θ)
  grow : ∀ n ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, T ≤ x.1 → ‖iteratedFDeriv ℝ n h x‖ ≤ C*(1+x.1)
  lapl : ∀ n ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, T ≤ x.1 → ‖iteratedFDeriv ℝ n (lap' h) x‖ ≤ C*Real.exp (-(3/2*x.1))

theorem pd_jets {h : Plane → ℝ} {x : Plane} (e : Plane) (s : ContDiffAt ℝ ∞ h x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (pd e h) x‖ ≤ ‖e‖*‖iteratedFDeriv ℝ (n+1) h x‖ := by
  let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have nL : ‖L‖ ≤ ‖e‖ := L.opNorm_le_bound (norm_nonneg _) fun φ => by
    rw [mul_comm]; exact φ.le_opNorm e
  have c : ContDiffAt ℝ n (fderiv ℝ h) x := s.fderiv_right (by exact_mod_cast le_top)
  have := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ h) c le_rfl
  rw [norm_iteratedFDeriv_fderiv] at this
  exact this.trans (mul_le_mul_of_nonneg_right nL (norm_nonneg _))

theorem endClass.pd {m : ℕ} {T : ℝ} (_ : 0 ≤ T) {h : Plane → ℝ} (H : endClass (m+1) T h) (e : Plane) : endClass m (T+1) (pd e h) := by
  have up {x : Plane} (hx : T+1 ≤ x.1) : T < x.1 := by linarith
  refine ⟨fun x hx => pd_smooth e (H.smooth x (up hx).le),fun s θ hs => ?_,fun n hn => ?_,fun n hn => ?_⟩
  · have : h =ᶠ[𝓝 ((s,θ) : Plane)] fun x => h (x+(0,2*Real.pi)) := by
      filter_upwards [(open_half T).mem_nhds (up (x := (s,θ)) hs)] with x hx
      rw [show x+(0,2*Real.pi) = (x.1,x.2+2*Real.pi) by ext <;> simp]
      exact (H.per x.1 x.2 (le_of_lt hx)).symm
    unfold CylinderEnd.pd
    rw [this.fderiv_eq,fderiv_comp_add_right,show ((s,θ):Plane)+(0,2*Real.pi) = (s,θ+2*Real.pi) by ext <;> simp]
  · obtain ⟨C,hC,b⟩ := H.grow (n+1) (by omega)
    refine ⟨‖e‖*C,by positivity,fun x hx => (pd_jets e (H.smooth x (up hx).le) n).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b x (up hx).le) (norm_nonneg _)
  · obtain ⟨C,hC,b⟩ := H.lapl (n+1) (by omega)
    refine ⟨‖e‖*C,by positivity,fun x hx => ?_⟩
    have ev : lap' (CylinderEnd.pd e h) =ᶠ[𝓝 x] CylinderEnd.pd e (lap' h) := by
      filter_upwards [(open_half T).mem_nhds (up hx)] with y hy
      have near (a : Plane) : CylinderEnd.pd a (CylinderEnd.pd e h) =ᶠ[𝓝 y] CylinderEnd.pd e (CylinderEnd.pd a h) := by
        filter_upwards [(open_half T).mem_nhds hy] with z hz using pd_comm a e (H.smooth z (le_of_lt hz))
      have sy := H.smooth y (le_of_lt hy)
      have two (a : Plane) : CylinderEnd.pd a (CylinderEnd.pd a (CylinderEnd.pd e h)) y = CylinderEnd.pd e (CylinderEnd.pd a (CylinderEnd.pd a h)) y := by
        rw [← pd_comm a e (pd_smooth a sy)]
        unfold CylinderEnd.pd at near ⊢
        rw [(near a).fderiv_eq]
      have dd (a : Plane) := (pd_smooth a (pd_smooth a sy)).differentiableAt (by simp)
      have sum : CylinderEnd.pd e (lap' h) y = CylinderEnd.pd e (CylinderEnd.pd (1,0) (CylinderEnd.pd (1,0) h)) y+
          CylinderEnd.pd e (CylinderEnd.pd (0,1) (CylinderEnd.pd (0,1) h)) y := by
        have := fderiv_fun_add (dd (1,0)) (dd (0,1))
        exact congrArg (fun L : Plane →L[ℝ] ℝ => L e) this
      rw [sum,← two,← two]
      rfl
    have sl : ContDiffAt ℝ ∞ (lap' h) x :=
      (pd_smooth _ (pd_smooth _ (H.smooth x (up hx).le))).add (pd_smooth _ (pd_smooth _ (H.smooth x (up hx).le)))
    rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (pd_jets e sl n).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b x (up hx).le) (norm_nonneg _)

theorem endClass.expansion {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {h : Plane → ℝ} (H : endClass m T h) :
    ∃ B C A : ℝ, ∀ x : Plane, T+2 ≤ x.1 → |h x-(B*x.1+C)| ≤ A*Real.exp (-x.1) := by
  obtain ⟨K₁,k₁,b₁⟩ := H.grow 0 (Nat.zero_le m)
  obtain ⟨K₂,k₂,b₂⟩ := H.lapl 0 (Nat.zero_le m)
  obtain ⟨B,C,A,r⟩ := cylinder_expansion (v := h) (T := T+1) (K := max K₁ K₂) (by linarith) (k₁.trans (le_max_left _ _))
    (fun x hx => (H.smooth x (by linarith)).of_le (by simp)) (fun s θ hs => H.per s θ (by linarith))
    (fun x hx => by
      have := b₁ x (by linarith)
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    fun x hx => by
      have := b₂ x (by linarith)
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at this
      rw [lap_eq (T := T) (fun y hy => H.smooth y hy.le) (by linarith)]
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  exact ⟨B,C,A,fun x hx => r x (by linarith)⟩

/-- An affine function which is small at one point of every unit interval vanishes. -/
theorem affine_zero {B C D S : ℝ} (h : ∀ s, S ≤ s → ∃ ξ ∈ Icc (0:ℝ) 1, |B*(s+ξ)+C| ≤ D*Real.exp (-s)) : B = 0 ∧ C = 0 := by
  have l : Tendsto (fun s : ℝ => D*Real.exp (-s)) atTop (𝓝 0) := by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D
  have B0 : B = 0 := by
    by_contra hB
    have hB' : 0 < |B| := abs_pos.mpr hB
    have g : Tendsto (fun s : ℝ => |B| *s) atTop atTop := tendsto_id.const_mul_atTop hB'
    obtain ⟨s,⟨h₁,h₂⟩,h₃,h₄⟩ := (((l.eventually_lt_const one_pos).and (g.eventually_ge_atTop (|C|+1))).and
      ((eventually_ge_atTop S).and (eventually_ge_atTop 0))).exists
    obtain ⟨ξ,hξ,b⟩ := h s h₃
    have t : |B| *(s+ξ) ≤ |B*(s+ξ)+C|+|C| := by
      have := abs_sub (B*(s+ξ)+C) C
      rwa [add_sub_cancel_right,abs_mul,abs_of_nonneg (by linarith [hξ.1] : 0 ≤ s+ξ)] at this
    have := mul_nonneg hB'.le hξ.1
    linarith
  refine ⟨B0,?_⟩
  subst B0
  refine abs_nonpos_iff.mp (ge_of_tendsto l ?_)
  filter_upwards [eventually_ge_atTop S] with s hs
  obtain ⟨ξ,-,b⟩ := h s hs
  simpa using b

/-- If `h` is `O(e^{-s})`, then its first derivatives are. -/
theorem endClass.pd_small {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {h : Plane → ℝ} (H : endClass (m+1) T h) {A T' : ℝ}
    (b : ∀ x : Plane, T' ≤ x.1 → |h x| ≤ A*Real.exp (-x.1)) {e : Plane} (he : e = (1,0) ∨ e = (0,1)) :
    ∃ A' T₁ : ℝ, ∀ x : Plane, T₁ ≤ x.1 → |CylinderEnd.pd e h x| ≤ A'*Real.exp (-x.1) := by
  obtain ⟨B,C,D,r⟩ := (H.pd hT e).expansion (by linarith)
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (b (T',0) le_rfl)) (Real.exp_pos _)
  have D0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (r (T+1+2,0) le_rfl)) (Real.exp_pos _)
  have z : B = 0 ∧ C = 0 := by
    have e1 : 0 ≤ e.1 ∧ e.1 ≤ 1 := by rcases he with rfl | rfl <;> norm_num
    refine affine_zero (S := max (T+1+2) T') (D := 2*A+D) fun s hs => ?_
    have s₁ := (le_max_left _ _).trans hs
    have s₂ := (le_max_right _ _).trans hs
    have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun t : ℝ => h ((s,0)+t • e)) (CylinderEnd.pd e h ((s,0)+t • e)) t := by
      have m : T ≤ ((s,(0:ℝ))+t • e).1 := by
        simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
        linarith [mul_nonneg ht.1 e1.1]
      have l : HasDerivAt (fun t : ℝ => ((s,(0:ℝ)) : Plane)+t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add ((s,(0:ℝ)) : Plane)
      exact ((H.smooth _ m).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t l
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      fun t ht => d t ⟨ht.1.le,ht.2.le⟩
    simp only [one_smul,zero_smul,add_zero,sub_zero,div_one] at eq
    have t1 : 0 ≤ t*e.1 := mul_nonneg ht.1.le e1.1
    have t2 : t*e.1 ≤ 1 := by nlinarith [ht.2.le,e1.1,e1.2]
    refine ⟨t*e.1,⟨t1,t2⟩,?_⟩
    have q := r ((s,0)+t • e) (by simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]; linarith)
    have p₁ := b (s,0) s₂
    have p₂ := b ((s,0)+e) (by simp only [Prod.fst_add]; linarith)
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] at q p₁ p₂
    have m₁ : A*Real.exp (-(s+e.1)) ≤ A*Real.exp (-s) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) A0
    have m₂ : D*Real.exp (-(s+t*e.1)) ≤ D*Real.exp (-s) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) D0
    rw [eq] at q
    have := abs_le.mp q
    have := abs_le.mp p₁
    have := abs_le.mp p₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨D,T+1+2,fun x hx => ?_⟩
  simpa [z.1,z.2] using r x hx

theorem endClass.dec {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) {h : Plane → ℝ} (H : endClass (k+1) T h) {A T' : ℝ}
    (b : ∀ x : Plane, T' ≤ x.1 → |h x| ≤ A*Real.exp (-x.1)) : dec α k 1 h := by
  have split (x : Plane) : fderiv ℝ h x = ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) (CylinderEnd.pd (1,0) h x)+
      ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) (CylinderEnd.pd (0,1) h x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
    conv_lhs => rw [this,map_add,map_smul,map_smul]
    simp [CylinderEnd.pd,mul_comm]
  have base {m : ℕ} {h : Plane → ℝ} {T A T' : ℝ} (hT : 0 ≤ T) (H : endClass (m+1) T h) (b : ∀ x : Plane, T' ≤ x.1 → |h x| ≤ A*Real.exp (-x.1))
      (split : ∀ x : Plane, fderiv ℝ h x = ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) (CylinderEnd.pd (1,0) h x)+
        ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) (CylinderEnd.pd (0,1) h x)) : dec₀ α 1 h := by
    obtain ⟨A₁,T₁,b₁⟩ := H.pd_small hT b (.inl rfl)
    obtain ⟨A₂,T₂,b₂⟩ := H.pd_small hT b (.inr rfl)
    have pos {A T : ℝ} {g : Plane → ℝ} (b : ∀ x : Plane, T ≤ x.1 → |g x| ≤ A*Real.exp (-x.1)) : 0 ≤ A :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (b (T,0) le_rfl)) (Real.exp_pos _)
    have p := pos b
    have p₁ := pos b₁
    have p₂ := pos b₂
    let M := max (max T T') (max T₁ T₂)
    refine dec₀_of_deriv zero_le_one hα hα1 (C := A+A₁+A₂) (T := M) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · exact (H.smooth x (((le_max_left _ _).trans (le_max_left _ _)).trans hx)).differentiableAt (by simp)
    · rw [one_mul,Real.norm_eq_abs]
      refine (b x (((le_max_right _ _).trans (le_max_left _ _)).trans hx)).trans ?_
      gcongr
      linarith
    · rw [one_mul,split]
      refine (norm_add_le _ _).trans ?_
      rw [ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.toSpanSingleton_apply,norm_smul,norm_smul]
      have q₁ := b₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
      have q₂ := b₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
      have n₁ : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
      have n₂ : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
      have r₁ := mul_le_mul_of_nonneg_left n₁ (abs_nonneg (CylinderEnd.pd (1,0) h x))
      have r₂ := mul_le_mul_of_nonneg_left n₂ (abs_nonneg (CylinderEnd.pd (0,1) h x))
      simp only [Real.norm_eq_abs]
      have := mul_nonneg p (Real.exp_pos (-x.1)).le
      linarith
  induction k generalizing h T A T' with
  | zero => exact base hT H b split
  | succ k ih =>
    obtain ⟨A₁,T₁,b₁⟩ := H.pd_small hT b (.inl rfl)
    obtain ⟨A₂,T₂,b₂⟩ := H.pd_small hT b (.inr rfl)
    have splitg (g : Plane → ℝ) (x : Plane) : fderiv ℝ g x = ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) (CylinderEnd.pd (1,0) g x)+
        ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) (CylinderEnd.pd (0,1) g x) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
      conv_lhs => rw [this,map_add,map_smul,map_smul]
      simp [CylinderEnd.pd,mul_comm]
    have d₁ := ih (by linarith) (H.pd hT (1,0)) b₁ (splitg _)
    have d₂ := ih (by linarith) (H.pd hT (0,1)) b₂ (splitg _)
    refine ⟨base hT H b split,⟨T,fun x hx => (H.smooth x hx).differentiableAt (by simp)⟩,?_⟩
    exact ((d₁.clm _).add (d₂.clm _)).congr (T := T) fun x _ => (split x).symm

/-- **The expansion with the derivatives.** -/
theorem smooth_expansion {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {k : ℕ} {T : ℝ} (hT : 0 ≤ T) {h : Plane → ℝ} (H : endClass (k+1) T h) :
    ∃ B C : ℝ, EndDecay.dec α k 1 fun x => h x-(B*x.1+C) := by
  obtain ⟨B,C,A,r⟩ := H.expansion hT
  refine ⟨B,C,?_⟩
  let L : Plane →L[ℝ] ℝ := B • ContinuousLinearMap.fst ℝ ℝ ℝ
  have sa : ContDiff ℝ ∞ fun x : Plane => B*x.1+C := by fun_prop
  have da (x : Plane) : fderiv ℝ (fun x : Plane => B*x.1+C) x = L :=
    ((L.hasFDerivAt (x := x)).add_const C).fderiv
  have la (x : Plane) : lap' (fun x : Plane => B*x.1+C) x = 0 := by
    have (e : Plane) : pd e (fun x : Plane => B*x.1+C) = fun _ => L e := funext fun x => by unfold pd; rw [da]
    unfold lap'
    rw [this,this]
    simp [pd]
  have two {g : Plane → ℝ} {x : Plane} (sg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (e : Plane) :
      pd e (pd e fun x => g x-(B*x.1+C)) x = pd e (pd e g) x-pd e (pd e fun x : Plane => B*x.1+C) x := by
    have ev : (pd e fun x => g x-(B*x.1+C)) =ᶠ[𝓝 x] fun y => pd e g y-pd e (fun x : Plane => B*x.1+C) y := by
      filter_upwards [sg] with y hy
      unfold pd
      rw [fderiv_fun_sub (hy.differentiableAt (by simp)) (sa.contDiffAt.differentiableAt (by simp)),sub_apply]
    unfold pd at ev ⊢
    rw [ev.fderiv_eq]
    have := fderiv_fun_sub ((pd_smooth e sg.self_of_nhds).differentiableAt (by simp)) ((pd_smooth e (sa.contDiffAt (x := x))).differentiableAt (by simp))
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L e) this
  refine endClass.dec hα hα1 k (T := T+1) (by linarith) ⟨fun x hx => (H.smooth x (by linarith)).sub sa.contDiffAt,fun s θ hs => ?_,fun n hn => ?_,fun n hn => ?_⟩
    (A := A) (T' := T+2) r
  · simp only [H.per s θ (by linarith)]
  · obtain ⟨K,hK,b⟩ := H.grow n hn
    have aff : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Plane, 0 ≤ x.1 → ‖iteratedFDeriv ℝ n (fun x : Plane => B*x.1+C) x‖ ≤ D*(1+x.1) := by
      cases n with
      | zero =>
        refine ⟨|B|+|C|,by positivity,fun x hx => ?_⟩
        rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg hx]
        nlinarith [abs_nonneg B,abs_nonneg C,mul_nonneg (abs_nonneg C) hx]
      | succ n =>
        refine ⟨‖L‖,norm_nonneg _,fun x hx => ?_⟩
        rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (fun x : Plane => B*x.1+C) = fun _ => L from funext da]
        have : ‖iteratedFDeriv ℝ n (fun _ : Plane => L) x‖ ≤ ‖L‖ := by
          cases n with
          | zero => rw [norm_iteratedFDeriv_zero]
          | succ n => rw [iteratedFDeriv_const_of_ne (by simp)]; simp
        exact this.trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith))
    obtain ⟨D,hD,b'⟩ := aff
    refine ⟨K+D,by positivity,fun x hx => ?_⟩
    have e := iteratedFDeriv_sub_apply (i := n) ((H.smooth x (by linarith)).of_le (by exact_mod_cast le_top)) ((sa.contDiffAt (x := x)).of_le (by exact_mod_cast le_top))
    have e' : iteratedFDeriv ℝ n (fun x => h x-(B*x.1+C)) x = _ := e
    rw [e']
    exact (norm_sub_le _ _).trans (by linarith [b x (by linarith),b' x (by linarith)])
  · obtain ⟨K,hK,b⟩ := H.lapl n hn
    refine ⟨K,hK,fun x hx => ?_⟩
    have ev : lap' (fun x => h x-(B*x.1+C)) =ᶠ[𝓝 x] lap' h := by
      filter_upwards [(open_half T).mem_nhds (show T < x.1 by linarith)] with y hy
      have sg : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ h z := by
        filter_upwards [(open_half T).mem_nhds hy] with z hz using H.smooth z (le_of_lt hz)
      have := la y
      unfold lap' at this ⊢
      rw [two sg,two sg]
      linarith
    rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds]
    exact b x (by linarith)

end SteklovLean.Realization.Flux.CylinderEnd
