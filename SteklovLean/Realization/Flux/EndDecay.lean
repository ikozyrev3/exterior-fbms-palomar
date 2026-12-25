module

public import Mathlib
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Functions which decay on the end of a cylinder

`dec α k δ g`: on some half plane `t ≥ T` the function `g(t,θ)` is `C^k`, and its derivatives of order at most `k` are `O(e^{-δt})`
in `C^{0,α}`. This is the class `O_{k,α}(r^{-δ})` in the coordinates `(t,θ) = (log r, θ)`. The class is closed under sums, bilinear
products, smooth functions, and changes of the coordinates `id + h` with `h` in the class; the inverse of `id + g` has the same
form (`dec_inverse`).
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace SteklovLean.Realization.Flux.EndDecay
local notation "Plane" => ℝ × ℝ

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α δ ε : ℝ}

/-- `g = O(e^{-δt})` in `C^{0,α}`. -/
def dec₀ (α δ : ℝ) (g : Plane → E) : Prop := ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ a, T ≤ a → ∀ x y : Plane, a ≤ x.1 → a ≤ y.1 →
  ‖g x‖ ≤ C*Real.exp (-(δ*a)) ∧ ‖g x-g y‖ ≤ C*Real.exp (-(δ*a))*dist x y^α

/-- `g = O(e^{-δt})` in `C^{k,α}`. -/
def dec (α : ℝ) : (k : ℕ) → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → (δ : ℝ) → (Plane → E) → Prop
  | 0, _, _, _, δ, g => dec₀ α δ g
  | k+1, _, _, _, δ, g => dec₀ α δ g ∧ (∃ T, ∀ x : Plane, T ≤ x.1 → DifferentiableAt ℝ g x) ∧ dec α k δ (fderiv ℝ g)

theorem dec.zero {k : ℕ} {g : Plane → E} (h : dec α k δ g) : dec₀ α δ g := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem dec.lower {k : ℕ} {g : Plane → E} (h : dec α (k+1) δ g) : dec α k δ g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem dec₀.congr {f g : Plane → E} (h : dec₀ α δ f) {T : ℝ} (e : ∀ x : Plane, T ≤ x.1 → f x = g x) : dec₀ α δ g := by
  obtain ⟨C,T₀,hC,hT,H⟩ := h
  refine ⟨C,max T₀ T,hC,hT.trans (le_max_left _ _),fun a ha x y hx hy => ?_⟩
  have h₁ := (le_max_right T₀ T).trans ha
  rw [← e x (h₁.trans hx),← e y (h₁.trans hy)]
  exact H a ((le_max_left _ _).trans ha) x y hx hy

theorem half_nhds {T : ℝ} {x : Plane} (h : T+1 ≤ x.1) : {y : Plane | T ≤ y.1} ∈ 𝓝 x :=
  mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds (show T < x.1 by linarith)) fun _ hy => le_of_lt (mem_ofPred.mp hy)

theorem dec.congr {k : ℕ} {f g : Plane → E} (h : dec α k δ f) {T : ℝ} (e : ∀ x : Plane, T ≤ x.1 → f x = g x) : dec α k δ g := by
  induction k generalizing E T with
  | zero => exact dec₀.congr h e
  | succ k ih =>
    obtain ⟨h₀,⟨T₁,d⟩,h₁⟩ := h
    have ev (x : Plane) (hx : T+1 ≤ x.1) : g =ᶠ[𝓝 x] f := by
      filter_upwards [half_nhds hx] with y hy using (e y hy).symm
    refine ⟨h₀.congr e,⟨max T₁ (T+1),fun x hx => ?_⟩,ih h₁ (T := T+1) fun x hx => (ev x hx).fderiv_eq.symm⟩
    exact (d x ((le_max_left _ _).trans hx)).congr_of_eventuallyEq (ev x ((le_max_right _ _).trans hx))

theorem dec₀.mono {g : Plane → E} (h : dec₀ α δ g) (he : ε ≤ δ) : dec₀ α ε g := by
  obtain ⟨C,T,hC,hT,H⟩ := h
  refine ⟨C,T,hC,hT,fun a ha x y hx hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := H a ha x y hx hy
  have m : C*Real.exp (-(δ*a)) ≤ C*Real.exp (-(ε*a)) := by
    have : ε*a ≤ δ*a := mul_le_mul_of_nonneg_right he (hT.trans ha)
    gcongr
  exact ⟨h₁.trans m,h₂.trans (mul_le_mul_of_nonneg_right m (by positivity))⟩

theorem dec.mono {k : ℕ} {g : Plane → E} (h : dec α k δ g) (he : ε ≤ δ) : dec α k ε g := by
  induction k generalizing E with
  | zero => exact dec₀.mono h he
  | succ k ih => exact ⟨h.1.mono he,h.2.1,ih h.2.2⟩

theorem dec₀.add {f g : Plane → E} (hf : dec₀ α δ f) (hg : dec₀ α δ g) : dec₀ α δ fun x => f x+g x := by
  obtain ⟨C₁,T₁,c₁,t₁,H₁⟩ := hf
  obtain ⟨C₂,T₂,c₂,t₂,H₂⟩ := hg
  refine ⟨C₁+C₂,max T₁ T₂,by positivity,t₁.trans (le_max_left _ _),fun a ha x y hx hy => ?_⟩
  obtain ⟨p₁,q₁⟩ := H₁ a ((le_max_left _ _).trans ha) x y hx hy
  obtain ⟨p₂,q₂⟩ := H₂ a ((le_max_right _ _).trans ha) x y hx hy
  refine ⟨(norm_add_le _ _).trans (by linarith),?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

theorem dec.add {k : ℕ} {f g : Plane → E} (hf : dec α k δ f) (hg : dec α k δ g) : dec α k δ fun x => f x+g x := by
  induction k generalizing E with
  | zero => exact dec₀.add hf hg
  | succ k ih =>
    obtain ⟨a₀,⟨T₁,d₁⟩,a₁⟩ := hf
    obtain ⟨b₀,⟨T₂,d₂⟩,b₁⟩ := hg
    refine ⟨a₀.add b₀,⟨max T₁ T₂,fun x hx => (d₁ x ((le_max_left _ _).trans hx)).add (d₂ x ((le_max_right _ _).trans hx))⟩,
      (ih a₁ b₁).congr (T := max T₁ T₂) fun x hx => ?_⟩
    exact (fderiv_fun_add (d₁ x ((le_max_left _ _).trans hx)) (d₂ x ((le_max_right _ _).trans hx))).symm

theorem dec₀.clm {g : Plane → E} (h : dec₀ α δ g) (L : E →L[ℝ] F) : dec₀ α δ fun x => L (g x) := by
  obtain ⟨C,T,hC,hT,H⟩ := h
  refine ⟨‖L‖*C,T,by positivity,hT,fun a ha x y hx hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := H a ha x y hx hy
  constructor
  · exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_eq (by ring))
  · rw [← map_sub]
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_eq (by ring))

theorem dec.clm {k : ℕ} {g : Plane → E} (h : dec α k δ g) (L : E →L[ℝ] F) : dec α k δ fun x => L (g x) := by
  induction k generalizing E F with
  | zero => exact dec₀.clm h L
  | succ k ih =>
    obtain ⟨h₀,⟨T,d⟩,h₁⟩ := h
    refine ⟨h₀.clm L,⟨T,fun x hx => L.differentiableAt.comp x (d x hx)⟩,
      (ih h₁ (ContinuousLinearMap.compL ℝ Plane E F L)).congr (T := T) fun x hx => ?_⟩
    exact ((L.hasFDerivAt.comp x (d x hx).hasFDerivAt).fderiv).symm

theorem dec.neg {k : ℕ} {g : Plane → E} (h : dec α k δ g) : dec α k δ fun x => -g x := by
  simpa using h.clm (-ContinuousLinearMap.id ℝ E)

theorem dec.sub {k : ℕ} {f g : Plane → E} (hf : dec α k δ f) (hg : dec α k δ g) : dec α k δ fun x => f x-g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem dec₀_const (hα : 0 < α) (e : E) : dec₀ α 0 fun _ : Plane => e :=
  ⟨‖e‖,0,norm_nonneg _,le_rfl,fun a _ x y _ _ => by
    simp only [zero_mul,neg_zero,Real.exp_zero,mul_one,sub_self,norm_zero]
    exact ⟨le_rfl,by positivity⟩⟩

theorem dec_zero (hα : 0 < α) (k : ℕ) (δ : ℝ) : dec α k δ fun _ : Plane => (0 : E) := by
  induction k generalizing E with
  | zero => exact ⟨0,0,le_rfl,le_rfl,fun a _ x y _ _ => by simp⟩
  | succ k ih =>
    refine ⟨⟨0,0,le_rfl,le_rfl,fun a _ x y _ _ => by simp⟩,⟨0,fun x _ => differentiableAt_const _⟩,ih.congr (T := 0) fun x _ => ?_⟩
    simp

theorem dec_const (hα : 0 < α) (k : ℕ) (e : E) : dec α k 0 fun _ : Plane => e := by
  cases k with
  | zero => exact dec₀_const hα e
  | succ k =>
    refine ⟨dec₀_const hα e,⟨0,fun x _ => differentiableAt_const _⟩,(dec_zero hα k 0).congr (T := 0) fun x _ => ?_⟩
    simp

theorem dec₀.bilin {f : Plane → E} {g : Plane → F} (hf : dec₀ α δ f) (hg : dec₀ α ε g) (B : E →L[ℝ] F →L[ℝ] G) :
    dec₀ α (δ+ε) fun x => B (f x) (g x) := by
  obtain ⟨C₁,T₁,c₁,t₁,H₁⟩ := hf
  obtain ⟨C₂,T₂,c₂,t₂,H₂⟩ := hg
  refine ⟨2*‖B‖*C₁*C₂,max T₁ T₂,by positivity,t₁.trans (le_max_left _ _),fun a ha x y hx hy => ?_⟩
  obtain ⟨p₁,q₁⟩ := H₁ a ((le_max_left _ _).trans ha) x y hx hy
  obtain ⟨p₂,q₂⟩ := H₂ a ((le_max_right _ _).trans ha) x y hx hy
  have p₂' := (H₂ a ((le_max_right _ _).trans ha) y x hy hx).1
  have e : Real.exp (-((δ+ε)*a)) = Real.exp (-(δ*a))*Real.exp (-(ε*a)) := by rw [← Real.exp_add]; ring_nf
  rw [e]
  set u := Real.exp (-(δ*a))
  set w := Real.exp (-(ε*a))
  have u0 : 0 < u := Real.exp_pos _
  have w0 : 0 < w := Real.exp_pos _
  have r0 : 0 ≤ dist x y^α := by positivity
  constructor
  · calc ‖B (f x) (g x)‖ ≤ ‖B‖*‖f x‖*‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖*(C₁*u)*(C₂*w) := by gcongr
      _ ≤ 2*(‖B‖*(C₁*u)*(C₂*w)) := by linarith [show 0 ≤ ‖B‖*(C₁*u)*(C₂*w) by positivity]
      _ = _ := by ring
  · have s : B (f x) (g x)-B (f y) (g y) = B (f x) (g x-g y)+B (f x-f y) (g y) := by simp only [map_sub,sub_apply]; abel
    rw [s]
    calc _ ≤ ‖B‖*‖f x‖*‖g x-g y‖+‖B‖*‖f x-f y‖*‖g y‖ := (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
      _ ≤ ‖B‖*(C₁*u)*(C₂*w*dist x y^α)+‖B‖*(C₁*u*dist x y^α)*(C₂*w) := by gcongr
      _ = _ := by ring

theorem dec.bilin {k : ℕ} {f : Plane → E} {g : Plane → F} (hf : dec α k δ f) (hg : dec α k ε g) (B : E →L[ℝ] F →L[ℝ] G) :
    dec α k (δ+ε) fun x => B (f x) (g x) := by
  induction k generalizing E F G with
  | zero => exact dec₀.bilin hf hg B
  | succ k ih =>
    have f' := hf.lower
    have g' := hg.lower
    obtain ⟨a₀,⟨T₁,d₁⟩,a₁⟩ := hf
    obtain ⟨b₀,⟨T₂,d₂⟩,b₁⟩ := hg
    have D (x : Plane) (hx : max T₁ T₂ ≤ x.1) :=
      B.hasFDerivAt_of_bilinear (d₁ x ((le_max_left _ _).trans hx)).hasFDerivAt (d₂ x ((le_max_right _ _).trans hx)).hasFDerivAt
    exact ⟨a₀.bilin b₀ B,⟨_,fun x hx => (D x hx).differentiableAt⟩,
      ((ih f' b₁ (B.precompR Plane)).add (ih a₁ g' (B.precompL Plane))).congr fun x hx => (D x hx).fderiv.symm⟩

/-- Pointwise bounds of a function and its derivative give the bound in `C^{0,α}`. -/
theorem dec₀_of_deriv (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1) {g : Plane → E} {C T : ℝ} (d : ∀ x : Plane, T ≤ x.1 → DifferentiableAt ℝ g x)
    (h₀ : ∀ x : Plane, T ≤ x.1 → ‖g x‖ ≤ C*Real.exp (-(δ*x.1))) (h₁ : ∀ x : Plane, T ≤ x.1 → ‖fderiv ℝ g x‖ ≤ C*Real.exp (-(δ*x.1))) :
    dec₀ α δ g := by
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h₀ (T,0) le_rfl)) (Real.exp_pos _)
  refine ⟨2*C,max T 0,by positivity,le_max_right _ _,fun a ha x y hx hy => ?_⟩
  have hT := (le_max_left T 0).trans ha
  have m (z : Plane) (hz : a ≤ z.1) : C*Real.exp (-(δ*z.1)) ≤ C*Real.exp (-(δ*a)) := by gcongr
  set u := C*Real.exp (-(δ*a)) with hu
  have u0 : 0 ≤ u := by positivity
  have b₁ := (h₀ x (hT.trans hx)).trans (m x hx)
  have b₂ := (h₀ y (hT.trans hy)).trans (m y hy)
  refine ⟨by linarith,?_⟩
  have cv : Convex ℝ {z : Plane | a ≤ z.1} := convex_halfSpace_ge (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear a
  rcases le_total (dist x y) 1 with h | h
  · have l := cv.norm_image_sub_le_of_norm_fderiv_le (f := g) (C := u) (fun z hz => d z (hT.trans hz))
      (fun z hz => (h₁ z (hT.trans hz)).trans (m z hz)) hy hx
    rw [← dist_eq_norm x y] at l
    have p : dist x y ≤ dist x y^α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h hα.le hα1
    calc _ ≤ u*dist x y := l
      _ ≤ u*dist x y^α := mul_le_mul_of_nonneg_left p u0
      _ ≤ 2*C*Real.exp (-(δ*a))*dist x y^α := by
        have : 0 ≤ u*dist x y^α := by positivity
        rw [mul_assoc 2 C,← hu,mul_assoc 2 u]
        linarith
  · have p : 1 ≤ dist x y^α := Real.one_le_rpow h hα.le
    calc _ ≤ ‖g x‖+‖g y‖ := norm_sub_le _ _
      _ ≤ 2*u := by linarith
      _ ≤ 2*u*dist x y^α := le_mul_of_one_le_right (by positivity) p
      _ = _ := by rw [hu]; ring


theorem dec.le {k j : ℕ} {g : Plane → E} (h : dec α k δ g) (hj : j ≤ k) : dec α j δ g := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact h
  | succ k ih =>
    rcases Nat.lt_or_ge j (k+1) with l | l
    · exact ih h.lower (by omega)
    · obtain rfl : j = k+1 := by omega
      exact h

theorem dec₀.small {g : Plane → E} (h : dec₀ α δ g) (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) : ∃ T, 0 ≤ T ∧ ∀ x : Plane, T ≤ x.1 → ‖g x‖ < r := by
  obtain ⟨C,T,hC,hT,H⟩ := h
  have l : Tendsto (fun a : ℝ => C*Real.exp (-(δ*a))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul C
    simpa using this
  obtain ⟨T₁,h₁⟩ := eventually_atTop.mp (l.eventually_lt_const hr)
  refine ⟨max T T₁,hT.trans (le_max_left _ _),fun x hx => ?_⟩
  exact ((H x.1 ((le_max_left _ _).trans hx) x x le_rfl le_rfl).1).trans_lt (h₁ x.1 ((le_max_right _ _).trans hx))

/-- A bounded Lipschitz change of the coordinates. -/
def tame (h : Plane → Plane) : Prop := ∃ L T : ℝ, 0 ≤ L ∧ 0 ≤ T ∧ ∀ x y : Plane, T ≤ x.1 → T ≤ y.1 → ‖h x‖ ≤ L ∧ ‖h x-h y‖ ≤ L*‖x-y‖

theorem dec₀.comp (hα : 0 < α) {g : Plane → E} (hg : dec₀ α δ g) {h : Plane → Plane} (ht : tame h) : dec₀ α δ fun x => g (x+h x) := by
  obtain ⟨C,T,hC,hT,H⟩ := hg
  obtain ⟨L,T₁,hL,hT₁,K⟩ := ht
  refine ⟨C*Real.exp (δ*L)*(1+(1+L)^α),max (T+L) T₁,by positivity,hT₁.trans (le_max_right _ _),fun a ha x y hx hy => ?_⟩
  have a₁ := (le_max_left _ _).trans ha
  have a₂ := (le_max_right _ _).trans ha
  obtain ⟨b₁,b₂⟩ := K x y (a₂.trans hx) (a₂.trans hy)
  have b₃ := (K y x (a₂.trans hy) (a₂.trans hx)).1
  have mem {z : Plane} (hz : a ≤ z.1) (b : ‖h z‖ ≤ L) : a-L ≤ (z+h z).1 := by
    have := (abs_le.mp ((norm_fst_le (h z)).trans b)).1
    rw [Prod.fst_add]; linarith
  obtain ⟨p,q⟩ := H (a-L) (by linarith) (x+h x) (y+h y) (mem hx b₁) (mem hy b₃)
  have e : C*Real.exp (-(δ*(a-L))) = C*Real.exp (δ*L)*Real.exp (-(δ*a)) := by rw [mul_assoc,← Real.exp_add]; ring_nf
  rw [e] at p q
  have P : 0 ≤ C*Real.exp (δ*L)*Real.exp (-(δ*a)) := by positivity
  have Q : 0 ≤ (1+L)^α := by positivity
  constructor
  · calc _ ≤ C*Real.exp (δ*L)*Real.exp (-(δ*a)) := p
      _ ≤ C*Real.exp (δ*L)*Real.exp (-(δ*a))*(1+(1+L)^α) := le_mul_of_one_le_right P (by linarith)
      _ = _ := by ring
  · have d : dist (x+h x) (y+h y) ≤ (1+L)*dist x y := by
      rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm]
      exact (norm_add_le _ _).trans (by linarith)
    have d' : dist (x+h x) (y+h y)^α ≤ (1+L)^α*dist x y^α := by
      rw [← Real.mul_rpow (by positivity) dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg d hα.le
    calc _ ≤ C*Real.exp (δ*L)*Real.exp (-(δ*a))*((1+L)^α*dist x y^α) := q.trans (mul_le_mul_of_nonneg_left d' P)
      _ ≤ C*Real.exp (δ*L)*Real.exp (-(δ*a))*((1+(1+L)^α)*dist x y^α) := by gcongr; linarith
      _ = _ := by ring

/-- Change of the coordinates. -/
theorem dec.comp (hα : 0 < α) {k : ℕ} {g : Plane → E} (hg : dec α k δ g) {h : Plane → Plane} (ht : tame h) (hh : dec α k 0 h) :
    dec α k δ fun x => g (x+h x) := by
  induction k generalizing E with
  | zero => exact dec₀.comp hα hg ht
  | succ k ih =>
    have h' := hh.lower
    obtain ⟨g₀,⟨T,d⟩,g₁⟩ := hg
    obtain ⟨-,⟨T₁,d₁⟩,h₁⟩ := hh
    obtain ⟨L,T₂,hL,-,K⟩ := id ht
    have D (x : Plane) (hx : max (T+L) (max T₁ T₂) ≤ x.1) : HasFDerivAt (fun x => g (x+h x))
        ((fderiv ℝ g (x+h x)).comp (ContinuousLinearMap.id ℝ Plane+fderiv ℝ h x)) x := by
      have a₁ := (le_max_left _ _).trans hx
      have a₂ := ((le_max_left _ _).trans (le_max_right (T+L) _)).trans hx
      have a₃ := ((le_max_right _ _).trans (le_max_right (T+L) _)).trans hx
      have m : T ≤ (x+h x).1 := by
        have := (abs_le.mp ((norm_fst_le (h x)).trans (K x x a₃ a₃).1)).1
        rw [Prod.fst_add]; linarith
      exact (d _ m).hasFDerivAt.comp x ((hasFDerivAt_id x).add (d₁ x a₂).hasFDerivAt)
    refine ⟨g₀.comp hα ht,⟨_,fun x hx => (D x hx).differentiableAt⟩,?_⟩
    have p := ih g₁ h'
    have q := p.bilin h₁ (ContinuousLinearMap.compL ℝ Plane Plane E)
    rw [add_zero] at q
    refine (p.add q).congr (T := max (T+L) (max T₁ T₂)) fun x hx => ?_
    rw [(D x hx).fderiv,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_id]
    rfl

/-- Smooth functions which vanish at zero. -/
theorem dec.smooth (hα : 0 < α) (hδ : 0 < δ) {k : ℕ} {g : Plane → E} (hg : dec α k δ g) {Φ : E → F} (hΦ : ContDiffAt ℝ ∞ Φ 0) (h0 : Φ 0 = 0) :
    dec α k δ fun x => Φ (g x) := by
  have base {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} (hg : dec₀ α δ g) (hΦ : ContDiffAt ℝ ∞ Φ 0) (h0 : Φ 0 = 0) :
      dec₀ α δ fun x => Φ (g x) := by
    obtain ⟨K,t,ht,lip⟩ := (hΦ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ht
    obtain ⟨T₁,-,sm⟩ := hg.small hδ hr
    obtain ⟨C,T,hC,hT,H⟩ := hg
    refine ⟨K*C,max T T₁,by positivity,hT.trans (le_max_left _ _),fun a ha x y hx hy => ?_⟩
    have a₁ := (le_max_right _ _).trans ha
    have m {z : Plane} (hz : a ≤ z.1) : g z ∈ t := sub (by rw [mem_ball_zero_iff]; exact sm z (a₁.trans hz))
    obtain ⟨p,q⟩ := H a ((le_max_left _ _).trans ha) x y hx hy
    have K0 : (0:ℝ) ≤ K := K.2
    constructor
    · have := lip.dist_le_mul (g x) (m hx) 0 (mem_of_mem_nhds ht)
      rw [h0,dist_zero_right,dist_zero_right] at this
      exact this.trans ((mul_le_mul_of_nonneg_left p K0).trans_eq (by ring))
    · have := lip.dist_le_mul (g x) (m hx) (g y) (m hy)
      rw [dist_eq_norm,dist_eq_norm] at this
      exact this.trans ((mul_le_mul_of_nonneg_left q K0).trans_eq (by ring))
  induction k generalizing F with
  | zero => exact base hg hΦ h0
  | succ k ih =>
    have g' := hg.lower
    obtain ⟨g₀,⟨T,d⟩,g₁⟩ := hg
    have ev : ∀ᶠ e in 𝓝 (0:E), DifferentiableAt ℝ Φ e := by
      filter_upwards [(hΦ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with e he using he.differentiableAt (by simp)
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ev
    obtain ⟨T₁,-,sm⟩ := g₀.small hδ hr
    have D (x : Plane) (hx : max T T₁ ≤ x.1) : HasFDerivAt (fun x => Φ (g x)) ((fderiv ℝ Φ (g x)).comp (fderiv ℝ g x)) x := by
      have m : DifferentiableAt ℝ Φ (g x) := sub (by rw [mem_ball_zero_iff]; exact sm x ((le_max_right _ _).trans hx))
      exact m.hasFDerivAt.comp x (d x ((le_max_left _ _).trans hx)).hasFDerivAt
    refine ⟨base g₀ hΦ h0,⟨_,fun x hx => (D x hx).differentiableAt⟩,?_⟩
    have p := ih g' (Φ := fun e => fderiv ℝ Φ e-fderiv ℝ Φ 0) ((hΦ.fderiv_right (by simp)).sub contDiffAt_const) (sub_self _)
    have q := (p.bilin g₁ (ContinuousLinearMap.compL ℝ Plane E F)).mono (ε := δ) (by linarith)
    refine ((g₁.clm (ContinuousLinearMap.compL ℝ Plane E F (fderiv ℝ Φ 0))).add q).congr (T := max T T₁) fun x hx => ?_
    rw [(D x hx).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp

/-! ### The inverse of `id + g` -/

theorem inverse_exists {g : Plane → Plane} {T : ℝ} (d : ∀ x : Plane, T ≤ x.1 → DifferentiableAt ℝ g x)
    (b₀ : ∀ x : Plane, T ≤ x.1 → ‖g x‖ ≤ 1) (b₁ : ∀ x : Plane, T ≤ x.1 → ‖fderiv ℝ g x‖ ≤ 1/2) :
    (∀ x y : Plane, T ≤ x.1 → T ≤ y.1 → ‖g x-g y‖ ≤ 1/2*‖x-y‖) ∧
      ∀ y : Plane, T+1 ≤ y.1 → ∃ x : Plane, T ≤ x.1 ∧ x+g x = y := by
  have cv : Convex ℝ {z : Plane | T ≤ z.1} := convex_halfSpace_ge (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear T
  have lip : ∀ x y : Plane, T ≤ x.1 → T ≤ y.1 → ‖g x-g y‖ ≤ 1/2*‖x-y‖ := fun x y hx hy =>
    cv.norm_image_sub_le_of_norm_fderiv_le (f := g) (fun z hz => d z hz) (fun z hz => b₁ z hz) hy hx
  refine ⟨lip,fun y hy => ?_⟩
  have mem {x : Plane} (hx : x ∈ closedBall y 1) : T ≤ x.1 := by
    rw [mem_closedBall,dist_eq_norm] at hx
    have := (abs_le.mp ((norm_fst_le (x-y)).trans hx)).1
    rw [Prod.fst_sub] at this
    linarith
  have maps : MapsTo (fun x => y-g x) (closedBall y 1) (closedBall y 1) := fun x hx => by
    rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg]
    exact b₀ x (mem hx)
  have con : ContractingWith (1/2) (maps.restrict (fun x => y-g x) _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have := lip a.1 b.1 (mem a.2) (mem b.2)
    simp only [Subtype.dist_eq,MapsTo.val_restrict_apply,dist_eq_norm,sub_sub_sub_cancel_left]
    rw [norm_sub_rev (g b.1)]
    simpa using this
  obtain ⟨x,hx,fix,-⟩ := con.exists_fixedPoint' isClosed_closedBall.isComplete maps (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  refine ⟨x,mem hx,?_⟩
  have fix' : y-g x = x := fix
  nth_rewrite 1 [← fix']
  abel

/-- **The inverse of `id + g`** for `g` in the class of positive order. The inverse is unique on the half plane. -/
theorem dec_inverse (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) {k : ℕ} {g : Plane → Plane} (hg : dec α (k+1) δ g) :
    ∃ (h : Plane → Plane) (T : ℝ), dec α (k+1) δ h ∧ tame h ∧ (∀ y : Plane, T ≤ y.1 → y+h y+g (y+h y) = y) ∧
      ∀ x y : Plane, T ≤ x.1 → T ≤ y.1 → x+g x = y → x = y+h y := by
  classical
  obtain ⟨g₀,⟨T₁,d⟩,g₁⟩ := id hg
  obtain ⟨T₂,h₂,s₂⟩ := g₀.small hδ one_pos
  obtain ⟨T₃,-,s₃⟩ := g₁.zero.small hδ (show (0:ℝ) < 1/2 by norm_num)
  let T := max T₁ (max T₂ T₃)
  have t₁ : T₁ ≤ T := le_max_left _ _
  have t₂ : T₂ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have t₃ : T₃ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have T0 : 0 ≤ T := h₂.trans t₂
  obtain ⟨lip,ex⟩ := inverse_exists (fun x hx => d x (t₁.trans hx)) (fun x hx => (s₂ x (t₂.trans hx)).le) fun x hx => (s₃ x (t₃.trans hx)).le
  let H : Plane → Plane := fun y => if hy : T+1 ≤ y.1 then (ex y hy).choose else y
  have sp (y : Plane) (hy : T+1 ≤ y.1) : T ≤ (H y).1 ∧ H y+g (H y) = y := by
    simp only [H,dite_eq_left hy]
    exact (ex y hy).choose_spec
  let h : Plane → Plane := fun y => H y-y
  have eH (y : Plane) : y+h y = H y := add_sub_cancel _ _
  have eh (y : Plane) (hy : T+1 ≤ y.1) : h y = -g (H y) := by
    have := (sp y hy).2
    calc h y = H y-(H y+g (H y)) := by rw [this]
      _ = _ := by abel
  have uniq (x x' : Plane) (hx : T ≤ x.1) (hx' : T ≤ x'.1) : ‖x-x'‖ ≤ 2*‖(x+g x)-(x'+g x')‖ := by
    have l := lip x x' hx hx'
    have : x-x' = ((x+g x)-(x'+g x'))-(g x-g x') := by abel
    have n := norm_sub_le ((x+g x)-(x'+g x')) (g x-g x')
    rw [← this] at n
    linarith
  have hlip (y y' : Plane) (hy : T+1 ≤ y.1) (hy' : T+1 ≤ y'.1) : ‖H y-H y'‖ ≤ 2*‖y-y'‖ := by
    have := uniq _ _ (sp y hy).1 (sp y' hy').1
    rwa [(sp y hy).2,(sp y' hy').2] at this
  have ht : tame h := by
    refine ⟨1,T+1,zero_le_one,by linarith,fun y y' hy hy' => ⟨?_,?_⟩⟩
    · rw [eh y hy,norm_neg]; exact (s₂ _ (t₂.trans (sp y hy).1)).le
    · rw [eh y hy,eh y' hy',neg_sub_neg,norm_sub_rev]
      linarith [lip _ _ (sp y hy).1 (sp y' hy').1,hlip y y' hy hy']
  have D (y : Plane) (hy : T+2 ≤ y.1) : HasFDerivAt h (Ring.inverse (1+fderiv ℝ g (y+h y))-1) y := by
    have hy₁ : T+1 ≤ y.1 := by linarith
    have nb : {z : Plane | T+1 ≤ z.1} ∈ 𝓝 y := half_nhds (by linarith)
    have cH : ContinuousAt H y := by
      rw [Metric.continuousAt_iff]
      intro e he
      obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp nb
      refine ⟨min r (e/2),by positivity,fun {z} hz => ?_⟩
      have := hlip z y (sub (hz.trans_le (min_le_left _ _))) hy₁
      rw [dist_eq_norm] at hz ⊢
      linarith [hz.trans_le (min_le_right _ _)]
    rw [eH]
    set A := fderiv ℝ g (H y) with hA
    have nA : ‖-A‖ < 1 := by rw [norm_neg]; linarith [s₃ _ (t₃.trans (sp y hy₁).1)]
    let u : (Plane →L[ℝ] Plane)ˣ := Units.oneSub (-A) nA
    have eu : (u : Plane →L[ℝ] Plane) = 1+A := by simp [u]
    let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.unitsEquiv ℝ Plane u
    have ee : (e : Plane →L[ℝ] Plane) = 1+A := by rw [← eu]; rfl
    have es : (e.symm : Plane →L[ℝ] Plane) = Ring.inverse (1+A) := by rw [← eu,Ring.inverse_unit]; rfl
    have dG : HasFDerivAt (fun x => x+g x) (e : Plane →L[ℝ] Plane) (H y) := by
      rw [ee]; exact (hasFDerivAt_id _).add (d _ (t₁.trans (sp y hy₁).1)).hasFDerivAt
    have dH := HasFDerivAt.of_local_left_inverse cH dG (by filter_upwards [nb] with z hz using (sp z hz).2)
    rw [es] at dH
    exact dH.sub (hasFDerivAt_id y)
  have h₀ : dec₀ α δ h := by
    refine dec₀.congr (dec.neg (k := 0) (g₀.comp hα ht)) (T := T+1) fun y hy => ?_
    rw [eH,eh y hy]
  have sm : ContDiffAt ℝ ∞ (fun A : Plane →L[ℝ] Plane => Ring.inverse (1+A)-1) 0 := by
    have r : ContDiffAt ℝ ∞ (Ring.inverse : (Plane →L[ℝ] Plane) → _) (1+0) := by
      rw [add_zero]; exact contDiffAt_ringInverse ℝ (1 : (Plane →L[ℝ] Plane)ˣ)
    exact (r.comp (0 : Plane →L[ℝ] Plane) (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  have main : ∀ j ≤ k+1, dec α j δ h := by
    intro j
    induction j with
    | zero => exact fun _ => h₀
    | succ j ih =>
      intro hj
      have p := (g₁.le (show j ≤ k by omega)).comp hα ht ((ih (by omega)).mono hδ.le)
      exact ⟨h₀,⟨T+2,fun y hy => (D y hy).differentiableAt⟩,
        (p.smooth hα hδ sm (by simp)).congr (T := T+2) fun y hy => (D y hy).fderiv.symm⟩
  refine ⟨h,T+1,main _ le_rfl,ht,fun y hy => by rw [eH]; exact (sp y hy).2,fun x y hx hy e => ?_⟩
  have := uniq x (H y) (by linarith) (sp y hy).1
  rw [e,(sp y hy).2,sub_self,norm_zero,mul_zero] at this
  rw [eH]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

omit [NormedSpace ℝ E] in
theorem dec₀.continuousAt (hα : 0 < α) {g : Plane → E} (h : dec₀ α δ g) :
    ∃ T, ∀ x : Plane, T ≤ x.1 → ContinuousAt g x := by
  obtain ⟨C,T,hC,-,b⟩ := h
  refine ⟨T+1,fun x hx => ?_⟩
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun y : Plane => C*Real.exp (-(δ*T))*dist y x^α) (𝓝 x) (𝓝 0) := by
    have c : Continuous fun y : Plane => C*Real.exp (-(δ*T))*dist y x^α :=
      continuous_const.mul ((continuous_id.dist continuous_const).rpow_const fun _ => .inr hα.le)
    simpa [Real.zero_rpow hα.ne'] using c.tendsto x
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [half_nhds hx] with y hy using (b T le_rfl y x hy (by linarith)).2

/-- A function of the class `C^{k,α}` is `C^k` near infinity. -/
theorem dec.contDiffAt (hα : 0 < α) {k : ℕ} {g : Plane → E} (h : dec α k δ g) :
    ∃ T, ∀ x : Plane, T ≤ x.1 → ContDiffAt ℝ k g x := by
  induction k generalizing E with
  | zero =>
    obtain ⟨T,c⟩ := dec₀.continuousAt hα h
    refine ⟨T+1,fun x hx => ?_⟩
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,half_nhds hx,fun y hy => (c y hy).continuousWithinAt⟩
  | succ k ih =>
    obtain ⟨-,⟨T₁,d⟩,h₁⟩ := h
    obtain ⟨T₂,c⟩ := ih h₁
    refine ⟨max T₂ (T₁+1),fun x hx => ?_⟩
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fderiv ℝ g,⟨_,half_nhds ((le_max_right _ _).trans hx),fun y hy => (d y hy).hasFDerivAt⟩,c x ((le_max_left _ _).trans hx)⟩

end SteklovLean.Realization.Flux.EndDecay
