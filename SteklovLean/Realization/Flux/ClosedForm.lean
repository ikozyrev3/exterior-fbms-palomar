module

public import SteklovLean.Realization.Flux.CapPairing

@[expose] public section

/-!
# Closed forms on a part of the half cylinder

`P dθ + Q dt` is closed on a region `E` of the half plane `t ≥ t₀` that contains with a point everything above it, up to the
level `T`. Then it has an explicit primitive, given by the segment up to the level `T` and the segment on that level. The integral
over a curve in `E` is the difference of the primitive at its end points, also if the curve ends on the edge `t = t₀`. If the form
vanishes along the edge outside finitely many disjoint intervals, the integral over a period on the level `T` is the sum of the
jumps of the primitive over the intervals. This replaces the theorem of Stokes on a sheet with half disks removed.
-/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

namespace SteklovLean.Realization.Flux
open Filter MeasureTheory Set Topology intervalIntegral
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ

/-- The rectangles of `E` that reach up to the level `T`. -/
structure closedForm (E : Set Plane) (P Q : Plane → ℝ) (T : ℝ) : Prop where
  up : ∀ x ∈ E, ∀ t, x.1 ≤ t → ((t,x.2) : Plane) ∈ E
  contP : ContinuousOn P E
  contQ : ContinuousOn Q E
  rect : ∀ t θ₁ θ₂, t ≤ T → θ₁ ≤ θ₂ → Icc t T ×ˢ Icc θ₁ θ₂ ⊆ E → rectFlux P Q t θ₁ T θ₂ = 0

/-- The primitive. -/
def primitive (P Q : Plane → ℝ) (T : ℝ) (x : Plane) : ℝ := (∫ s in (0:ℝ)..x.2, P (T,s))-∫ s in x.1..T, Q (s,x.2)

variable {E : Set Plane} {P Q : Plane → ℝ} {T : ℝ}

theorem closedForm.vertical (h : closedForm E P Q T) {x : Plane} (hx : x ∈ E) {t : ℝ} (ht : x.1 ≤ t) :
    IntervalIntegrable (fun s => Q (s,x.2)) volume x.1 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht]
  exact h.contQ.comp (by fun_prop) fun s hs => h.up x hx s hs.1

/-- The step in the direction of the axis. -/
theorem closedForm.step_up (h : closedForm E P Q T) {t t' θ : ℝ} (hx : ((t,θ) : Plane) ∈ E) (hy : ((t',θ) : Plane) ∈ E)
    (ht : t ≤ T) (ht' : t' ≤ T) :
    primitive P Q T (t',θ)-primitive P Q T (t,θ) = ∫ s in t..t', Q (s,θ) := by
  have a := h.vertical hx ht
  have b := h.vertical hy ht'
  unfold primitive
  have c := intervalIntegral.integral_add_adjacent_intervals (a.trans b.symm) b
  simp only at a b c ⊢
  linarith

/-- The step in the direction of the angle, under a rectangle. -/
theorem closedForm.step_side (h : closedForm E P Q T) (level : ∀ θ, ((T,θ) : Plane) ∈ E) {t θ₁ θ₂ : ℝ} (ht : t ≤ T)
    (sub : ∀ s ∈ uIcc θ₁ θ₂, ((t,s) : Plane) ∈ E) :
    primitive P Q T (t,θ₂)-primitive P Q T (t,θ₁) = ∫ s in θ₁..θ₂, P (t,s) := by
  have iT (a b : ℝ) : IntervalIntegrable (fun s => P (T,s)) volume a b :=
    (h.contP.comp_continuous (by fun_prop) level).intervalIntegrable a b
  have key {a b : ℝ} (hab : a ≤ b) (sub : ∀ s ∈ Icc a b, ((t,s) : Plane) ∈ E) :
      primitive P Q T (t,b)-primitive P Q T (t,a) = ∫ s in a..b, P (t,s) := by
    have r := h.rect t a b ht hab fun y hy => h.up (t,y.2) (sub _ hy.2) y.1 hy.1.1
    have c := intervalIntegral.integral_interval_sub_left (iT 0 b) (iT 0 a)
    unfold rectFlux at r
    unfold primitive
    simp only at c ⊢
    linarith
  rcases le_total θ₁ θ₂ with hab | hab
  · exact key hab fun s hs => sub s (by rwa [uIcc_of_le hab])
  · have := key hab fun s hs => sub s (by rwa [uIcc_of_ge hab])
    rw [intervalIntegral.integral_symm]
    linarith

/-- **The primitive is differentiable within the half plane**, also at the edge. -/
theorem closedForm.hasFDerivWithinAt (h : closedForm E P Q T) (level : ∀ θ, ((T,θ) : Plane) ∈ E) {t₀ : ℝ} {x : Plane}
    (hx : t₀ ≤ x.1) (hT : x.1 < T) (nh : E ∈ 𝓝[upperHalf t₀] x) :
    HasFDerivWithinAt (primitive P Q T) (Q x • ContinuousLinearMap.fst ℝ ℝ ℝ+P x • ContinuousLinearMap.snd ℝ ℝ ℝ) (upperHalf t₀) x := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro e he
  have xE : x ∈ E := mem_of_mem_nhdsWithin hx nh
  have cP : ContinuousWithinAt P (upperHalf t₀) x := (h.contP x xE).mono_of_mem_nhdsWithin nh
  have cQ : ContinuousWithinAt Q (upperHalf t₀) x := (h.contQ x xE).mono_of_mem_nhdsWithin nh
  have ev : ∀ᶠ y in 𝓝[upperHalf t₀] x, y ∈ E ∧ |P y-P x| ≤ e/2 ∧ |Q y-Q x| ≤ e/2 := by
    filter_upwards [nh,cP.eventually (Metric.closedBall_mem_nhds _ (half_pos he)),
      cQ.eventually (Metric.closedBall_mem_nhds _ (half_pos he))] with y a b c
    exact ⟨a,by simpa [Real.dist_eq] using b,by simpa [Real.dist_eq] using c⟩
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhdsWithin_iff.mp ev
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (lt_min hr (sub_pos.mpr hT)))] with y hy yb
  have yb' : ‖y-x‖ < min r (T-x.1) := by rwa [Metric.mem_ball,dist_eq_norm] at yb
  have n₁ : |y.1-x.1| ≤ ‖y-x‖ := norm_fst_le (y-x)
  have n₂ : |y.2-x.2| ≤ ‖y-x‖ := norm_snd_le (y-x)
  have yT : y.1 ≤ T := by linarith [le_abs_self (y.1-x.1),min_le_right r (T-x.1)]
  have mem (z : Plane) (z0 : t₀ ≤ z.1) (z₁ : |z.1-x.1| ≤ ‖y-x‖) (z₂ : |z.2-x.2| ≤ ‖y-x‖) :
      z ∈ E ∧ |P z-P x| ≤ e/2 ∧ |Q z-Q x| ≤ e/2 := by
    refine ball ⟨?_,z0⟩
    rw [Metric.mem_ball,dist_eq_norm]
    exact (max_le z₁ z₂ : ‖z-x‖ ≤ ‖y-x‖).trans_lt (yb'.trans_le (min_le_left _ _))
  have between {a b s : ℝ} (hs : s ∈ uIcc a b) : |s-a| ≤ |b-a| := abs_sub_left_of_mem_uIcc hs
  have side (s : ℝ) (hs : s ∈ uIcc x.2 y.2) := mem (y.1,s) hy n₁ ((between hs).trans n₂)
  have up (s : ℝ) (hs : s ∈ uIcc x.1 y.1) := mem (s,x.2) ((le_min hx hy).trans hs.1) ((between hs).trans n₁) (by simp)
  have e₁ := h.step_side level yT fun s hs => (side s hs).1
  have e₂ := h.step_up (t := x.1) (t' := y.1) (θ := x.2) xE (up y.1 right_mem_uIcc).1 hT.le yT
  have i₁ : IntervalIntegrable (fun s => P (y.1,s)) volume x.2 y.2 :=
    (h.contP.comp (by fun_prop) fun s hs => (side s hs).1).intervalIntegrable
  have i₂ : IntervalIntegrable (fun s => Q (s,x.2)) volume x.1 y.1 :=
    (h.contQ.comp (by fun_prop) fun s hs => (up s hs).1).intervalIntegrable
  have b₁ : |(∫ s in x.2..y.2, P (y.1,s))-(y.2-x.2)*P x| ≤ e/2*|y.2-x.2| := by
    have : (∫ s in x.2..y.2, P (y.1,s))-(y.2-x.2)*P x = ∫ s in x.2..y.2, (P (y.1,s)-P x) := by
      rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const]; simp
    rw [this]
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const fun s hs => (side s (uIoc_subset_uIcc hs)).2.1
  have b₂ : |(∫ s in x.1..y.1, Q (s,x.2))-(y.1-x.1)*Q x| ≤ e/2*|y.1-x.1| := by
    have : (∫ s in x.1..y.1, Q (s,x.2))-(y.1-x.1)*Q x = ∫ s in x.1..y.1, (Q (s,x.2)-Q x) := by
      rw [intervalIntegral.integral_sub i₂ intervalIntegrable_const]; simp
    rw [this]
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const fun s hs => (up s (uIoc_subset_uIcc hs)).2.2
  have eq : primitive P Q T y-primitive P Q T x-(Q x • ContinuousLinearMap.fst ℝ ℝ ℝ+P x • ContinuousLinearMap.snd ℝ ℝ ℝ) (y-x) =
      ((∫ s in x.2..y.2, P (y.1,s))-(y.2-x.2)*P x)+((∫ s in x.1..y.1, Q (s,x.2))-(y.1-x.1)*Q x) := by
    rw [← e₁,← e₂]
    simp
    ring
  rw [eq,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  have := mul_le_mul_of_nonneg_left n₁ (half_pos he).le
  have := mul_le_mul_of_nonneg_left n₂ (half_pos he).le
  linarith

/-- **The integral of the form over a curve.** -/
theorem closedForm.curve (h : closedForm E P Q T) (level : ∀ θ, ((T,θ) : Plane) ∈ E) {t₀ α β : ℝ} (hαβ : α ≤ β) {γ γ' : ℝ → Plane}
    (good : ∀ φ ∈ Icc α β, t₀ ≤ (γ φ).1 ∧ (γ φ).1 < T ∧ E ∈ 𝓝[upperHalf t₀] (γ φ)) (cont : ContinuousOn γ (Icc α β))
    (der : ∀ φ ∈ Ioo α β, HasDerivAt γ (γ' φ) φ)
    (int : IntervalIntegrable (fun φ => Q (γ φ)*(γ' φ).1+P (γ φ)*(γ' φ).2) volume α β) :
    ∫ φ in α..β, (Q (γ φ)*(γ' φ).1+P (γ φ)*(γ' φ).2) = primitive P Q T (γ β)-primitive P Q T (γ α) := by
  have d (φ : ℝ) (hφ : φ ∈ Icc α β) := h.hasFDerivWithinAt level (good φ hφ).1 (good φ hφ).2.1 (good φ hφ).2.2
  refine integral_eq_sub_of_hasDerivAt_of_le hαβ
    (fun φ hφ => (d φ hφ).continuousWithinAt.comp (cont φ hφ) fun ψ hψ => (good ψ hψ).1) (fun φ hφ => ?_) int
  have nh : Icc α β ∈ 𝓝 φ := Icc_mem_nhds hφ.1 hφ.2
  have c := ((d φ (Ioo_subset_Icc_self hφ)).comp_hasDerivWithinAt φ (der φ hφ).hasDerivWithinAt
    (fun ψ hψ => (good ψ hψ).1 : MapsTo γ (Icc α β) (upperHalf t₀))).hasDerivAt nh
  simpa using c

/-- **The jumps over finitely many disjoint intervals.** -/
theorem sum_jumps {ι : Type} [DecidableEq ι] {q l r : ι → ℝ} {f : ℝ → ℝ} (s : Finset ι) : ∀ {A B : ℝ}, A ≤ B →
    (∀ j ∈ s, A ≤ l j ∧ l j < r j ∧ r j ≤ B) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i) →
    (∀ x y, A ≤ x → x ≤ y → y ≤ B → (∀ j ∈ s, y ≤ l j ∨ r j ≤ x) → f x = f y) →
    (∀ j ∈ s, f (r j)-f (l j) = q j) → f B-f A = ∑ j ∈ s, q j := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro A B hAB hs dis const jump
    rcases s.eq_empty_or_nonempty with rfl | ne
    · rw [Finset.sum_empty,const A B le_rfl hAB le_rfl (by simp),sub_self]
    · obtain ⟨j,hj,hmin⟩ := s.exists_min_image r ne
      obtain ⟨a₁,a₂,a₃⟩ := hs j hj
      have first (i : ι) (hi : i ∈ s) (hij : i ≠ j) : r j ≤ l i := by
        rcases dis i hi j hj hij with h | h
        · linarith [hmin i hi,(hs i hi).2.1]
        · exact h
      have e₁ : f A = f (l j) := const A (l j) le_rfl a₁ (a₂.le.trans a₃) fun i hi => by
        by_cases hij : i = j
        · exact .inl (by rw [hij])
        · exact .inl (a₂.le.trans (first i hi hij))
      have e₂ := ih (s.erase j) (Finset.erase_ssubset hj) a₃
        (fun i hi => ⟨first i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi),(hs i (Finset.mem_of_mem_erase hi)).2⟩)
        (fun i hi k hk => dis i (Finset.mem_of_mem_erase hi) k (Finset.mem_of_mem_erase hk))
        (fun x y hx hxy hy g => const x y (by linarith) hxy hy fun i hi => by
          by_cases hij : i = j
          · exact .inr (by rw [hij]; exact hx)
          · exact g i (Finset.mem_erase.mpr ⟨hij,hi⟩))
        (fun i hi => jump i (Finset.mem_of_mem_erase hi))
      rw [← Finset.add_sum_erase s q hj,← e₂,← jump j hj,e₁]
      ring

/-- The primitive over a period. -/
theorem closedForm.period (h : closedForm E P Q T) (level : ∀ θ, ((T,θ) : Plane) ∈ E) {p : ℝ}
    (hP : ∀ θ, P (T,θ+p) = P (T,θ)) {t θ : ℝ} (hQ : ∀ s ∈ Icc t T, Q (s,θ+p) = Q (s,θ)) (ht : t ≤ T) :
    primitive P Q T (t,θ+p)-primitive P Q T (t,θ) = ∫ s in (0:ℝ)..p, P (T,s) := by
  have iT (a b : ℝ) : IntervalIntegrable (fun s => P (T,s)) volume a b :=
    (h.contP.comp_continuous (by fun_prop) level).intervalIntegrable a b
  have e₁ : ∫ s in t..T, Q (s,θ+p) = ∫ s in t..T, Q (s,θ) := integral_congr fun s hs => hQ s (by rwa [uIcc_of_le ht] at hs)
  have e₂ := intervalIntegral.integral_interval_sub_left (iT 0 (θ+p)) (iT 0 θ)
  have e₃ := Function.Periodic.intervalIntegral_add_eq (f := fun s => P (T,s)) (T := p) hP θ 0
  rw [zero_add] at e₃
  unfold primitive
  simp only at e₁ e₂ e₃ ⊢
  linarith

end SteklovLean.Realization.Flux
