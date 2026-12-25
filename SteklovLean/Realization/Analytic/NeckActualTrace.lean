module

public import SteklovLean.Realization.Analytic.NeckActualOperator

@[expose] public section

/-! **prop:operator, the derivative traces of an actual neck as bounded maps.** Near a cut `{σ = t}` the normalized auxiliary conormal derivative is a combination of `∂_σ` and `∂_φ`. Its
coefficients are read off from the functions `σ` and `φ`. Hence the trace of a height on the closed neck at an end `t = ±S` needs no extension of the height beyond the end. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeTail Holder Neck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_4a849dc8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circle_rep (θ : AddCircle (2 * Real.pi)) : ∃ φ : ℝ, (φ : AddCircle (2 * Real.pi)) = θ ∧ |φ| = ‖θ‖ ∧ |φ| ≤ 4 := by
  induction θ using QuotientAddGroup.induction_on with | H z =>
  have n := AddCircle.norm_eq (2 * Real.pi) (x := z)
  refine ⟨z - round ((2 * Real.pi)⁻¹ * z) * (2 * Real.pi), ?_, n.symm, ?_⟩
  · have : ((round ((2 * Real.pi)⁻¹ * z) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [AddCircle.coe_sub, this, sub_zero]
  · rw [← n]
    refine (AddCircle.norm_le_half_period (2 * Real.pi) (by positivity)).trans ?_
    rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_d2]

/-- A linear family of `2π`-periodic functions with uniform Hölder bounds on unit intervals. -/
theorem circle_operator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (F : V → ℝ → ℝ) (per : ∀ u, Function.Periodic (F u) (2 * Real.pi))
    (ad : ∀ u v x, F (u + v) x = F u x + F v x) (sm : ∀ (c : ℝ) u x, F (c • u) x = c * F u x) {M : ℝ} (hM : 0 ≤ M)
    (bd : ∀ u, ∀ x₀ : ℝ, |x₀| ≤ 4 → HB (ball x₀ 1) (hd α) (M * ‖u‖) (F u)) :
    ∃ T : V →L[ℝ] Source (AddCircle (2 * Real.pi)) α, (∀ u, ∀ x : ℝ, values (T u) (x : AddCircle (2 * Real.pi)) = F u x) ∧ ‖T‖ ≤ 4 * M := by
  have eF (u) (x : ℝ) : (per u).lift (x : AddCircle (2 * Real.pi)) = F u x := (per u).lift_coe x
  obtain ⟨T, T1, T2⟩ := exists_source_operator (E := (univ : Set (AddCircle (2 * Real.pi)))) dense_univ hα hα1 (fun u θ => (per u).lift θ)
    (fun u v θ _ => by obtain ⟨x, rfl, -⟩ := circle_rep θ; simp only [eF, ad]) (fun c u θ _ => by obtain ⟨x, rfl, -⟩ := circle_rep θ; simp only [eF, sm]) hM
    (fun u θ _ => by
      obtain ⟨x, rfl, -, hx⟩ := circle_rep θ
      simp only [eF]
      exact (bd u x hx).bound x (mem_ball_self one_pos))
    (fun u θ _ θ' _ hθ => by
      obtain ⟨x, rfl, -, hx⟩ := circle_rep θ
      obtain ⟨δ, hδ, nδ, -⟩ := circle_rep (θ' - x)
      have e' : θ' = ((x + δ : ℝ) : AddCircle (2 * Real.pi)) := by rw [AddCircle.coe_add, hδ]; abel
      have ed : dist x (x + δ) = dist (x : AddCircle (2 * Real.pi)) θ' := by
        rw [dist_comm, dist_comm _ θ', dist_eq_norm, dist_eq_norm, ← nδ, add_sub_cancel_left, Real.norm_eq_abs]
      have m := (bd u x hx).incr x (mem_ball_self one_pos) (x + δ) (by rw [mem_ball, dist_comm, ed]; linarith)
      rw [hd, ed] at m
      rw [e', eF, eF, ← e']
      exact m)
  exact ⟨T, fun u x => (T1 u x trivial).trans (eF u x), T2⟩

/-- The same with one derivative. -/
theorem circle_C1_operator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (F : V → ℝ → ℝ) (per : ∀ u, Function.Periodic (F u) (2 * Real.pi))
    (ad : ∀ u v x, F (u + v) x = F u x + F v x) (sm : ∀ (c : ℝ) u x, F (c • u) x = c * F u x) {M : ℝ} (hM : 0 ≤ M)
    (bd : ∀ u, ∀ x₀ : ℝ, |x₀| ≤ 4 → HB1 (ball x₀ 1) α (M * ‖u‖) (F u)) :
    ∃ T : V →L[ℝ] CircleC1Jet α, (∀ u, ∀ x : ℝ, values (T u).val.1 (x : AddCircle (2 * Real.pi)) = F u x) ∧ ‖T‖ ≤ 4 * M := by
  have loc (u) (x₀ : ℝ) (h : |x₀| ≤ 4) : ∀ x ∈ ball x₀ 1, DifferentiableAt ℝ (F u) x ∧ HB (ball x₀ 1) (hd α) (M * ‖u‖) (deriv (F u)) := fun x hx => by
    obtain ⟨-, f', h2, h3⟩ := bd u x₀ h
    have d (y) (hy : y ∈ ball x₀ 1) : HasDerivAt (F u) (f' y) y := (h2 y hy).hasDerivAt (isOpen_ball.mem_nhds hy)
    exact ⟨(d x hx).differentiableAt, h3.congr fun y hy => (d y hy).deriv⟩
  have perd (u) : Function.Periodic (deriv (F u)) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const]
    congr 1
    exact funext (per u)
  have df (u) (x : ℝ) : DifferentiableAt ℝ (F u) x := by
    obtain ⟨y, hy, -, h4⟩ := circle_rep x
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hy)
    have e0 : (n : ℝ) * (2 * Real.pi) = y - x := by simpa using hn
    have e : y = x + n * (2 * Real.pi) := by linarith
    have h := (loc u y h4 y (mem_ball_self one_pos)).1
    have e2 : F u = fun z => F u (z + n * (2 * Real.pi)) := funext fun z => ((per u).int_mul n z).symm
    rw [e2]
    rw [e] at h
    exact h.comp x (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => z + n * (2 * Real.pi)) x)
  obtain ⟨T0, a1, a2⟩ := circle_operator hα hα1 F per ad sm hM fun u x₀ h => (bd u x₀ h).1
  obtain ⟨T1, b1, b2⟩ := circle_operator hα hα1 (fun u => deriv (F u)) perd
    (fun u v x => by
      have : F (u + v) = fun y => F u y + F v y := funext (ad u v)
      beta_reduce
      rw [this]
      exact deriv_fun_add (df u x) (df v x))
    (fun c u x => by
      have : F (c • u) = fun y => c * F u y := funext (sm c u)
      beta_reduce
      rw [this]
      exact deriv_const_mul c (df u x)) hM
    fun u x₀ h => (loc u x₀ h x₀ (mem_ball_self one_pos)).2
  refine ⟨(T0.prod T1).codRestrict (circleC1JetSubmodule α) fun u => (mem_circleC1JetSubmodule_iff_derivative _).mpr fun x => ?_, a1, ?_⟩
  · have e : (fun y : ℝ => values (T0 u) (y : AddCircle (2 * Real.pi))) = F u := funext (a1 u)
    change HasDerivAt (fun y : ℝ => values (T0 u) (y : AddCircle (2 * Real.pi))) (values (T1 u) (x : AddCircle (2 * Real.pi))) x
    rw [e, b1]
    exact (df u x).hasDerivAt
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    exact max_le ((T0.le_opNorm u).trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg u))) ((T1.le_opNorm u).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg u)))

/-- The derivative trace of the reference neck minus the normalized auxiliary conormal derivative, on the cut `{σ = v₀}`; `W c / W (Y)` is the inverse conformal factor. -/
def traceDefect (W : ExteriorAmbient → ℝ) (c : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ) (a v₀ : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  u 1 (v₀, t) - a * Real.cosh v₀ * (W c / W (Y (v₀, t)) * conormal (entries (jetOf Y) w (v₀, t)) fun m => u m (v₀, t))

/-- The jets of the coordinate functions `σ - s` and `φ - s`. -/
def sigmaJet (s : ℝ) : Fin 6 → ℝ × ℝ → ℝ := ![fun q => q.1 - s, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0]
def phiJet (s : ℝ) : Fin 6 → ℝ × ℝ → ℝ := ![fun q => q.2 - s, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0]

theorem traceDefect_eq (W : ExteriorAmbient → ℝ) (c : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ) (a v₀ s s' : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (t : ℝ) :
    traceDefect W c Y w a v₀ u t = traceDefect W c Y w a v₀ (sigmaJet s) t * u 1 (v₀, t) + traceDefect W c Y w a v₀ (phiJet s') t * u 2 (v₀, t) := by
  simp only [traceDefect, conormal, sigmaJet, phiJet, Matrix.cons_val]
  ring

theorem sigmaJet_isJet (s : ℝ) (D : Set (ℝ × ℝ)) : IsJet D (sigmaJet s) := by
  constructor <;> intro p _ <;> simp only [sigmaJet, Matrix.cons_val] <;>
    first | exact ((hasDerivAt_id _).sub_const s).hasDerivWithinAt | exact hasDerivWithinAt_const _ _ _
theorem phiJet_isJet (s : ℝ) (D : Set (ℝ × ℝ)) : IsJet D (phiJet s) := by
  constructor <;> intro p _ <;> simp only [phiJet, Matrix.cons_val] <;>
    first | exact ((hasDerivAt_id _).sub_const s).hasDerivWithinAt | exact hasDerivWithinAt_const _ _ _

theorem coordinate_HB {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {x : ℝ × ℝ} {D : Set (ℝ × ℝ)} (hD : D ⊆ ball x 1) (m : Fin 6) :
    HB D (hd α) 2 (sigmaJet x.1 m) ∧ HB D (hd α) 2 (phiJet x.2 m) := by
  have k (c : ℝ) (hc : |c| ≤ 1) : HB D (hd α) 2 fun _ : ℝ × ℝ => c := (HB.const (hd_nonneg α) c).mono (hd_nonneg α) (by linarith)
  have k0 := k 0 (by simp)
  have k1 := k 1 (by simp)
  have l1 : HB D (hd α) 2 fun q : ℝ × ℝ => q.1 - x.1 := by
    refine (HB_of_lipschitz hα hα1 zero_le_one (fun p hp => ?_) fun p _ q _ => ?_).mono (hd_nonneg α) (by norm_num)
    · rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_of_lt (hD hp))
    · rw [sub_sub_sub_cancel_right, ← Real.dist_eq, one_mul]; exact le_max_left _ _
  have l2 : HB D (hd α) 2 fun q : ℝ × ℝ => q.2 - x.2 := by
    refine (HB_of_lipschitz hα hα1 zero_le_one (fun p hp => ?_) fun p _ q _ => ?_).mono (hd_nonneg α) (by norm_num)
    · rw [← Real.dist_eq]; exact (le_max_right _ _).trans (le_of_lt (hD hp))
    · rw [sub_sub_sub_cancel_right, ← Real.dist_eq, one_mul]; exact le_max_right _ _
  fin_cases m
  · exact ⟨l1, l2⟩
  · exact ⟨k1, k0⟩
  · exact ⟨k0, k1⟩
  all_goals exact ⟨k0, k0⟩

/-- **The coefficients of the trace defect** on a cut of an actual neck, up to the ends `|t| = S`. -/
theorem trace_coefficients {half : Bool} {χ ψ : ℝ → ℝ} {S a k b c α ρ C : ℝ} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison half χ ψ S a k b c α ρ C B I)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hcut : a * Real.cosh S = 5 / 2 * ρ) (hρ : 0 ≤ ρ) {P : ExteriorAmbient} {Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    (hP : 1 ≤ ‖P + Q (bridgeCentre half)‖) {t φ₀ : ℝ} (ht : |t| ≤ S) (hφ : |φ₀| ≤ 4) :
    let Y := neckPiece half χ ψ S a k b c B I
    let W := fun X => articleAuxiliaryRadialOmegaAmbient (P + Q X)
    let J : Set ℝ := {s | s ∈ ball φ₀ 1 ∧ (half = true → |s| < Real.pi / 2)}
    HB1 J α (5 * C * ρ) (traceDefect W (bridgeCentre half) Y (neckFactor P Q Y) a t (sigmaJet t)) ∧
      HB1 J α (5 * C * ρ) (traceDefect W (bridgeCentre half) Y (neckFactor P Q Y) a t (phiJet φ₀)) := by
  intro Y W J
  let x : ℝ × ℝ := (t, φ₀)
  let D : Set (ℝ × ℝ) := ball x 1 ∩ {q | |q.1| < S + 1 / 8 ∧ (half = true → |q.2| < Real.pi / 2)}
  have oc : IsOpen {q : ℝ × ℝ | |q.1| < S + 1 / 8 ∧ (half = true → |q.2| < Real.pi / 2)} ∧ Convex ℝ {q : ℝ × ℝ | |q.1| < S + 1 / 8 ∧ (half = true → |q.2| < Real.pi / 2)} := by
    have c1 : Convex ℝ {q : ℝ × ℝ | |q.1| < S + 1 / 8} := by
      have : {q : ℝ × ℝ | |q.1| < S + 1 / 8} = (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioo (-(S + 1 / 8)) (S + 1 / 8) := by ext q; simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, abs_lt, LinearMap.fst_apply]
      rw [this]; exact (convex_Ioo _ _).linear_preimage _
    have c2 : Convex ℝ {q : ℝ × ℝ | |q.2| < Real.pi / 2} := by
      have : {q : ℝ × ℝ | |q.2| < Real.pi / 2} = (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by ext q; simp only [mem_ofPred_eq, mem_preimage, mem_Ioo, abs_lt, LinearMap.snd_apply]
      rw [this]; exact (convex_Ioo _ _).linear_preimage _
    have o1 : IsOpen {q : ℝ × ℝ | |q.1| < S + 1 / 8} := isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => |q.1|) continuous_const
    have o2 : IsOpen {q : ℝ × ℝ | |q.2| < Real.pi / 2} := isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => |q.2|) continuous_const
    cases half
    · simp only [Bool.false_eq_true, false_implies, and_true]; exact ⟨o1, c1⟩
    · simp only [true_implies]; exact ⟨o1.inter o2, c1.inter c2⟩
  have hxρ : a * Real.cosh t ≤ 5 / 2 * ρ := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (ht.trans (le_abs_self S))) ha.le
  have eJ : {s | (t, s) ∈ D} = J := by
    ext s
    have e : dist ((t, s) : ℝ × ℝ) x = dist s φ₀ := by rw [Prod.dist_eq]; simp [x]
    have t1 : |t| < S + 1 / 8 := lt_of_le_of_lt ht (lt_add_of_pos_right _ (by norm_num))
    change (dist ((t, s) : ℝ × ℝ) x < 1 ∧ |t| < S + 1 / 8 ∧ _) ↔ (dist s φ₀ < 1 ∧ _)
    rw [e]
    exact ⟨fun hh => ⟨hh.1, hh.2.2⟩, fun hh => ⟨hh.1, t1, hh.2⟩⟩
  have le : C * (a * Real.cosh t) * 2 ≤ 5 * C * ρ := by
    have := mul_le_mul_of_nonneg_left hxρ hC
    clear h; linarith
  have hx16 : a * Real.cosh t ≤ 16 * ρ := by clear h; linarith
  have g (u : Fin 6 → ℝ × ℝ → ℝ) (hu : ∀ m, HB D (hd α) 2 (u m)) (ju : IsJet D u) : HB1 J α (5 * C * ρ) (traceDefect W (bridgeCentre half) Y (neckFactor P Q Y) a t u) := by
    have m := (h x D hφ (isOpen_ball.inter oc.1) ((convex_ball x 1).inter oc.2) inter_subset_left hx16 (fun q hq => hq.2) 2 u zero_le_two hu P Q hP).2.2.2.2.1 ju t
    rw [eJ] at m
    exact m.mono' le
  exact ⟨g _ (fun m => (coordinate_HB hα hα1 (x := x) inter_subset_left m).1) (sigmaJet_isJet t D), g _ (fun m => (coordinate_HB hα hα1 (x := x) inter_subset_left m).2) (phiJet_isJet φ₀ D)⟩

/-- The first derivatives of a height on a cut. -/
theorem slice_HB1 {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (J : Set ℝ) :
    HB1 J α ‖U‖ (fun s => heightJet hS U 1 (t.1, s)) ∧ HB1 J α ‖U‖ (fun s => heightJet hS U 2 (t.1, s)) := by
  have c (m : Fin 6) : HB J (hd α) ‖U‖ fun s => heightJet hS U m (t.1, s) :=
    ⟨fun s _ => (heightJet_HB hS U m univ).bound _ trivial, fun s _ s' _ => ((heightJet_HB hS U m univ).incr _ trivial (t.1, s') trivial).trans_eq (by simp [hd, Prod.dist_eq])⟩
  have e (m : Fin 6) (s : ℝ) : heightJet hS U m (t.1, s) = values (neckC2CoordinateLinear S α m U.val) (t, (s : AddCircle (2 * Real.pi))) := by
    unfold heightJet; rw [projIcc_val]
  refine ⟨⟨c 1, _, fun s _ => ?_, c 4⟩, c 2, _, fun s _ => ?_, c 5⟩
  · simp only [e]; exact (neckC2HolderJet_radial_first_angular_hasDerivAt U t s).hasDerivWithinAt
  · simp only [e]; exact (neckC2HolderJet_angular_first_angular_hasDerivAt U t s).hasDerivWithinAt

/-- **The derivative trace of an actual full neck**, on every cut `σ = t` including the ends `t = ±S`: the normalized auxiliary conormal derivative is a bounded map from the height
space of def:broken to `C^{1,α}` of the circle and differs from the trace of `∂_σ` by `160 C √τ`. The outgoing trace at the left end is its negative. -/
theorem full_neck_trace {χ ψ : ℝ → ℝ} {S a k b c ρ C : ℝ} {α : ℝ≥0} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison false χ ψ S a k b c α ρ C B I)
    (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * ρ) (hρ : 0 ≤ ρ) {P : ExteriorAmbient}
    {Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hP : 1 ≤ ‖P + Q (bridgeCentre false)‖) (t : Icc (-S) S) :
    let Y := neckPiece false χ ψ S a k b c B I
    let W := fun X => articleAuxiliaryRadialOmegaAmbient (P + Q X)
    ∃ T : ArticleBrokenFullNeckHeight hS.le α →L[ℝ] CircleC1Jet α,
      (∀ U, ∀ φ : ℝ, values (T U).val.1 (φ : AddCircle (2 * Real.pi)) =
        a * Real.cosh t.1 * (W (bridgeCentre false) / W (Y (t.1, φ)) * conormal (entries (jetOf Y) (neckFactor P Q Y) (t.1, φ)) fun m => heightJet hS.le U m (t.1, φ))) ∧
      ‖T - neckC2RadialTraceCLM hS.le α t‖ ≤ 160 * C * ρ := by
  have hB : 0 ≤ 5 * C * ρ := by clear h; positivity
  have hB' : 4 * (8 * (5 * C * ρ)) ≤ 160 * C * ρ := by clear h; linarith
  have ht : |t.1| ≤ S := abs_le.mpr t.2
  have co := fun φ₀ hφ => trace_coefficients h α.coe_nonneg hα1 hC ha hcut hρ hP (t := t.1) (φ₀ := φ₀) ht hφ
  intro Y W
  have pY : ∀ x, Y (x + (0, 2 * Real.pi)) = Y x := neckPiece_periodic χ ψ S a k b c B I
  clear h
  change ∀ φ₀ : ℝ, |φ₀| ≤ 4 → HB1 {s | s ∈ ball φ₀ 1 ∧ (false = true → |s| < Real.pi / 2)} α (5 * C * ρ) (traceDefect W (bridgeCentre false) Y (neckFactor P Q Y) a t.1 (sigmaJet t.1)) ∧
    HB1 {s | s ∈ ball φ₀ 1 ∧ (false = true → |s| < Real.pi / 2)} α (5 * C * ρ) (traceDefect W (bridgeCentre false) Y (neckFactor P Q Y) a t.1 (phiJet φ₀)) at co
  clear_value Y
  let F : NeckC2HolderJet hS.le α → ℝ → ℝ := fun U => traceDefect W (bridgeCentre false) Y (neckFactor P Q Y) a t.1 (heightJet hS.le U)
  have key := circle_C1_operator hα (by exact_mod_cast hα1) F (fun U φ => by
      have e : ((t.1, φ + 2 * Real.pi) : ℝ × ℝ) = (t.1, φ) + (0, 2 * Real.pi) := by simp
      have h2 (j : Fin 6) : neckFactor P Q Y j (t.1, φ + 2 * Real.pi) = neckFactor P Q Y j (t.1, φ) := by
        rw [e]; exact jetOf_periodic (fun x => by simp only [pY x]) 0 j _
      have h3 (m : Fin 6) : heightJet hS.le U m (t.1, φ + 2 * Real.pi) = heightJet hS.le U m (t.1, φ) := by simp [heightJet]
      have h4 : entries (jetOf Y) (neckFactor P Q Y) (t.1, φ + 2 * Real.pi) = entries (jetOf Y) (neckFactor P Q Y) (t.1, φ) := by
        funext i; rcases i with ⟨kk, j⟩ | j
        · change jetOf Y kk j.succ (t.1, φ + 2 * Real.pi) = jetOf Y kk j.succ (t.1, φ)
          rw [e]; exact jetOf_periodic pY kk j.succ _
        · exact h2 j
      have h5 : Y (t.1, φ + 2 * Real.pi) = Y (t.1, φ) := by rw [e]; exact pY _
      simp only [F, traceDefect, h3, h4, h5])
    (fun U V φ => by simp only [F]; rw [heightJet_add]; simp only [traceDefect, conormal]; ring)
    (fun r U φ => by simp only [F]; rw [heightJet_smul]; simp only [traceDefect, conormal]; ring) (mul_nonneg (by norm_num) hB : 0 ≤ 8 * (5 * C * ρ))
    fun U φ₀ hφ => by
      have eJ : {s : ℝ | s ∈ ball φ₀ 1 ∧ (false = true → |s| < Real.pi / 2)} = ball φ₀ 1 := by ext s; simp
      obtain ⟨c1, c2⟩ := co φ₀ hφ
      rw [eJ] at c1 c2
      obtain ⟨s1, s2⟩ := slice_HB1 hS.le U t (ball φ₀ 1)
      have m := HB1.add (HB1.mul hB (norm_nonneg U) c1 s1) (HB1.mul hB (norm_nonneg U) c2 s2)
      exact HB1.congr_on (HB1.mono' m (le_of_eq (by ring))) fun s _ => traceDefect_eq W _ Y _ a t.1 t.1 φ₀ _ s
  refine key.elim fun T hT => ⟨neckC2RadialTraceCLM hS.le α t - T, fun U φ => ?_, ?_⟩
  · have e : values ((neckC2RadialTraceCLM hS.le α t - T) U).val.1 (φ : AddCircle (2 * Real.pi)) =
      values (neckC2RadialTraceCLM hS.le α t U).val.1 (φ : AddCircle (2 * Real.pi)) - values (T U).val.1 (φ : AddCircle (2 * Real.pi)) := rfl
    have e1 : heightJet hS.le U 1 (t.1, φ) = values U.val.2.1 (t, (φ : AddCircle (2 * Real.pi))) := by
      unfold heightJet; rw [projIcc_val]; rfl
    rw [e, hT.1 U φ, neckC2RadialTraceCLM_value]
    simp only [F, traceDefect]
    rw [e1, sub_sub_cancel]
  · rw [sub_sub_cancel_left, norm_neg]
    exact hT.2.trans hB'


end Steklov.Realization.Analytic.Jets
