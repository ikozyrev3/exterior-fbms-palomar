module

public import SteklovLean.Realization.Analytic.HalfCutContinuity

@[expose] public section

/-! **lem:continuity: the conormal traces at the ends of a neck of fixed length are continuous in the parameter.** The charts `X p` of the neck are represented near every point of the cut `σ = t` by one function (`IsLocalChart`). Then
the normalized conormals along the auxiliary metric are continuous in `p` as operators from the fixed height space to `C^{1,α}` of the circle (`exists_continuous_neck_trace`), and for half necks to the Neumann space on the half circle
(`exists_continuous_half_neck_trace`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Interface
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_cb58fc5b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The chart with the cut `σ = t` moved to `0`. -/
def cutShift (t : ℝ) (X : ℝ × ℝ → ExteriorAmbient) (q : ℝ × ℝ) : ExteriorAmbient := X (patchPoint t 0 1 q)

theorem cutShift_aux (t : ℝ) (X : ℝ × ℝ → ExteriorAmbient) (φ : ℝ) :
    aux1 (chartEntries (cutShift t X) (0, φ)) = aux1 (chartEntries X (t, φ)) ∧ aux2 (chartEntries (cutShift t X) (0, φ)) = aux2 (chartEntries X (t, φ)) := by
  have h := aux_patch X t 0 one_pos (0, φ)
  have e : patchPoint t 0 1 (0, φ) = (t, φ) := by simp [patchPoint]
  rw [e, inv_one, one_mul, one_mul] at h
  exact h

theorem IsLocalChart.cutShift {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {J : Set ℝ} {X : P → ℝ × ℝ → ExteriorAmbient} {t φ : ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart l L p₀ {q | q.2 ∈ J} X (t, φ) 𝒳) : ∃ 𝒴, IsLocalChart l (fun p => (L p, (0 : ℝ))) p₀ {q | q.2 ∈ J} (fun p => cutShift t (X p)) (0, φ) 𝒴 := by
  have e : patchPoint t 0 1 (0, φ) = (t, φ) := by simp [patchPoint]
  refine ⟨_, IsLocalChart.move (M := fun x : ℝ × ℝ × ℝ => patchPoint t 0 1 x.2) (N := fun _ => (0 : ℝ)) (e.symm ▸ h) (by unfold patchPoint; fun_prop) tendsto_const_nhds
    (Eventually.of_forall fun p q hq => by simpa [patchPoint] using hq) one_pos fun p q => ?_⟩
  refine le_of_eq ?_
  rw [one_mul]
  congr 1
  ext <;> simp [patchPoint]

/-- **The condition at the ends of a half cut**: near each end `aux1` is a function with derivative `0` at the end and `aux2` a function with value `0` there. -/
def CutEndsEdge (W : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∀ φ₀ : ℝ, φ₀ = Real.pi / 2 ∨ φ₀ = -(Real.pi / 2) → ∃ K₁ K₂ : ℝ → ℝ, HasDerivAt K₁ 0 φ₀ ∧ ContinuousAt K₂ φ₀ ∧ K₂ φ₀ = 0 ∧
    ∀ᶠ φ in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀, aux1 (chartEntries W (0, φ)) = K₁ φ ∧ aux2 (chartEntries W (0, φ)) = K₂ φ

/-- **The closed coefficients** of the difference of two charts that satisfy the condition at the ends. -/
theorem edge_cut_coefficients {W W' : ℝ × ℝ → ExteriorAmbient} (hW : CutEndsEdge W) (hW' : CutEndsEdge W') {α ε : ℝ} (hα : 0 < α)
    (h1 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε fun φ => aux1 (chartEntries W (0, φ)) - aux1 (chartEntries W' (0, φ)))
    (h2 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε fun φ => aux2 (chartEntries W (0, φ)) - aux2 (chartEntries W' (0, φ))) :
    ∃ F₁ F₂ : ℝ → ℝ, InT1 α ε F₁ ∧ HB1 HalfAngle α ε F₂ ∧ F₂ (Real.pi / 2) = 0 ∧ F₂ (-(Real.pi / 2)) = 0 ∧
      (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), aux1 (chartEntries W (0, φ)) - aux1 (chartEntries W' (0, φ)) = F₁ φ) ∧
      ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), aux2 (chartEntries W (0, φ)) - aux2 (chartEntries W' (0, φ)) = F₂ φ := by
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨F₁, F₁', c1, -, d1, b1, b1', e1, -⟩ := HB1.exists_closed hpi hα h1
  obtain ⟨F₂, F₂', c2, -, d2, b2, b2', e2, -⟩ := HB1.exists_closed hpi hα h2
  have lim (φ₀ : ℝ) (he : φ₀ = Real.pi / 2 ∨ φ₀ = -(Real.pi / 2)) : F₁' φ₀ = 0 ∧ F₂ φ₀ = 0 := by
    obtain ⟨K₁, K₂, k1, k2, k3, k4⟩ := hW φ₀ he
    obtain ⟨L₁, L₂, l1, l2, l3, l4⟩ := hW' φ₀ he
    have mem : φ₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by rcases he with rfl | rfl <;> constructor <;> linarith
    have cl : φ₀ ∈ closure (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by rw [closure_Ioo hpi.ne]; exact mem
    have nb : (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
    constructor
    · have u : UniqueDiffWithinAt ℝ (Ioo (-(Real.pi / 2)) (Real.pi / 2)) φ₀ :=
        uniqueDiffWithinAt_convex (convex_Ioo _ _) (by rw [interior_Ioo]; exact nonempty_Ioo.mpr hpi) cl
      have ev : F₁ =ᶠ[𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀] fun φ => K₁ φ - L₁ φ := by
        filter_upwards [self_mem_nhdsWithin, k4, l4] with φ h h3 h4
        refine (e1 h).symm.trans ?_
        dsimp only
        rw [h3.1, h4.1]
      have v : F₁ φ₀ = K₁ φ₀ - L₁ φ₀ := tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c1.tendsto φ₀).mono_left nhdsWithin_le_nhds)
        (Tendsto.congr' ev.symm ((k1.sub l1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
      have a := (k1.sub l1).hasDerivWithinAt (s := Ioo (-(Real.pi / 2)) (Real.pi / 2)) |>.congr_of_eventuallyEq ev v
      have := u.eq_deriv _ ((d1 φ₀ mem).mono Ioo_subset_Icc_self) a
      rw [this, sub_zero]
    · have t : Tendsto (fun φ => K₂ φ - L₂ φ) (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) (𝓝 (K₂ φ₀ - L₂ φ₀)) := (k2.sub l2).tendsto.mono_left nhdsWithin_le_nhds
      rw [k3, l3, sub_zero] at t
      refine tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c2.tendsto φ₀).mono_left nhdsWithin_le_nhds) (t.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, k4, l4] with φ h h3 h4
      refine Eq.trans ?_ (e2 h)
      dsimp only
      rw [h3.2, h4.2]
  exact ⟨F₁, F₂, ⟨F₁', d1, b1, b1', (lim _ (.inl rfl)).1, (lim _ (.inr rfl)).1⟩, ⟨b2, F₂', d2, b2'⟩, (lim _ (.inl rfl)).2, (lim _ (.inr rfl)).2, e1, e2⟩

theorem Jets.HB1.restrict {J J' : Set ℝ} {α B : ℝ} {f : ℝ → ℝ} (h : HB1 J α B f) (hJ : J' ⊆ J) : HB1 J' α B f :=
  have k {g : ℝ → ℝ} (hg : HB J (hd α) B g) : HB J' (hd α) B g := ⟨fun t ht => hg.bound t (hJ ht), fun t ht s hs => hg.incr t (hJ ht) s (hJ hs)⟩
  ⟨k h.1, h.2.elim fun f' hf => ⟨f', fun t ht => (hf.1 t (hJ ht)).mono hJ, k hf.2⟩⟩

theorem gap_form {a₁ a₂ b₁ b₂ u v : ℝ} : -(a₁ - b₁) * u + -(a₂ - b₂) * v = (b₁ * u + b₂ * v) - (a₁ * u + a₂ * v) := by ring
theorem gap_form' {A a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' u v p q : ℝ} (e : A = (a₁ * q - a₂ * p) - (b₁ * q - b₂ * p)) (hp : p = v) (hq : q = -u) (h1 : a₁ = a₁') (h2 : a₂ = a₂') (h3 : b₁ = b₁') (h4 : b₂ = b₂') :
    A = (b₁' * u + b₂' * v) - (a₁' * u + a₂' * v) := by subst hp hq h1 h2 h3 h4; rw [e]; ring
theorem trace_forward {T D S x y : ℝ} (e : S = T + D) (h : T = 1 * x) (k : D = y - x) : S = 1 * y := by linarith
theorem trace_backward {T D S x y : ℝ} (e : S = T + D) (h : S = 1 * y) (k : D = y - x) : T = 1 * x := by linarith

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
theorem circle_add_value (T D : E →L[ℝ] CircleC1Jet α) (u : E) (θ : AddCircle (2 * Real.pi)) : values ((T + D) u).val.1 θ = values (T u).val.1 θ + values (D u).val.1 θ := rfl
theorem circle_smul_value (m : ℝ) (T : E →L[ℝ] CircleC1Jet α) (u : E) (θ : AddCircle (2 * Real.pi)) : values ((m • T) u).val.1 θ = m * values (T u).val.1 θ := rfl
theorem half_add_value (T D : E →L[ℝ] HalfNeumannC1Jet α) (u : E) (x : NeckHalfAngle) : ((T + D) u).val.val.1 x = (T u).val.val.1 x + (D u).val.val.1 x := rfl
theorem half_smul_value (m : ℝ) (T : E →L[ℝ] HalfNeumannC1Jet α) (u : E) (x : NeckHalfAngle) : ((m • T) u).val.val.1 x = m * (T u).val.val.1 x := rfl
end

section
variable {S : ℝ} {α : ℝ≥0}

/-- **The conormal of a neck at the cut `σ = t`**, with the chart `X` and the factor `c`. The height space is a normed space `E` with a map `r` to the heights of the neck; for a full neck `r` is the identity. -/
def IsNeckTrace (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E →L[ℝ] NeckC2HolderJet hS.le α) (t : Icc (-S) S) (c : ℝ) (X : ℝ × ℝ → ExteriorAmbient) (T : E →L[ℝ] CircleC1Jet α) : Prop :=
  ∀ U, ∀ φ : ℝ, values (T U).val.1 (φ : AddCircle (2 * Real.pi)) = c * (aux1 (chartEntries X (t.1, φ)) * heightJet hS.le (r U) 1 (t.1, φ) + aux2 (chartEntries X (t.1, φ)) * heightJet hS.le (r U) 2 (t.1, φ))

/-- The same for a half neck. The height space is a normed space `E` with a map `r` to the heights of the full neck, as in `IsHalfNeckOperator`. -/
def IsHalfNeckTrace (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E →L[ℝ] NeckC2HolderJet hS.le α) (t : Icc (-S) S) (c : ℝ) (X : ℝ × ℝ → ExteriorAmbient) (T : E →L[ℝ] HalfNeumannC1Jet α) : Prop :=
  ∀ U, ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → (T U).val.val.1 x = c * (aux1 (chartEntries X (t.1, x.1)) * heightJet hS.le (r U) 1 (t.1, x.1) + aux2 (chartEntries X (t.1, x.1)) * heightJet hS.le (r U) 2 (t.1, x.1))

theorem IsNeckTrace.unique {hS : 0 < S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {t : Icc (-S) S} {c : ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T T' : E →L[ℝ] CircleC1Jet α} (h : IsNeckTrace hS r t c X T) (h' : IsNeckTrace hS r t c X T') : T = T' :=
  ContinuousLinearMap.ext fun U => circleC1Jet_ext fun φ => (h U φ).trans (h' U φ).symm

theorem IsHalfNeckTrace.unique {hS : 0 < S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {t : Icc (-S) S} {c : ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T T' : E →L[ℝ] HalfNeumannC1Jet α} (h : IsHalfNeckTrace hS r t c X T) (h' : IsHalfNeckTrace hS r t c X T') : T = T' :=
  ContinuousLinearMap.ext fun U => halfNeumannC1Jet_ext fun x hx => (h U x hx).trans (h' U x hx).symm

theorem scale_eq {m c c' v w : ℝ} (e : m * c = c') (h : v = c * w) : m * v = c' * w := by rw [h, ← e, mul_assoc]

theorem IsNeckTrace.smul {hS : 0 < S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {t : Icc (-S) S} {c : ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T : E →L[ℝ] CircleC1Jet α} (h : IsNeckTrace hS r t c X T) (m : ℝ) {c' : ℝ} (e : m * c = c') :
    IsNeckTrace hS r t c' X (m • T) := fun U φ => (circle_smul_value m T U _).trans (scale_eq e (h U φ))

theorem IsHalfNeckTrace.smul {hS : 0 < S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {t : Icc (-S) S} {c : ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T : E →L[ℝ] HalfNeumannC1Jet α} (h : IsHalfNeckTrace hS r t c X T) (m : ℝ) {c' : ℝ} (e : m * c = c') :
    IsHalfNeckTrace hS r t c' X (m • T) := fun U x hx => (half_smul_value m T U x).trans (scale_eq e (h U x hx))

/-- Two charts with close coefficients have close conormals at the end of a full neck. -/
theorem neck_trace_step (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} (hr : ‖r‖ ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (t : Icc (-S) S) {X X' : ℝ × ℝ → ExteriorAmbient} {ε : ℝ} (per : ∀ ρ φ, cutShift t.1 X (ρ, φ + 2 * Real.pi) = cutShift t.1 X (ρ, φ))
    (per' : ∀ ρ φ, cutShift t.1 X' (ρ, φ + 2 * Real.pi) = cutShift t.1 X' (ρ, φ)) (h1 : HB1 univ α ε fun φ => aux1 (chartEntries (cutShift t.1 X) (0, φ)) - aux1 (chartEntries (cutShift t.1 X') (0, φ)))
    (h2 : HB1 univ α ε fun φ => aux2 (chartEntries (cutShift t.1 X) (0, φ)) - aux2 (chartEntries (cutShift t.1 X') (0, φ))) :
    ∃ D : E →L[ℝ] CircleC1Jet α, ‖D‖ ≤ 32 * ε ∧ ∀ T, IsNeckTrace hS r t 1 X T ↔ IsNeckTrace hS r t 1 X' (T + D) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h1.1.bound 0 (mem_univ _))
  obtain ⟨a1, a2⟩ := aux_periodic per
  obtain ⟨b1, b2⟩ := aux_periodic per'
  let δ₁ := fun φ => aux1 (chartEntries (cutShift t.1 X) (0, φ)) - aux1 (chartEntries (cutShift t.1 X') (0, φ))
  let δ₂ := fun φ => aux2 (chartEntries (cutShift t.1 X) (0, φ)) - aux2 (chartEntries (cutShift t.1 X') (0, φ))
  have p1 : Function.Periodic δ₁ (2 * Real.pi) := a1.sub b1
  have p2 : Function.Periodic δ₂ (2 * Real.pi) := a2.sub b2
  obtain ⟨D, d1, d2⟩ := circle_C1_operator (V := E) (M := 8 * ε) (α := α) (by exact_mod_cast hα) (by exact_mod_cast hα1) (fun U φ => -δ₁ φ * heightJet hS.le (r U) 1 (t.1, φ) + -δ₂ φ * heightJet hS.le (r U) 2 (t.1, φ))
    (fun U φ => by
      have h3 (m : Fin 6) : heightJet hS.le (r U) m (t.1, φ + 2 * Real.pi) = heightJet hS.le (r U) m (t.1, φ) := by simp [heightJet]
      simp only [p1 φ, p2 φ, h3])
    (fun U V φ => by rw [map_add, heightJet_add]; ring) (fun m U φ => by rw [map_smul, heightJet_smul]; ring) (by positivity) fun U x _ => by
      obtain ⟨s1, s2⟩ := slice_HB1 hS.le (r U) t (ball x 1)
      have m1 : HB1 (ball x 1) α ε (fun φ => -δ₁ φ) := HB1.neg (HB1.restrict h1 (subset_univ _))
      have m2 : HB1 (ball x 1) α ε (fun φ => -δ₂ φ) := HB1.neg (HB1.restrict h2 (subset_univ _))
      have n : ‖r U‖ ≤ ‖U‖ := (r.le_opNorm U).trans (mul_le_of_le_one_left (norm_nonneg _) hr)
      refine HB1.mono' (HB1.add (HB1.mul hε (norm_nonneg (r U)) m1 s1) (HB1.mul hε (norm_nonneg (r U)) m2 s2)) ?_
      nlinarith [mul_le_mul_of_nonneg_left n hε]
  have key (U : E) (φ : ℝ) : values (D U).val.1 (φ : AddCircle (2 * Real.pi)) = (aux1 (chartEntries X' (t.1, φ)) * heightJet hS.le (r U) 1 (t.1, φ) + aux2 (chartEntries X' (t.1, φ)) * heightJet hS.le (r U) 2 (t.1, φ)) -
      (aux1 (chartEntries X (t.1, φ)) * heightJet hS.le (r U) 1 (t.1, φ) + aux2 (chartEntries X (t.1, φ)) * heightJet hS.le (r U) 2 (t.1, φ)) := by
    refine (d1 U φ).trans ?_
    simp only [δ₁, δ₂, (cutShift_aux t.1 _ φ).1, (cutShift_aux t.1 _ φ).2]
    exact gap_form
  exact ⟨D, d2.trans_eq (by ring), fun T => ⟨fun h U φ => trace_forward (circle_add_value T D U _) (h U φ) (key U φ), fun h U φ => trace_backward (circle_add_value T D U _) (h U φ) (key U φ)⟩⟩

/-- The trace maps of a half neck: `PV` is the trace of the height, `QV` minus the trace of `∂_σ`. -/
structure HalfTraceMaps (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E →L[ℝ] NeckC2HolderJet hS.le α) (t : Icc (-S) S) (PV : E →ₗ[ℝ] HalfNeumannC2Jet α) (QV : E →ₗ[ℝ] HalfNeumannC1Jet α) : Prop where
  boundP : ∀ u, ‖(PV u).val‖ ≤ 1 * ‖u‖
  boundQ : ∀ u, ‖(QV u).val‖ ≤ 1 * ‖u‖
  valueP : ∀ (u : E) (x : NeckHalfAngle), (PV u).val.val.2.1 x = heightJet hS.le (r u) 2 (t.1, x.1)
  valueQ : ∀ (u : E) (x : NeckHalfAngle), (QV u).val.val.1 x = -heightJet hS.le (r u) 1 (t.1, x.1)

/-- The same at the end of a half neck; both charts satisfy the conditions at the ends of the cut. -/
theorem half_neck_trace_step (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (t : Icc (-S) S) {PV : E →ₗ[ℝ] HalfNeumannC2Jet α} {QV : E →ₗ[ℝ] HalfNeumannC1Jet α}
    (tr : HalfTraceMaps hS r t PV QV) {X X' : ℝ × ℝ → ExteriorAmbient} {ε : ℝ} (hX : CutEndsEdge (cutShift t.1 X)) (hX' : CutEndsEdge (cutShift t.1 X'))
    (h1 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε fun φ => aux1 (chartEntries (cutShift t.1 X) (0, φ)) - aux1 (chartEntries (cutShift t.1 X') (0, φ)))
    (h2 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε fun φ => aux2 (chartEntries (cutShift t.1 X) (0, φ)) - aux2 (chartEntries (cutShift t.1 X') (0, φ))) :
    ∃ D : E →L[ℝ] HalfNeumannC1Jet α, ‖D‖ ≤ 32 * ε ∧ ∀ T, IsHalfNeckTrace hS r t 1 X T ↔ IsHalfNeckTrace hS r t 1 X' (T + D) := by
  obtain ⟨D, d1, d2⟩ := exists_trace_difference hα hα1 zero_le_one PV QV tr.boundP tr.boundQ (edge_cut_coefficients hX hX' hα h1 h2)
  have key (U : E) (x : NeckHalfAngle) (hx : |x.1| < Real.pi / 2) : (D U).val.val.1 x =
      (aux1 (chartEntries X' (t.1, x.1)) * heightJet hS.le (r U) 1 (t.1, x.1) + aux2 (chartEntries X' (t.1, x.1)) * heightJet hS.le (r U) 2 (t.1, x.1)) -
        (aux1 (chartEntries X (t.1, x.1)) * heightJet hS.le (r U) 1 (t.1, x.1) + aux2 (chartEntries X (t.1, x.1)) * heightJet hS.le (r U) 2 (t.1, x.1)) := by
    have e1 := d1 U x hx
    have e2 := tr.valueP U x
    have e3 := tr.valueQ U x
    have c1 := cutShift_aux t.1 X x.1
    have c2 := cutShift_aux t.1 X' x.1
    exact gap_form' e1 e2 e3 c1.1 c1.2 c2.1 c2.2
  exact ⟨D, d2.trans_eq (by ring), fun T => ⟨fun h U x hx => trace_forward (half_add_value T D U x) (h U x hx) (key U x hx), fun h U x hx => trace_backward (half_add_value T D U x) (h U x hx) (key U x hx)⟩⟩

theorem heightJet_at (hS : 0 ≤ S) (U : NeckC2HolderJet hS α) (t : Icc (-S) S) (φ : ℝ) :
    heightJet hS U 1 (t.1, φ) = values U.val.2.1 (t, (φ : AddCircle (2 * Real.pi))) ∧ heightJet hS U 2 (t.1, φ) = values U.val.2.2.1 (t, (φ : AddCircle (2 * Real.pi))) := by
  constructor <;> (unfold heightJet; rw [projIcc_val]; rfl)

theorem half_height_trace_angular (hS : 0 ≤ S) (t : Icc (-S) S) (U : neckAngularInvariantJetSubmodule hS α) (x : NeckHalfAngle) :
    (neckHalfC2HeightTraceCLM hS α t U).val.val.2.1 x = values U.val.val.2.2.1 (t, (x.val : AddCircle (2 * Real.pi))) := rfl

/-- The trace maps of the half necks of def:broken. -/
theorem half_trace_maps (hS : 0 < S) (t : Icc (-S) S) :
    HalfTraceMaps hS (neckAngularInvariantJetSubmodule hS.le α).subtypeL t (neckHalfC2HeightTraceCLM hS.le α t).toLinearMap (-neckHalfC1RadialTraceCLM hS.le α t).toLinearMap where
  boundP u := (norm_neckHalfC2HeightTraceCLM_apply_le hS.le α t u).trans_eq (one_mul _).symm
  boundQ u := (norm_neg (neckHalfC1RadialTraceCLM hS.le α t u)).trans_le ((norm_neckHalfC1RadialTraceCLM_apply_le hS.le α t u).trans_eq (one_mul _).symm)
  valueP u x := (half_height_trace_angular hS.le t u x).trans (heightJet_at hS.le u.val t x.1).2.symm
  valueQ u x := congrArg Neg.neg ((neckHalfC1RadialTraceCLM_values hS.le α t u x).trans (heightJet_at hS.le u.val t x.1).1.symm)

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] {Q : Set P}

/-- **The conormals at a cut of a full neck are continuous in the parameter.** -/
theorem exists_continuous_neck_trace (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} (hr : ‖r‖ ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (t : Icc (-S) S) (hQ : IsPreconnected Q) {L : P → V} (hL : ContinuousOn L Q) {X : P → ℝ × ℝ → ExteriorAmbient}
    (per : ∀ p ∈ Q, ∀ q : ℝ × ℝ, X p (q + (0, 2 * Real.pi)) = X p q) (loc : ∀ p₀ ∈ Q, ∀ φ : ℝ, ∃ 𝒳, IsLocalChart (𝓝[Q] p₀) L p₀ univ X (t.1, φ) 𝒳) {c : P → ℝ} (hc : ContinuousOn c Q) {p₁ : P} (hp₁ : p₁ ∈ Q)
    (c1 : c p₁ ≠ 0) {T₁ : E →L[ℝ] CircleC1Jet α} (h₁ : IsNeckTrace hS r t (c p₁) (X p₁) T₁) :
    ∃ T : P → E →L[ℝ] CircleC1Jet α, T p₁ = T₁ ∧ ContinuousOn T Q ∧ ∀ p ∈ Q, IsNeckTrace hS r t (c p) (X p) (T p) := by
  have shp (p) (hp : p ∈ Q) (ρ φ : ℝ) : cutShift t.1 (X p) (ρ, φ + 2 * Real.pi) = cutShift t.1 (X p) (ρ, φ) := by
    have e : patchPoint t.1 0 1 (ρ, φ + 2 * Real.pi) = patchPoint t.1 0 1 (ρ, φ) + (0, 2 * Real.pi) := by ext <;> simp [patchPoint]
    rw [cutShift, e, per p hp]; rfl
  obtain ⟨T, hT, hT'⟩ := exists_continuous_solution hQ (Q := fun p T => IsNeckTrace hS r t 1 (X p) T) (fun p _ x y hx hy => hx.unique hy) (fun p₀ hp₀ ε hε => by
    classical
    let W := fun p => if p ∈ Q then cutShift t.1 (X p) else 0
    have eW (p) (hp : p ∈ Q) : W p = cutShift t.1 (X p) := ite_eq_left hp
    filter_upwards [cut_aux_continuity (pure_le_nhdsWithin hp₀) ((hL p₀ hp₀).prodMk tendsto_const_nhds : Tendsto (fun p => (L p, (0 : ℝ))) (𝓝[Q] p₀) (𝓝 (L p₀, 0)))
      (W := W) (fun φ => by
        obtain ⟨𝒳, h𝒳⟩ := loc p₀ hp₀ φ
        obtain ⟨𝒴, a1, a2, a3, a4⟩ := IsLocalChart.cutShift (J := univ) h𝒳
        refine ⟨𝒴, a1, a2, a3, ?_⟩
        filter_upwards [a4, tendsto_fst.eventually (self_mem_nhdsWithin (s := Q) (a := p₀))] with y h1 h2
        rw [eW _ h2]; exact h1) (fun p ρ φ => by
        by_cases hp : p ∈ Q
        · rw [eW p hp]; exact shp p hp ρ φ
        · simp only [W, ite_eq_right hp]; rfl) hα.le hα1 (ε := ε / 32) (by positivity), self_mem_nhdsWithin] with p hp hpQ
    rw [eW p₀ hp₀, eW p hpQ] at hp
    obtain ⟨D, h1, h2⟩ := neck_trace_step hS hr hα hα1 t (shp p₀ hp₀) (shp p hpQ) hp.1 hp.2
    exact ⟨D, h1.trans_eq (by ring), h2⟩) hp₁ (x₁ := (c p₁)⁻¹ • T₁) (h₁.smul _ (inv_mul_cancel₀ c1))
  have res (p) (hp : p ∈ Q) : IsNeckTrace hS r t (c p) (X p) (c p • T p) := (hT' p hp).smul _ (mul_one _)
  exact ⟨fun p => c p • T p, (res p₁ hp₁).unique h₁, hc.smul hT, res⟩

/-- **The conormals at a cut of a half neck are continuous in the parameter.** `ends` are the conditions at the ends of the cut. -/
theorem exists_continuous_half_neck_trace (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (t : Icc (-S) S) {PV : E →ₗ[ℝ] HalfNeumannC2Jet α} {QV : E →ₗ[ℝ] HalfNeumannC1Jet α}
    (tr : HalfTraceMaps hS r t PV QV) (hQ : IsPreconnected Q) {L : P → V} (hL : ContinuousOn L Q) {X : P → ℝ × ℝ → ExteriorAmbient} (ends : ∀ p ∈ Q, CutEndsEdge (cutShift t.1 (X p)))
    (loc : ∀ p₀ ∈ Q, ∀ φ ∈ HalfAngle, ∃ 𝒳, IsLocalChart (𝓝[Q] p₀) L p₀ {q | q.2 ∈ HalfAngle} X (t.1, φ) 𝒳) {c : P → ℝ} (hc : ContinuousOn c Q) {p₁ : P} (hp₁ : p₁ ∈ Q) (c1 : c p₁ ≠ 0)
    {T₁ : E →L[ℝ] HalfNeumannC1Jet α} (h₁ : IsHalfNeckTrace hS r t (c p₁) (X p₁) T₁) :
    ∃ T : P → E →L[ℝ] HalfNeumannC1Jet α, T p₁ = T₁ ∧ ContinuousOn T Q ∧ ∀ p ∈ Q, IsHalfNeckTrace hS r t (c p) (X p) (T p) := by
  obtain ⟨T, hT, hT'⟩ := exists_continuous_solution hQ (Q := fun p T => IsHalfNeckTrace hS r t 1 (X p) T) (fun p _ x y hx hy => hx.unique hy) (fun p₀ hp₀ ε hε => by
    have h0 : 0 < ε / 32 := by positivity
    filter_upwards [half_cut_aux_continuity (pure_le_nhdsWithin hp₀) ((hL p₀ hp₀).prodMk tendsto_const_nhds : Tendsto (fun p => (L p, (0 : ℝ))) (𝓝[Q] p₀) (𝓝 (L p₀, 0)))
      (W := fun p => cutShift t.1 (X p)) (fun φ hφ => by
        obtain ⟨𝒳, h𝒳⟩ := loc p₀ hp₀ φ hφ
        exact h𝒳.cutShift) hα.le hα1 h0, self_mem_nhdsWithin] with p hp hpQ
    obtain ⟨D, h1, h2⟩ := half_neck_trace_step hS hα hα1 t tr (ends p₀ hp₀) (ends p hpQ) hp.1 hp.2
    exact ⟨D, h1.trans_eq (by ring), h2⟩) hp₁ (x₁ := (c p₁)⁻¹ • T₁) (h₁.smul _ (inv_mul_cancel₀ c1))
  have res (p) (hp : p ∈ Q) : IsHalfNeckTrace hS r t (c p) (X p) (c p • T p) := (hT' p hp).smul _ (mul_one _)
  exact ⟨fun p => c p • T p, (res p₁ hp₁).unique h₁, hc.smul hT, res⟩
end


end Steklov.Realization.Analytic
