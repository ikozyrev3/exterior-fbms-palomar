module

public import SteklovLean.Realization.Analytic.CutContinuity

@[expose] public section

/-! **lem:continuity: the operators of a neck of fixed length are continuous in the parameter.** Let the charts `X p` of a neck be represented near every point of the closed neck by one function of finitely many parameters and the point
(`IsLocalChart`). Then the normalized conjugated Jacobi operators between the fixed height and source spaces are continuous in `p` in the operator norm; they exist for all `p` if they exist for one. This is proved for full necks
(`exists_continuous_neck`) and for half necks up to the edges `φ = ±π/2` (`exists_continuous_half_neck`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Interface
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_98ad1782_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The conjugated Jacobi operator of the chart `X` minus that of `X'`, applied to the functions `u`. -/
def jacobiGap (X X' : ℝ × ℝ → ExteriorAmbient) (u : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  conjJacobi (chartEntries X q) (fun m => u m q) - conjJacobi (chartEntries X' q) fun m => u m q

theorem jacobiGap_add (X X' : ℝ × ℝ → ExteriorAmbient) (u v : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : jacobiGap X X' (fun m q => u m q + v m q) q = jacobiGap X X' u q + jacobiGap X X' v q := by
  simp only [jacobiGap, conjJacobi_eq, mul_add, Finset.sum_add_distrib]; ring

theorem jacobiGap_smul (X X' : ℝ × ℝ → ExteriorAmbient) (c : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : jacobiGap X X' (fun m q => c * u m q) q = c * jacobiGap X X' u q := by
  simp only [jacobiGap, conjJacobi_eq, Fin.sum_univ_six]; ring

/-- The entries of a periodic chart are periodic. -/
theorem chartEntries_periodic {X : ℝ × ℝ → ExteriorAmbient} (h : ∀ q : ℝ × ℝ, X (q + (0, 2 * Real.pi)) = X q) (q : ℝ × ℝ) : chartEntries X (q + (0, 2 * Real.pi)) = chartEntries X q := by
  funext i
  rcases i with ⟨k, j⟩ | j
  · exact jetOf_periodic h k j.succ q
  · exact jetOf_periodic (fun x => by simp only [h x]) 0 j q

/-- **From patches of size `ρ` to unit distances.** `G` is the open neck. -/
theorem jacobiGap_bounds {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {ρ ε N : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε) (hN : 0 ≤ N) {G : Set (ℝ × ℝ)} {X X' : ℝ × ℝ → ExteriorAmbient}
    (h : ∀ x ∈ G, |x.2| ≤ 5 → ChartComparison α 1 ε (ball x ρ ∩ G) X X') {u : Fin 6 → ℝ × ℝ → ℝ} (hu : ∀ m, HB univ (hd α) N (u m)) {x : ℝ × ℝ} (hx : x ∈ G) (hx2 : |x.2| ≤ 4) :
    |jacobiGap X X' u x| ≤ 2 * ρ⁻¹ * ε * N ∧ ∀ y ∈ G, dist x y < 1 / 2 → |jacobiGap X X' u x - jacobiGap X X' u y| ≤ 2 * ρ⁻¹ * ε * N * dist x y ^ (α : ℝ) := by
  have hi : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ1
  have h0 : 0 ≤ ε * N := mul_nonneg hε hN
  have key (z) (hz : z ∈ G) (hz2 : |z.2| ≤ 5) : HB (ball z ρ ∩ G) (hd α) (ε * N) (jacobiGap X X' u) := by
    obtain ⟨-, -, -, -, m⟩ := h z hz hz2
    refine (m N u hN fun m => (hu m).subset (subset_univ _)).1.congr fun q _ => ?_
    simp only [jacobiGap, chartEntries]
    ring
  have up : ε * N ≤ 2 * ρ⁻¹ * ε * N := by nlinarith
  refine ⟨((key x hx (by linarith)).bound x ⟨mem_ball_self hρ, hx⟩).trans up, fun y hy hxy => ?_⟩
  have d0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  rcases lt_or_ge (dist x y) ρ with hd1 | hd1
  · exact ((key x hx (by linarith)).incr x ⟨mem_ball_self hρ, hx⟩ y ⟨by rwa [mem_ball, dist_comm], hy⟩).trans (mul_le_mul_of_nonneg_right up d0)
  · have hy2 : |y.2| ≤ 5 := by
      have h1 : |y.2 - x.2| ≤ dist x y := by rw [dist_comm]; exact le_max_right _ _
      linarith [abs_sub_abs_le_abs_sub y.2 x.2]
    have a := (key x hx (by linarith)).bound x ⟨mem_ball_self hρ, hx⟩
    have b := (key y hy hy2).bound y ⟨mem_ball_self hρ, hy⟩
    have e : ρ ≤ dist x y ^ (α : ℝ) := (Real.self_le_rpow_of_le_one hρ.le hρ1 hα1).trans (Real.rpow_le_rpow hρ.le hd1 α.coe_nonneg)
    calc _ ≤ |jacobiGap X X' u x| + |jacobiGap X X' u y| := abs_sub _ _
      _ ≤ 2 * ρ⁻¹ * ε * N * ρ := by
        have : 2 * ρ⁻¹ * ε * N * ρ = 2 * (ε * N) := by field_simp
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

section weights
variable {X : Type*} [MetricSpace X] {α : ℝ≥0}

/-- The multiplication by a function depends continuously on the function. -/
theorem continuous_sourceProductCLM : Continuous fun u : Source X α => sourceProductCLM u := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun u v => ?_).continuous
  have e : sourceProductCLM u - sourceProductCLM v = sourceProductCLM (u - v) := by
    refine ContinuousLinearMap.ext fun q => source_ext fun x => ?_
    change values u x * values q x - values v x * values q x = (values u x - values v x) * values q x
    ring
  rw [dist_eq_norm, dist_eq_norm, e]
  exact_mod_cast norm_sourceProductCLM_le (u - v)
end weights

/-- **The operator of a full neck** with the chart `X` and the weight `w`. -/
def IsNeckOperator {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (w : AngularCylinder S → ℝ) (X : ℝ × ℝ → ExteriorAmbient) (T : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α) : Prop :=
  ∀ U, ∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values (T U) (p, (φ : AddCircle (2 * Real.pi))) = w (p, (φ : AddCircle (2 * Real.pi))) * conjJacobi (chartEntries X (p.1, φ)) fun m => heightJet hS.le U m (p.1, φ)

/-- **The operator of a half neck** with the chart `X` and the weight `w`. The height space is any normed space `E` with a map `r` to the heights of the full neck; for the half neck of the paper `E` is the space of heights that are
invariant under the reflection and `r` is the inclusion. -/
def IsHalfNeckOperator {S : ℝ} (hS : 0 < S) {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : E →L[ℝ] NeckC2HolderJet hS.le α) (w : HalfAngularCylinder S → ℝ) (X : ℝ × ℝ → ExteriorAmbient) (T : E →L[ℝ] HalfAngularSource S α) : Prop :=
  ∀ U, ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values (T U) p = w p * conjJacobi (chartEntries X (p.1.1, p.2.1)) fun m => heightJet hS.le (r U) m (p.1.1, p.2.1)

theorem IsNeckOperator.unique {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {w : AngularCylinder S → ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T T' : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α} (h : IsNeckOperator hS w X T)
    (h' : IsNeckOperator hS w X T') : T = T' := by
  refine ContinuousLinearMap.ext fun U => source_eq_of_dense ((dense_interior hS).prod dense_univ) fun x hx => ?_
  obtain ⟨p, θ⟩ := x
  obtain ⟨φ, rfl, -⟩ := circle_rep θ
  rw [h U p hx.1 φ, h' U p hx.1 φ]

theorem IsHalfNeckOperator.unique {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {w : HalfAngularCylinder S → ℝ} {X : ℝ × ℝ → ExteriorAmbient} {T T' : E →L[ℝ] HalfAngularSource S α}
    (h : IsHalfNeckOperator hS r w X T) (h' : IsHalfNeckOperator hS r w X T') : T = T' :=
  ContinuousLinearMap.ext fun U => source_eq_of_dense ((dense_interior hS).prod (dense_interior (by positivity))) fun x hx => by rw [h U x hx.1 hx.2, h' U x hx.1 hx.2]

section
variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} {S : ℝ}

/-- One size of the patches for all points of a compact neck. -/
theorem neck_comparison {l : Filter P} {L : P → V} {p₀ : P} {X : P → ℝ × ℝ → ExteriorAmbient} (hl : pure p₀ ≤ l) (hL : Tendsto L l (𝓝 (L p₀))) (hα1 : (α : ℝ) ≤ 1) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (loc : ∀ q ∈ K, ∃ 𝒳, IsLocalChart l L p₀ K X q 𝒳) {G : Set (ℝ × ℝ)} (hG : IsOpen G) (cG : Convex ℝ G) (hGK : ∀ q ∈ G, |q.2| ≤ 6 → q ∈ K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∀ x ∈ G, |x.2| ≤ 5 → ChartComparison α 1 ε (ball x ρ ∩ G) (X p₀) (X p) := by
  obtain ⟨ρ, hρ, main⟩ := charts_continuity_compact hl hL hK loc α.coe_nonneg hα1
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun ε hε => (main ε hε).mono fun p main x hx hx2 => ?_⟩
  refine main x (hGK x hx (by linarith)) _ (isOpen_ball.inter hG) ((convex_ball _ _).inter cG) (fun q hq => hGK q hq.2 ?_) (inter_subset_left.trans (ball_subset_ball (min_le_left _ _)))
  have h1 : |q.2 - x.2| ≤ dist q x := le_max_right _ _
  have h2 : dist q x < 1 := lt_of_lt_of_le hq.1 (min_le_right _ _)
  linarith [abs_sub_abs_le_abs_sub q.2 x.2]

theorem strip_open_convex (S : ℝ) : IsOpen {q : ℝ × ℝ | |q.1| < S} ∧ Convex ℝ {q : ℝ × ℝ | |q.1| < S} := by
  have e : {q : ℝ × ℝ | |q.1| < S} = Ioo (-S) S ×ˢ univ := by ext q; simp [abs_lt]
  rw [e]
  exact ⟨isOpen_Ioo.prod isOpen_univ, (convex_Ioo _ _).prod convex_univ⟩

theorem half_strip_open_convex (S : ℝ) : IsOpen {q : ℝ × ℝ | |q.1| < S ∧ |q.2| < Real.pi / 2} ∧ Convex ℝ {q : ℝ × ℝ | |q.1| < S ∧ |q.2| < Real.pi / 2} := by
  have e : {q : ℝ × ℝ | |q.1| < S ∧ |q.2| < Real.pi / 2} = Ioo (-S) S ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by ext q; simp [abs_lt]
  rw [e]
  exact ⟨isOpen_Ioo.prod isOpen_Ioo, (convex_Ioo _ _).prod (convex_Ioo _ _)⟩

variable [TopologicalSpace P] {Q : Set P}

/-- **The operators of a full neck are continuous in the parameter.** The weights `w p` are elements of the Hölder space that depend continuously on `p`; `w'` is the inverse of the weight at `p₁`. -/
theorem exists_continuous_neck (hS : 0 < S) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hQ : IsPreconnected Q) {L : P → V} (hL : ContinuousOn L Q) {X : P → ℝ × ℝ → ExteriorAmbient} (per : ∀ p ∈ Q, ∀ q : ℝ × ℝ, X p (q + (0, 2 * Real.pi)) = X p q)
    (loc : ∀ p₀ ∈ Q, ∀ q ∈ Icc (-S) S ×ˢ Icc (-6 : ℝ) 6, ∃ 𝒳, IsLocalChart (𝓝[Q] p₀) L p₀ (Icc (-S) S ×ˢ Icc (-6 : ℝ) 6) X q 𝒳) {w : P → AngularSource S α} (hw : ContinuousOn w Q) {p₁ : P} (hp₁ : p₁ ∈ Q) {w' : AngularSource S α}
    (inv : ∀ x, values w' x * values (w p₁) x = 1) {T₁ : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α} (h₁ : IsNeckOperator hS (values (w p₁)) (X p₁) T₁) :
    ∃ T : P → NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α, T p₁ = T₁ ∧ ContinuousOn T Q ∧ ∀ p ∈ Q, IsNeckOperator hS (values (w p)) (X p) (T p) := by
  have hα' : 0 < α := by exact_mod_cast hα
  obtain ⟨T, hT, hT'⟩ := exists_continuous_solution hQ (Q := fun p T => IsNeckOperator hS (fun _ => 1) (X p) T) (fun p _ x y hx hy => hx.unique hy) (fun p₀ hp₀ ε hε => by
    obtain ⟨ρ, hρ, hρ1, close⟩ := neck_comparison (α := α) (G := {q | |q.1| < S}) (pure_le_nhdsWithin hp₀) (hL p₀ hp₀) hα1 (isCompact_Icc.prod isCompact_Icc) (loc p₀ hp₀) (strip_open_convex S).1 (strip_open_convex S).2
      fun q hq hq2 => ⟨⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2.le⟩, abs_le.mp hq2⟩
    have h0 : 0 < ε * ρ / 8 := by positivity
    filter_upwards [close _ h0, self_mem_nhdsWithin] with p close hpQ
    have pg (U : NeckC2HolderJet hS.le α) (σ φ : ℝ) : jacobiGap (X p) (X p₀) (heightJet hS.le U) (σ, φ + 2 * Real.pi) = jacobiGap (X p) (X p₀) (heightJet hS.le U) (σ, φ) := by
      have e : ((σ, φ + 2 * Real.pi) : ℝ × ℝ) = (σ, φ) + (0, 2 * Real.pi) := by simp
      have h3 (m : Fin 6) : heightJet hS.le U m (σ, φ + 2 * Real.pi) = heightJet hS.le U m (σ, φ) := by simp [heightJet]
      simp only [jacobiGap, h3]
      rw [e, chartEntries_periodic (per p hpQ), chartEntries_periodic (per p₀ hp₀)]
    obtain ⟨D, d1, d2⟩ := full_extension hS hα' hα1 (jacobiGap (X p) (X p₀)) (jacobiGap_add _ _) (jacobiGap_smul _ _) pg (M := 2 * ρ⁻¹ * (ε * ρ / 8)) (by positivity) fun N u hN hu x hx hx2 => by
      have sw (q) : jacobiGap (X p) (X p₀) u q = -jacobiGap (X p₀) (X p) u q := (neg_sub _ _).symm
      obtain ⟨b1, b2⟩ := jacobiGap_bounds hα1 hρ hρ1 h0.le hN close hu hx hx2
      refine ⟨by rw [sw, abs_neg]; exact b1, fun y hy hxy => ?_⟩
      rw [sw, sw, ← neg_sub', abs_neg]
      exact b2 y hy hxy
    refine ⟨D, d2.trans_eq (by field_simp; norm_num), fun x => ⟨fun h U q hq φ => ?_, fun h U q hq φ => ?_⟩⟩
    · change values (x U) _ + values (D U) _ = _
      rw [h U q hq φ, d1 U q hq φ, jacobiGap]; ring
    · have h2 := h U q hq φ
      change values (x U) _ + values (D U) _ = _ at h2
      rw [d1 U q hq φ, jacobiGap] at h2
      linarith) hp₁ (x₁ := (sourceProductCLM w').comp T₁) fun U q hq φ => by
    change values w' _ * values (T₁ U) _ = _
    rw [h₁ U q hq φ, ← mul_assoc, inv]
  have res (p) (hp : p ∈ Q) : IsNeckOperator hS (values (w p)) (X p) ((sourceProductCLM (w p)).comp (T p)) := fun U q hq φ => by
    change values (w p) _ * values (T p U) _ = _
    rw [hT' p hp U q hq φ, one_mul]
  exact ⟨fun p => (sourceProductCLM (w p)).comp (T p), (res p₁ hp₁).unique h₁, (continuous_sourceProductCLM.comp_continuousOn hw).clm_comp hT, res⟩

theorem values_add_apply {X : Type*} [MetricSpace X] (f g : Source X α) (x : X) : values (f + g) x = values f x + values g x := rfl

/-- Adding the operator of the gap changes the operator of one chart into that of the other. -/
theorem half_neck_transfer {hS : 0 < S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} {X X' : ℝ × ℝ → ExteriorAmbient} {D : E →L[ℝ] HalfAngularSource S α}
    (hD : ∀ U, ∀ q : HalfAngularCylinder S, |q.1.1| < S → |q.2.1| < Real.pi / 2 → values (D U) q = jacobiGap X' X (heightJet hS.le (r U)) (q.1.1, q.2.1)) (x : E →L[ℝ] HalfAngularSource S α) :
    IsHalfNeckOperator hS r (fun _ => 1) X x ↔ IsHalfNeckOperator hS r (fun _ => 1) X' (x + D) := by
  have e (U : E) (q : HalfAngularCylinder S) : values ((x + D) U) q = values (x U) q + values (D U) q := by
    rw [_root_.add_apply]; exact values_add_apply _ _ _
  constructor
  · intro h U q hq hq2
    have h1 := h U q hq hq2
    have h2 := hD U q hq hq2
    rw [jacobiGap] at h2
    rw [e, h1, h2]; ring
  · intro h U q hq hq2
    have h1 := h U q hq hq2
    have h2 := hD U q hq hq2
    rw [jacobiGap] at h2
    rw [e, h2] at h1
    linarith

theorem half_neck_step (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} (hr : ‖r‖ ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {L : P → V} (hL : ContinuousOn L Q) {X : P → ℝ × ℝ → ExteriorAmbient} {p₀ : P} (hp₀ : p₀ ∈ Q)
    (loc : ∀ q ∈ Icc (-S) S ×ˢ HalfAngle, ∃ 𝒳, IsLocalChart (𝓝[Q] p₀) L p₀ (Icc (-S) S ×ˢ HalfAngle) X q 𝒳) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[Q] p₀, ∃ D : E →L[ℝ] HalfAngularSource S α, ‖D‖ ≤ ε ∧ ∀ x, IsHalfNeckOperator hS r (fun _ => 1) (X p₀) x ↔ IsHalfNeckOperator hS r (fun _ => 1) (X p) (x + D) := by
  have hα' : 0 < α := by exact_mod_cast hα
  have mem (q : ℝ × ℝ) (hq : q ∈ {q : ℝ × ℝ | |q.1| < S ∧ |q.2| < Real.pi / 2}) (_ : |q.2| ≤ 6) : q ∈ Icc (-S) S ×ˢ HalfAngle := by
    obtain ⟨h1, h2⟩ := hq
    exact ⟨abs_le.mp h1.le, abs_le.mp h2.le⟩
  obtain ⟨ρ, hρ, hρ1, close⟩ := neck_comparison (α := α) (K := Icc (-S) S ×ˢ HalfAngle) (G := {q : ℝ × ℝ | |q.1| < S ∧ |q.2| < Real.pi / 2}) (pure_le_nhdsWithin hp₀) (hL p₀ hp₀) hα1 (isCompact_Icc.prod isCompact_Icc) loc
    (half_strip_open_convex S).1 (half_strip_open_convex S).2 mem
  have h0 : 0 < ε * ρ / 8 := by positivity
  filter_upwards [close _ h0] with p close
  obtain ⟨D, d1, d2⟩ := half_extension hS hα' hα1 (jacobiGap (X p) (X p₀)) (jacobiGap_add _ _) (jacobiGap_smul _ _) (M := 2 * ρ⁻¹ * (ε * ρ / 8)) (by positivity) fun N u hN hu x hx hx2 => by
    have sw (q) : jacobiGap (X p) (X p₀) u q = -jacobiGap (X p₀) (X p) u q := (neg_sub _ _).symm
    obtain ⟨b1, b2⟩ := jacobiGap_bounds hα1 hρ hρ1 h0.le hN close hu ⟨hx, hx2⟩ (by linarith [Real.pi_lt_d2])
    refine ⟨by rw [sw, abs_neg]; exact b1, fun y hy hy2 hxy => ?_⟩
    rw [sw, sw, ← neg_sub', abs_neg]
    exact b2 y ⟨hy, hy2⟩ hxy
  have n : ‖D.comp r‖ ≤ ‖D‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hr)
  refine ⟨D.comp r, (n.trans d2).trans_eq (by field_simp; norm_num), half_neck_transfer fun U q hq hq2 => d1 (r U) q hq hq2⟩

/-- **The operators of a half neck are continuous in the parameter**, up to the edges. -/
theorem exists_continuous_half_neck (hS : 0 < S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E →L[ℝ] NeckC2HolderJet hS.le α} (hr : ‖r‖ ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hQ : IsPreconnected Q) {L : P → V} (hL : ContinuousOn L Q) {X : P → ℝ × ℝ → ExteriorAmbient}
    (loc : ∀ p₀ ∈ Q, ∀ q ∈ Icc (-S) S ×ˢ HalfAngle, ∃ 𝒳, IsLocalChart (𝓝[Q] p₀) L p₀ (Icc (-S) S ×ˢ HalfAngle) X q 𝒳) {w : P → HalfAngularSource S α} (hw : ContinuousOn w Q) {p₁ : P} (hp₁ : p₁ ∈ Q) {w' : HalfAngularSource S α}
    (inv : ∀ x, values w' x * values (w p₁) x = 1) {T₁ : E →L[ℝ] HalfAngularSource S α} (h₁ : IsHalfNeckOperator hS r (values (w p₁)) (X p₁) T₁) :
    ∃ T : P → E →L[ℝ] HalfAngularSource S α, T p₁ = T₁ ∧ ContinuousOn T Q ∧ ∀ p ∈ Q, IsHalfNeckOperator hS r (values (w p)) (X p) (T p) := by
  have hα' : 0 < α := by exact_mod_cast hα
  obtain ⟨T, hT, hT'⟩ := exists_continuous_solution hQ (Q := fun p T => IsHalfNeckOperator hS r (fun _ => 1) (X p) T) (fun p _ x y hx hy => hx.unique hy) (fun p₀ hp₀ ε hε => half_neck_step hS hr hα hα1 hL hp₀ (loc p₀ hp₀) hε) hp₁ (x₁ := (sourceProductCLM w').comp T₁) fun U q hq hq2 => by
    change values w' _ * values (T₁ U) _ = _
    rw [h₁ U q hq hq2, ← mul_assoc, inv]
  have res (p) (hp : p ∈ Q) : IsHalfNeckOperator hS r (values (w p)) (X p) ((sourceProductCLM (w p)).comp (T p)) := fun U q hq hq2 => by
    change values (w p) _ * values (T p U) _ = _
    rw [hT' p hp U q hq hq2, one_mul]
  exact ⟨fun p => (sourceProductCLM (w p)).comp (T p), (res p₁ hp₁).unique h₁, (continuous_sourceProductCLM.comp_continuousOn hw).clm_comp hT, res⟩

end


end Steklov.Realization.Analytic
