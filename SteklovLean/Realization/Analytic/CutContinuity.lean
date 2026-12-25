module

public import SteklovLean.Realization.Analytic.ChartContinuity
public import SteklovLean.Realization.Analytic.ChartPatching
public import SteklovLean.Realization.Analytic.DoublingCuts

@[expose] public section

/-! **lem:continuity: the conormals at the full cuts for a family of charts.** If the charts of the collars at a full cut are represented near the cut by one smooth function of a lifted parameter, the coefficients of their auxiliary
conormals are continuous in `C^{1,α}` of the cut (`cut_aux_continuity`), and the differences of prop:operator at the cut are continuous in the operator norm (`SheetHeightData.exists_continuous_full_cut`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Interface SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_eee9bae5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem Jets.HB1.translate {J : Set ℝ} {α B : ℝ} {f : ℝ → ℝ} (h : HB1 J α B f) (a : ℝ) : HB1 {t | t + a ∈ J} α B fun t => f (t + a) := by
  have k {g : ℝ → ℝ} (hg : HB J (hd α) B g) : HB {t | t + a ∈ J} (hd α) B fun t => g (t + a) :=
    ⟨fun t ht => hg.bound _ ht, fun t ht s hs => (hg.incr _ ht _ hs).trans_eq (by simp [hd, dist_add_right])⟩
  obtain ⟨h1, f', h2, h3⟩ := h
  exact ⟨k h1, fun t => f' (t + a), fun t ht => ((h2 (t + a) ht).comp t ((hasDerivAt_id t).add_const a).hasDerivWithinAt fun s hs => hs).congr_deriv (mul_one _), k h3⟩

/-- The coefficients of the auxiliary conormal of a periodic chart are periodic. -/
theorem aux_periodic {W : ℝ × ℝ → ExteriorAmbient} (per : ∀ ρ φ, W (ρ, φ + 2 * Real.pi) = W (ρ, φ)) :
    Function.Periodic (fun φ => aux1 (chartEntries W (0, φ))) (2 * Real.pi) ∧ Function.Periodic (fun φ => aux2 (chartEntries W (0, φ))) (2 * Real.pi) := by
  have e : (fun v => W (patchPoint 0 (2 * Real.pi) 1 v)) = W := funext fun v => by
    rw [show patchPoint 0 (2 * Real.pi) 1 v = (v.1, v.2 + 2 * Real.pi) by simp [patchPoint, add_comm], per]
  have q (φ : ℝ) : patchPoint 0 (2 * Real.pi) 1 (0, φ) = (0, φ + 2 * Real.pi) := by simp [patchPoint, add_comm]
  have k (φ : ℝ) := aux_patch W 0 (2 * Real.pi) one_pos (0, φ)
  simp only [e, q, inv_one, one_mul] at k
  exact ⟨fun φ => (k φ).1.symm, fun φ => (k φ).2.symm⟩

/-- **The coefficients of the auxiliary conormal on a closed cut are continuous in the parameter**, in `C^{1,α}` of the whole cut. -/
theorem cut_aux_continuity {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {W : P → ℝ × ℝ → ExteriorAmbient} (hl : pure p₀ ≤ l) (hL : Tendsto L l (𝓝 (L p₀)))
    (loc : ∀ x : ℝ, ∃ 𝒳, IsLocalChart l L p₀ univ W (0, x) 𝒳) (per : ∀ p ρ φ, W p (ρ, φ + 2 * Real.pi) = W p (ρ, φ)) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in l, HB1 univ α ε (fun φ => aux1 (chartEntries (W p₀) (0, φ)) - aux1 (chartEntries (W p) (0, φ))) ∧ HB1 univ α ε (fun φ => aux2 (chartEntries (W p₀) (0, φ)) - aux2 (chartEntries (W p) (0, φ))) := by
  obtain ⟨ρ, hρ, main⟩ := charts_aux_continuity_compact (K := {(0 : ℝ)} ×ˢ Icc 0 (2 * Real.pi)) hl hL (isCompact_singleton.prod isCompact_Icc)
    (fun q hq => by obtain ⟨x, y⟩ := q; obtain rfl : x = 0 := hq.1; exact loc y) hα hα1
  let s := min ρ 1
  have hs : 0 < s := lt_min hρ one_pos
  filter_upwards [main (ε / (2 * s⁻¹)) (by positivity)] with p main
  have e : 2 * s⁻¹ * (ε / (2 * s⁻¹)) = ε := by field_simp
  obtain ⟨a1, a2⟩ := aux_periodic (per p₀)
  obtain ⟨b1, b2⟩ := aux_periodic (per p)
  have loc (x : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (h : ∀ y ∈ Icc 0 (2 * Real.pi), HB1 {t | ((0 : ℝ), t) ∈ ball ((0 : ℝ), y) s} α (ε / (2 * s⁻¹)) f) : HB1 (univ ∩ ball x s) α (ε / (2 * s⁻¹)) f := by
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    have hm := toIcoMod_mem_Ico hp 0 x
    rw [zero_add] at hm
    have t := (h _ ⟨hm.1, hm.2.le⟩).translate (toIcoMod hp 0 x - x)
    have k : toIcoMod hp 0 x - x = -(toIcoDiv hp 0 x • (2 * Real.pi)) := by rw [toIcoMod]; ring
    have se : {t : ℝ | t + (toIcoMod hp 0 x - x) ∈ {t | ((0 : ℝ), t) ∈ ball ((0 : ℝ), toIcoMod hp 0 x) s}} = univ ∩ ball x s := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_ball, Prod.dist_eq, dist_self, univ_inter, Real.dist_eq]
      rw [show t + (toIcoMod hp 0 x - x) - toIcoMod hp 0 x = t - x by ring, max_eq_right (abs_nonneg _)]
    rw [se] at t
    refine t.congr_on fun u _ => ?_
    rw [k, ← sub_eq_add_neg]
    exact (hf.sub_zsmul_eq _).symm
  have run (y : ℝ) (hy : y ∈ Icc 0 (2 * Real.pi)) := main (0, y) ⟨rfl, hy⟩ (ball (0, y) s) isOpen_ball (convex_ball _ _) (subset_univ _) (ball_subset_ball (min_le_left _ _)) 0
  simp only [one_mul] at run
  have fin {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (h : ∀ y ∈ Icc 0 (2 * Real.pi), HB1 {t | ((0 : ℝ), t) ∈ ball ((0 : ℝ), y) s} α (ε / (2 * s⁻¹)) f) : HB1 univ α ε f :=
    e ▸ HB1.of_local isOpen_univ hα hα1 (by positivity) hs (min_le_right _ _) fun x _ => loc x hf h
  exact ⟨fin (a1.sub b1) fun y hy => (run y hy).1, fin (a2.sub b2) fun y hy => (run y hy).2⟩

/-- An element of the space of derivative traces on the circle is determined by its values. -/
theorem circleC1Jet_ext {α : ℝ≥0} {J J' : CircleC1Jet α} (h : ∀ t : ℝ, values J.val.1 (t : AddCircle (2 * Real.pi)) = values J'.val.1 (t : AddCircle (2 * Real.pi))) : J = J' := by
  have e1 : J.val.1 = J'.val.1 := source_ext fun θ => by
    obtain ⟨x, -, rfl, -, -⟩ := circle_pair_rep θ θ
    exact h x
  have e2 : J.val.2 = J'.val.2 := source_ext fun θ => by
    obtain ⟨x, -, rfl, -, -⟩ := circle_pair_rep θ θ
    have a := circleC1Jet_hasDerivAt J x
    rw [e1] at a
    exact a.unique (circleC1Jet_hasDerivAt J' x)
  exact Subtype.ext (Prod.ext e1 e2)

/-- **A continuous family of solutions.** Let `Q p` determine a vector of `E`, and suppose that near every parameter the solutions for close parameters differ by small vectors. If there is a solution for one parameter of a preconnected
set, there are solutions for all, and they are continuous. -/
theorem exists_continuous_solution {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] {S : Set P} (hS : IsPreconnected S) {Q : P → E → Prop} (uniq : ∀ p ∈ S, ∀ x y, Q p x → Q p y → x = y)
    (near : ∀ p₀ ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[S] p₀, ∃ D : E, ‖D‖ ≤ ε ∧ ∀ x, Q p₀ x ↔ Q p (x + D)) {p₁ : P} (hp₁ : p₁ ∈ S) {x₁ : E} (h₁ : Q p₁ x₁) :
    ∃ x : P → E, ContinuousOn x S ∧ ∀ p ∈ S, Q p (x p) := by
  have all (p) (hp : p ∈ S) : ∃ x, Q p x := by
    refine (hS.induction₂ (fun p q => (∃ x, Q p x) ↔ ∃ x, Q q x) (fun p₀ hp₀ => ?_) (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hp₁ hp).mp ⟨x₁, h₁⟩
    filter_upwards [near p₀ hp₀ 1 one_pos] with p ⟨D, _, hD⟩
    exact ⟨fun ⟨x, hx⟩ => ⟨_, (hD x).mp hx⟩, fun ⟨x, hx⟩ => ⟨x - D, (hD _).mpr (by rwa [sub_add_cancel])⟩⟩
  choose! x hx using all
  refine ⟨x, fun p₀ hp₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_, hx⟩
  filter_upwards [near p₀ hp₀ (ε / 2) (by positivity), self_mem_nhdsWithin] with p ⟨D, h1, h2⟩ hp
  rw [uniq p hp _ _ (hx p hp) ((h2 _).mp (hx p₀ hp₀)), dist_eq_norm, add_sub_cancel_left]
  linarith

namespace SheetHeightData
variable {H : SheetHeightData} {K : ℝ}

/-- The difference at a full cut is unique. -/
theorem fullFlatDifference_unique (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.γ) {W : ℝ × ℝ → ExteriorAmbient} {L L' : H.Space →L[ℝ] CircleC1Jet H.α}
    (h : IsFullFlatDifference H (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R W L) (h' : IsFullFlatDifference H (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R W L') : L = L' := by
  obtain ⟨P, Q, tr⟩ := H.exists_trace_maps hα hα1 hfar hr
  refine ContinuousLinearMap.ext fun v => circleC1Jet_ext fun x => ?_
  have a := (tr v).1.full_radial H.pos j x
  have b := (tr v).1.full_angular j x
  rw [h v x _ _ a b, h' v x _ _ a b]

/-- **Two charts with close coefficients of the auxiliary conormal have close differences at a full cut.** -/
theorem exists_full_cut_step (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.γ) {W W' : ℝ × ℝ → ExteriorAmbient} {ε : ℝ}
    (per : ∀ ρ φ, W (ρ, φ + 2 * Real.pi) = W (ρ, φ)) (per' : ∀ ρ φ, W' (ρ, φ + 2 * Real.pi) = W' (ρ, φ))
    (h1 : HB1 univ H.α ε fun φ => aux1 (chartEntries W (0, φ)) - aux1 (chartEntries W' (0, φ))) (h2 : HB1 univ H.α ε fun φ => aux2 (chartEntries W (0, φ)) - aux2 (chartEntries W' (0, φ))) :
    ∃ D : H.Space →L[ℝ] CircleC1Jet H.α, ‖D‖ ≤ 144 * H.R * ε ∧ ∀ L, IsFullFlatDifference H (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R W L ↔
      IsFullFlatDifference H (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R W' (L + D) := by
  have R0 := H.pos
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h1.1.bound 0 (mem_univ _))
  obtain ⟨P, Q, hP, hQ, hh⟩ := H.exists_full_trace_maps hα hα1 hfar hr j
  obtain ⟨P', Q', h'⟩ := H.exists_trace_maps hα hα1 hfar hr
  obtain ⟨a1, a2⟩ := aux_periodic per
  obtain ⟨b1, b2⟩ := aux_periodic per'
  obtain ⟨D, d1, d2⟩ := exists_circle_trace_product hα hα1 (by norm_num : (0 : ℝ) ≤ 3) P Q hP hQ (h1.const_mul R0.le le_rfl hε) (h2.const_mul R0.le le_rfl hε)
    (fun φ => congrArg (H.R * ·) ((a1.sub b1) φ)) fun φ => congrArg (H.R * ·) ((a2.sub b2) φ)
  have key (v : H.Space) (x p q : ℝ) (hp : HasDerivWithinAt (fun ρ => centreHeight (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R (H.toFun v) (ρ, x)) p (Ici 0) 0)
      (hq : HasDerivAt (fun φ => centreHeight (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R (H.toFun v) (0, φ)) q x) :
      values (D v).val.1 (x : AddCircle (2 * Real.pi)) = (H.R * (aux1 (chartEntries W' (0, x)) * p + aux2 (chartEntries W' (0, x)) * q) - p) - (H.R * (aux1 (chartEntries W (0, x)) * p + aux2 (chartEntries W (0, x)) * q) - p) := by
    have tr := (h' v).1
    have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hp (tr.full_radial R0 j x)
    have e2 := hq.unique (tr.full_angular j x)
    rw [(hh v _ _ tr).2] at e1
    rw [(hh v _ _ tr).1] at e2
    rw [d1 v x, e1, e2]
    ring
  have ad (L : H.Space →L[ℝ] CircleC1Jet H.α) (v : H.Space) (x : ℝ) : values ((L + D) v).val.1 (x : AddCircle (2 * Real.pi)) = values (L v).val.1 (x : AddCircle (2 * Real.pi)) + values (D v).val.1 (x : AddCircle (2 * Real.pi)) := rfl
  refine ⟨D, d2.trans_eq (by ring), fun L => ⟨fun h v x p q hp hq => ?_, fun h v x p q hp hq => ?_⟩⟩
  · rw [ad, h v x p q hp hq, key v x p q hp hq]
    ring
  · have h3 := h v x p q hp hq
    rw [ad, key v x p q hp hq] at h3
    linarith

/-- **The differences of prop:operator at a full cut are continuous in the parameter.** -/
theorem exists_continuous_full_cut {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set P} (hS : IsPreconnected S) (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1)
    (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val) (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.γ) {N : P → V} (hN : ContinuousOn N S)
    {W : P → ℝ × ℝ → ExteriorAmbient} (per : ∀ p ρ φ, W p (ρ, φ + 2 * Real.pi) = W p (ρ, φ)) (loc : ∀ p₀ ∈ S, ∀ x : ℝ, ∃ 𝒳, IsLocalChart (𝓝[S] p₀) N p₀ univ W (0, x) 𝒳) {p₁ : P} (hp₁ : p₁ ∈ S)
    {L₁ : H.Space →L[ℝ] CircleC1Jet H.α} (h₁ : IsFullFlatDifference H (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R (W p₁) L₁) :
    ∃ L : P → H.Space →L[ℝ] CircleC1Jet H.α, ContinuousOn L S ∧ ∀ p ∈ S, IsFullFlatDifference H (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R (W p) (L p) := by
  refine exists_continuous_solution hS (Q := fun p L => IsFullFlatDifference H (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R (W p) L)
    (fun p _ x y hx hy => fullFlatDifference_unique hα hα1 hfar hr j hx hy) (fun p₀ hp₀ ε hε => ?_) hp₁ h₁
  have R0 := H.pos
  filter_upwards [cut_aux_continuity (pure_le_nhdsWithin hp₀) (hN p₀ hp₀) (loc p₀ hp₀) per hα.le hα1 (ε := ε / (144 * H.R)) (by positivity)] with p hp
  obtain ⟨D, h1, h2⟩ := exists_full_cut_step hα hα1 hfar hr j (per p₀) (per p) hp.1 hp.2
  exact ⟨D, h1.trans_eq (by field_simp), h2⟩
end SheetHeightData


end Steklov.Realization.Analytic
