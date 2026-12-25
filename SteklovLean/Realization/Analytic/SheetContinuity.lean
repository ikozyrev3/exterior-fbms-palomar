module

public import SteklovLean.Realization.Analytic.ChartContinuity
public import SteklovLean.Realization.Analytic.ChartPatching
public import SteklovLean.Realization.Analytic.SheetHeightSpace
public import SteklovLean.Realization.Analytic.StackingSheetChart

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

/-! **lem:continuity: the charts of a sheet depend continuously on a parameter.** If the charts are represented locally on the closed sheet by smooth immersions, and are uniformly close at the end of the sheet, then the
normalized operators on the whole sheet are close for close parameters; the size of the patches does not depend on the closeness. -/
noncomputable section
open scoped Topology ContDiff NNReal Pointwise
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite
open Jets Collar Neck
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem shift_periodic {G : Type*} {f : ℝ × ℝ → G} (h : ∀ t θ, f (t, θ + 2 * Real.pi) = f (t, θ)) (t θ : ℝ) (n : ℤ) : f (t, θ + 2 * Real.pi * n) = f (t, θ) := by
  have p : Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi) := fun θ => h t θ
  have := p.int_mul n θ
  rwa [mul_comm (n : ℝ)] at this

/-- The set of the points of a patch. -/
theorem patch_set {E : Set (ℝ × ℝ)} (hE : IsOpen E) (hEc : Convex ℝ E) (t θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ D : Set (ℝ × ℝ), IsOpen D ∧ Convex ℝ D ∧ (∀ w, w ∈ E ↔ patchPoint t θ r w ∈ D) ∧ ∀ q ∈ D, ∃ w ∈ E, q = patchPoint t θ r w := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => ((q.1 - t) / r, (q.2 - θ) / r)
  have h1 (w) : φ (patchPoint t θ r w) = w := Prod.ext (by simp only [φ, patchPoint]; field_simp; ring) (by simp only [φ, patchPoint]; field_simp; ring)
  have h2 (q) : patchPoint t θ r (φ q) = q := Prod.ext (by simp only [φ, patchPoint]; field_simp; ring) (by simp only [φ, patchPoint]; field_simp; ring)
  refine ⟨φ ⁻¹' E, hE.preimage (by fun_prop), ?_, fun w => by rw [mem_preimage, h1], fun q hq => ⟨φ q, hq, (h2 q).symm⟩⟩
  intro x hx y hy a b ha hb hab
  have := hEc hx hy ha hb hab
  rw [mem_preimage]
  convert this using 1
  refine Prod.ext ?_ ?_ <;> simp only [φ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
  · linear_combination t * hab
  · linear_combination θ * hab

/-- **Continuity of the charts of a sheet in a parameter.** -/
theorem sheet_charts_continuity {ι P V : Type*} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {Y : P → ℝ × ℝ → ExteriorAmbient} {a α δ : ℝ} {τ c Sh : ι → ℝ} {lam : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} (hl : pure p₀ ≤ l) (hL : Tendsto L l (𝓝 (L p₀))) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) (hSh : ∀ j, 0 < Sh j) (lam0 : ∀ t, 0 < lam t) (lamc : Continuous lam) (hw : ∀ p, w p ≤ 1)
    (per : ∀ᶠ p in l, ∀ t θ, Y p (t, θ + 2 * Real.pi) = Y p (t, θ)) (loc : ∀ q₀ ∈ closedSheet a τ c Sh, ∃ 𝒳, IsLocalChart l L p₀ {q | a ≤ q.1} Y q₀ 𝒳)
    (tail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ᶠ p in l, ∀ (t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → T ≤ t →
      ChartComparison α (lam t) (ε * Real.exp (-δ * t)) D (fun v => Y p₀ (patchPoint t θ 1 v)) fun v => Y p (patchPoint t θ 1 v)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, SheetChartComparison α δ a τ c Sh lam w K ε (Y p₀) (Y p) := by
  obtain ⟨r, hr, hr1, hrS⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ j, r ≤ Sh j := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, r < Sh j := eventually_all.mpr fun j => (gt_mem_nhds (hSh j)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, a, b, c⟩ := (h1.and (h2.and h3)).exists
    exact ⟨r, c, b.le, fun j => (a j).le⟩
  have ri : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  have per₀ := hl per
  replace per₀ : ∀ t θ, Y p₀ (t, θ + 2 * Real.pi) = Y p₀ (t, θ) := per₀
  refine ⟨r⁻¹, ri, fun ε hε => ?_⟩
  obtain ⟨T, tail⟩ := tail (ε * r ^ 2) (by positivity)
  -- the bounded part
  let K₀ : Set (ℝ × ℝ) := closedSheet a τ c Sh ∩ (Icc a (T + 1) ×ˢ Icc (-(Real.pi + 1)) (Real.pi + 1))
  have cl : IsClosed (closedSheet a τ c Sh) := by
    have : closedSheet a τ c Sh = {p | a ≤ p.1} ∩ ⋂ j, {p | Sh j ≤ holeDist (τ j) (c j) p} := by ext p; simp [closedSheet]
    rw [this]
    exact (isClosed_le continuous_const continuous_fst).inter (isClosed_iInter fun j => isClosed_le continuous_const (continuous_holeDist _ _))
  have hK₀ : IsCompact K₀ := (isCompact_Icc.prod isCompact_Icc).inter_left cl
  obtain ⟨ρ, hρ, cont⟩ := charts_continuity_compact hl hL hK₀ (fun q hq => loc q hq.1) hα hα1
  let s := min ρ 1
  have hs : 0 < s := lt_min hρ one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, ∀ t ∈ Icc a T, lam t ≤ Λ := by
    obtain ⟨Λ, h⟩ := (isCompact_Icc (a := a) (b := T)).bddAbove_image lamc.continuousOn
    exact ⟨Λ, fun t ht => h (mem_image_of_mem _ ht)⟩
  let Λ' := max Λ 1
  have hΛ1 : 1 ≤ Λ' := le_max_right _ _
  have hΛ0 : Λ' ≠ 0 := by linarith
  let ε' := ε * Real.exp (-δ * T) * r ^ 2 * s / (2 * Λ' ^ 2)
  have hε' : 0 < ε' := by positivity
  filter_upwards [tail, cont ε' hε', per] with p tail cont per
  intro q hq
  have dist (j) : r ≤ holeDist (τ j) (c j) q := (hrS j).trans (hq.2 j).le
  refine ⟨r, ⟨hr, hr1, dist⟩, (hw q).trans_eq (inv_mul_cancel₀ hr.ne').symm, fun E oE cE bE sE => ?_⟩
  rcases le_or_gt T q.1 with hT | hT
  · -- the end
    have b : r • E ⊆ ball (0 : ℝ × ℝ) 1 := by
      rintro _ ⟨v, hv, rfl⟩
      have := bE hv
      rw [mem_ball_zero_iff] at this ⊢
      change ‖r • v‖ < 1
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg v]
    have h := (tail q.1 q.2 (r • E) (oE.smul₀ hr.ne') (cE.smul r) b hT).dilate hα hα1 (by positivity) hr hr1 (E := E) fun v => (smul_mem_smul_set_iff₀ hr.ne' _ _).symm
    have e1 (v : ℝ × ℝ) : patchPoint q.1 q.2 1 (r • v) = patchPoint q.1 q.2 r v := by simp [patchPoint]
    simp only [e1] at h
    exact h.mono (le_of_eq (by field_simp))
  · -- the bounded part
    let n : ℤ := -round (q.2 / (2 * Real.pi))
    let θ := q.2 + 2 * Real.pi * n
    have hθ : |θ| ≤ Real.pi := by
      have h1 := abs_sub_round (q.2 / (2 * Real.pi))
      have h2 : θ = (q.2 / (2 * Real.pi) - round (q.2 / (2 * Real.pi))) * (2 * Real.pi) := by
        simp only [θ, n]; push_cast; field_simp; ring
      rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    obtain ⟨D, oD, cD, mD, sD⟩ := patch_set oE cE q.1 θ hr
    have shift (v : ℝ × ℝ) : patchPoint q.1 θ r v = ((patchPoint q.1 q.2 r v).1, (patchPoint q.1 q.2 r v).2 + 2 * Real.pi * n) := Prod.ext rfl (by simp only [patchPoint, θ]; ring)
    have DK (x) (hx : x ∈ D) : x ∈ K₀ := by
      obtain ⟨v, hv, rfl⟩ := sD x hx
      have h1 := sE v hv
      have h2 := bE hv
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt] at h2
      have h3 := abs_le.mp hθ
      refine ⟨⟨h1.1.le, fun j => ?_⟩, ⟨h1.1.le, ?_⟩, ?_, ?_⟩
      · rw [shift]
        have : holeDist (τ j) (c j) ((patchPoint q.1 q.2 r v).1, (patchPoint q.1 q.2 r v).2 + 2 * Real.pi * n) = holeDist (τ j) (c j) (patchPoint q.1 q.2 r v) := by
          unfold holeDist
          rw [show (patchPoint q.1 q.2 r v).2 + 2 * Real.pi * n - c j = (patchPoint q.1 q.2 r v).2 - c j + 2 * Real.pi * n by ring, wrap_add_int]
        rw [this]
        exact (h1.2 j).le
      · change q.1 + r * v.1 ≤ T + 1; nlinarith
      · change -(Real.pi + 1) ≤ θ + r * v.2; nlinarith
      · change θ + r * v.2 ≤ Real.pi + 1; nlinarith
    have h1 : ChartComparison α 1 (2 * s⁻¹ * ε') D (Y p₀) (Y p) := ChartComparison.of_local oD hα hα1 hε'.le hs hs1 fun x hx =>
      cont x (DK x hx) _ (oD.inter isOpen_ball) (cD.inter (convex_ball x s)) (fun y hy => (DK y hy.1).1.1) (inter_subset_right.trans (ball_subset_ball (min_le_left _ _)))
    have h2 := (h1.patch hα hα1 (by positivity) hr hr1 q.1 θ mD).scale (by positivity) (lam0 q.1).le ((hΛ q.1 ⟨hq.1.le, hT.le⟩).trans (le_max_left _ _)) hΛ1
    have e (Z : ℝ × ℝ → ExteriorAmbient) (hZ : ∀ t θ, Z (t, θ + 2 * Real.pi) = Z (t, θ)) (v) : Z (patchPoint q.1 q.2 r v) = Z (patchPoint q.1 θ r v) := by
      rw [shift]; exact (shift_periodic hZ (patchPoint q.1 q.2 r v).1 (patchPoint q.1 q.2 r v).2 n).symm
    have h3 := ChartComparison.congr_both oE h2 (fun v _ => e _ per₀ v) fun v _ => e _ per v
    rw [one_mul] at h3
    refine h3.mono ?_
    have ex : Real.exp (-δ * T) ≤ Real.exp (-δ * q.1) := Real.exp_le_exp.mpr (by nlinarith)
    calc _ = ε * Real.exp (-δ * T) := by simp only [ε']; field_simp; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left ex hε.le


end Steklov.Realization.Analytic
