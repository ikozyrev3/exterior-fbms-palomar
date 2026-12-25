module

public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! **prop:projected, continuity in the force: convergence at each point and a bound with a larger exponent give convergence in the Hölder norm.** For functions on a totally bounded set that are bounded together with their Hölder constants of
exponent `β`, convergence to zero at the points of a dense subset is uniform, and the Hölder constants of every exponent `α < β` tend to zero. -/
noncomputable section
open scoped NNReal Topology
open Set Filter Metric
namespace Steklov.Realization.Analytic.Holder
set_option autoImplicit false

variable {ι X : Type*} [PseudoMetricSpace X] {l : Filter ι} {D E : Set X} {f : ι → X → ℝ} {B α β : ℝ}

/-- **The convergence is uniform.** -/
theorem eventually_abs_le_of_holder (hE : TotallyBounded E) (hED : E ⊆ D) (hD : D ⊆ closure E) (hB : 0 ≤ B) (hβ : 0 < β) (h1 : ∀ᶠ i in l, ∀ x ∈ D, ∀ y ∈ D, |f i x - f i y| ≤ B * dist x y ^ β)
    (h2 : ∀ x ∈ E, Tendsto (fun i => f i x) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ D, |f i x| ≤ ε := by
  have t0 : Tendsto (fun s : ℝ => B * s ^ β) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => B * s ^ β) (𝓝 0) (𝓝 (B * 0 ^ β)) := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto).const_mul B
    rw [Real.zero_rpow hβ.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, s0⟩ := ((t0.eventually (gt_mem_nhds (half_pos hε))).and self_mem_nhdsWithin).exists
  have s0 : 0 < s := s0
  obtain ⟨t, tE, ft, cov⟩ := finite_approx_of_totallyBounded hE (s / 2) (half_pos s0)
  have ev : ∀ᶠ i in l, ∀ y ∈ t, |f i y| < ε / 2 := (eventually_all_finite ft).mpr fun y hy => by
    have := (h2 y (tE hy)).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h1, ev] with i h1 ev x hx
  obtain ⟨e, eE, he⟩ := Metric.mem_closure_iff.mp (hD hx) (s / 2) (half_pos s0)
  obtain ⟨y, hy, hey⟩ := mem_iUnion₂.mp (cov eE)
  have dxy : dist x y ≤ s := (dist_triangle x e y).trans (by linarith [mem_ball.mp hey])
  have a := h1 x hx y (hED (tE hy))
  have b : B * dist x y ^ β ≤ B * s ^ β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg dxy hβ.le) hB
  have c := abs_add_le (f i x - f i y) (f i y)
  rw [sub_add_cancel] at c
  linarith [ev y hy]

/-- **The Hölder constants of a smaller exponent tend to zero.** -/
theorem eventually_holder_le_of_abs (hα : 0 ≤ α) (hαβ : α < β) (hB : 0 ≤ B) (h1 : ∀ᶠ i in l, ∀ x ∈ D, ∀ y ∈ D, |f i x - f i y| ≤ B * dist x y ^ β)
    (h2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ D, |f i x| ≤ ε) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ D, ∀ y ∈ D, |f i x - f i y| ≤ ε * dist x y ^ α := by
  have hd : 0 < β - α := sub_pos.mpr hαβ
  have t0 : Tendsto (fun s : ℝ => B * s ^ (β - α)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => B * s ^ (β - α)) (𝓝 0) (𝓝 (B * 0 ^ (β - α))) := ((Real.continuousAt_rpow_const 0 _ (Or.inr hd.le)).tendsto).const_mul B
    rw [Real.zero_rpow hd.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, s0⟩ := ((t0.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have s0 : 0 < s := s0
  have sα := Real.rpow_pos_of_pos s0 α
  filter_upwards [h1, h2 (ε * s ^ α / 2) (by positivity)] with i h1 h2 x hx y hy
  rcases le_total (dist x y) s with h | h
  · refine (h1 x hx y hy).trans ?_
    rw [show β = (β - α) + α by ring, Real.rpow_add_of_nonneg dist_nonneg hd.le hα, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h hd.le) hB).trans hs.le) (Real.rpow_nonneg dist_nonneg _)
  · have a := abs_sub (f i x) (f i y)
    have b : ε * s ^ α ≤ ε * dist x y ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow s0.le h hα) hε.le
    linarith [h2 x hx, h2 y hy]

/-- **Convergence in the Hölder space of a neck.** `q i` are elements of the space of exponent `α` on a totally bounded space, with a common Hölder bound of the larger exponent `β`; if they tend to zero at the points of a dense set, they tend to zero in the norm. -/
theorem tendsto_source_zero {X : Type*} [MetricSpace X] {E : Set X} (hX : TotallyBounded (univ : Set X)) (hE : Dense E) {α : ℝ≥0} (hαβ : (α : ℝ) < β) (hB : 0 ≤ B) {q : ι → Source X α}
    (h1 : ∀ᶠ i in l, ∀ x y, |values (q i) x - values (q i) y| ≤ B * dist x y ^ β) (h2 : ∀ x ∈ E, Tendsto (fun i => values (q i) x) l (𝓝 0)) : Tendsto q l (𝓝 0) := by
  have h1' : ∀ᶠ i in l, ∀ x ∈ (univ : Set X), ∀ y ∈ (univ : Set X), |values (q i) x - values (q i) y| ≤ B * dist x y ^ β := h1.mono fun i h x _ y _ => h x y
  have u (ε : ℝ) (hε : 0 < ε) := eventually_abs_le_of_holder (l := l) (f := fun i x => values (q i) x) (hX.subset (subset_univ E)) (subset_univ E) (by rw [hE.closure_eq]) hB (α.coe_nonneg.trans_lt hαβ) h1' h2 hε
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [u (ε / 2) (half_pos hε), eventually_holder_le_of_abs α.coe_nonneg hαβ hB h1' u (half_pos hε)] with i a b
  rw [dist_zero_right, norm_source_eq]
  refine lt_of_le_of_lt (max_le ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => a x (mem_univ x)) ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun p => ?_)) (half_lt_self hε)
  have hd : 0 < dist p.1.1 p.1.2 ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr p.property) _
  rw [quotient_eq, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact b _ (mem_univ _) _ (mem_univ _)


end Steklov.Realization.Analytic.Holder
