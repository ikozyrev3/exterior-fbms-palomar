module

public import SteklovLean.Realization.Assembly.CutLink

@[expose] public section

/-! **Passage from a chart to its periodic extension.** The chart `Y` on `D` is near `q` the chart `N` on `D₀` after the shift `y ↦ (y₁, y₂ - c)` of the angle (`ShiftedChart`). The covering, the injectivity and the statements at a cut pass from `N` to `Y`. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_708e6354_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The shift of the angle. -/
def angleShift (c : ℝ) : Pl ≃ₜ Pl := (Homeomorph.refl ℝ).prodCongr (Homeomorph.subRight c)

@[simp] theorem angleShift_apply (c : ℝ) (q : Pl) : angleShift c q = (q.1, q.2 - c) := rfl

/-- Near `q` the chart `Y` on `D` is `N` on `D₀` after the shift by `c`. -/
def ShiftedChart (Y : Pl → ExteriorAmbient) (D : Set Pl) (N : Pl → ExteriorAmbient) (D₀ : Set Pl) (c : ℝ) (q : Pl) : Prop := ∀ᶠ y in 𝓝 q, (y ∈ D ↔ angleShift c y ∈ D₀) ∧ Y y = N (angleShift c y)

variable {M : Set ExteriorAmbient} {Y N X Zc : Pl → ExteriorAmbient} {D D₀ DX K : Set Pl} {c : ℝ} {q : Pl}

theorem ShiftedChart.covers (h : ShiftedChart Y D N D₀ c q) (cov : 𝓝[M] (N (angleShift c q)) ≤ map N (𝓝[D₀] (angleShift c q))) : 𝓝[M] (Y q) ≤ map Y (𝓝[D] q) := by
  rw [h.self_of_nhds.2]
  refine cov.trans fun U hU => ?_
  have hU' : ∀ᶠ y in 𝓝 q, y ∈ D → Y y ∈ U := eventually_nhdsWithin_iff.mp hU
  refine mem_map.mpr (eventually_nhdsWithin_iff.mpr ?_)
  rw [← (angleShift c).map_nhds_eq q]
  refine eventually_map.mpr ?_
  filter_upwards [h, hU'] with y h1 h2 h3
  change N _ ∈ U
  rw [← h1.2]; exact h2 (h1.1.mpr h3)

theorem ShiftedChart.injOn (h : ShiftedChart Y D N D₀ c q) (inj : ∃ A ∈ 𝓝 (angleShift c q), InjOn N (A ∩ D₀)) : ∃ A ∈ 𝓝 q, InjOn Y (A ∩ D) := by
  obtain ⟨A, hA, i⟩ := inj
  refine ⟨_, inter_mem h ((angleShift c).continuous.continuousAt.preimage_mem_nhds hA), fun a ha b hb e => ?_⟩
  have ha1 := ha.1.1
  have hb1 := hb.1.1
  exact (angleShift c).injective (i ⟨ha.1.2, ha1.1.mp ha.2⟩ ⟨hb.1.2, hb1.1.mp hb.2⟩ (ha1.2.symm.trans (e.trans hb1.2)))

/-- **The cut in the periodic chart.** -/
theorem CutLink.shifted {g m : Pl → Pl} {φ e : ℝ} (L : CutLink M N X Zc g m D₀ DX K (0, φ)) (cut : ∀ᶠ x in 𝓝[K] ((0, φ) : Pl), x.1 = 0 → g x = (e, x.2)) (h : ShiftedChart Y D N D₀ c q) (hq : angleShift c q = (e, φ)) :
    X (m (0, φ)) = Y q ∧ m (0, φ) ∈ DX ∧ (∀ A ∈ 𝓝 q, ∀ B ∈ 𝓝 (m (0, φ)), Y '' (A ∩ D) ∪ X '' (B ∩ DX) ∈ 𝓝[M] (Y q)) ∧
    ∃ A ∈ 𝓝 q, ∃ B ∈ 𝓝 (m (0, φ)), InjOn Y (A ∩ D) ∧ InjOn X (B ∩ DX) ∧ ∀ a ∈ A ∩ D, ∀ b ∈ B ∩ DX, Y a = X b → ∃ ψ, ((0, ψ) : Pl) ∈ K ∧ angleShift c a = (e, ψ) ∧ b = m (0, ψ) := by
  have g0 : g (0, φ) = (e, φ) := cut.self_of_nhdsWithin L.mem rfl
  have gq : g (0, φ) = angleShift c q := g0.trans hq.symm
  have Yq : Y q = Zc (0, φ) := by rw [h.self_of_nhds.2, ← gq]; exact L.neck.self_of_nhdsWithin L.mem
  refine ⟨(L.sheet.self_of_nhdsWithin L.mem).trans Yq.symm, (L.right.self_of_nhdsWithin L.mem).mpr le_rfl, fun A hA B hB => ?_, ?_⟩
  · rw [Yq]
    have hA' : (angleShift c) '' (A ∩ {y | (y ∈ D ↔ angleShift c y ∈ D₀) ∧ Y y = N (angleShift c y)}) ∈ 𝓝 (g (0, φ)) := by
      rw [gq, ← (angleShift c).map_nhds_eq q]; exact image_mem_map (inter_mem hA h)
    refine mem_of_superset (L.covers_near hA' hB) (union_subset_union_left _ ?_)
    rintro _ ⟨_, ⟨⟨a, ⟨a1, a2⟩, rfl⟩, a3⟩, rfl⟩
    exact ⟨a, ⟨a1, a2.1.mpr a3⟩, a2.2⟩
  · obtain ⟨A, hA, B, hB, i1, i2, i3⟩ := L.only_cut cut
    rw [gq] at hA
    obtain ⟨A', hA', i1'⟩ := h.injOn ⟨A, hA, i1⟩
    refine ⟨_, inter_mem hA' (inter_mem h ((angleShift c).continuous.continuousAt.preimage_mem_nhds hA)), B, hB, i1'.mono (inter_subset_inter_left _ inter_subset_left), i2, fun a ha b hb s => ?_⟩
    have k := ha.1.2.1
    obtain ⟨x, ⟨x1, x2⟩, x3, x4, x5⟩ := i3 _ ⟨ha.1.2.2, k.1.mp ha.2⟩ b hb (k.2.symm.trans s)
    have ex : x = (0, x.2) := Prod.ext x3 rfl
    refine ⟨x.2, by rw [← ex]; exact x2, x4.trans (x1 x3), by rw [← ex]; exact x5⟩

/-- A periodic chart is shifted to itself. -/
theorem shiftedChart_periodic (perD : ∀ y ∈ D, ∀ n : ℤ, ((y.1, y.2 + n * (2 * Real.pi)) : Pl) ∈ D) (perY : ∀ y (n : ℤ), Y (y.1, y.2 + n * (2 * Real.pi)) = Y y) (q : Pl) (n : ℤ) : ShiftedChart Y D Y D (n * (2 * Real.pi)) q := by
  have e (y : Pl) : ((y.1, y.2 - n * (2 * Real.pi)) : Pl) = (y.1, y.2 + ((-n : ℤ) : ℝ) * (2 * Real.pi)) := by push_cast; rw [neg_mul, sub_eq_add_neg]
  refine Eventually.of_forall fun y => ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [angleShift_apply, e]; exact perD y h (-n)
  · have := perD _ h n
    simpa using this
  · rw [angleShift_apply, e]; exact (perY y (-n)).symm

/-- The chart of a half neck, extended by `wrap`. -/
theorem shiftedChart_wrap {S : ℝ} {q : Pl} (hq : |wrap q.2| ≤ Real.pi / 2) : ∃ c : ℝ, angleShift c q = (q.1, wrap q.2) ∧ ShiftedChart (fun y => N (y.1, wrap y.2)) {y | |y.1| ≤ S ∧ |wrap y.2| ≤ Real.pi / 2} N (halfBox S) c q := by
  have hp := Real.pi_pos
  refine ⟨2 * Real.pi * round (q.2 / (2 * Real.pi)), rfl, ?_⟩
  have ev : ∀ᶠ y : Pl in 𝓝 q, wrap y.2 = y.2 - 2 * Real.pi * round (q.2 / (2 * Real.pi)) := (continuous_snd.tendsto q).eventually (wrap_eventually (by linarith))
  filter_upwards [ev] with y hy
  rw [angleShift_apply, ← hy]
  exact ⟨Iff.rfl, rfl⟩


end Steklov.Realization.Nonlinear
