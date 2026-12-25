module

public import SteklovLean.Realization.Assembly.ChartCovers
public import SteklovLean.Realization.Assembly.ReadHeight

@[expose] public section

/-! **The pieces near a cut.** `N` is the chart of a neck on `DN`, `X` that of a sheet on `DX`, `Zc` the chart across the cut on `K` (the plane at a full cut, the closed strip at a half cut), with `N ∘ g = Zc = X ∘ m`. `CutLink.covers_near`: the two pieces together cover a neighbourhood in `M`.
`CutLink.only_cut`: near the cut the two pieces meet only in the points of the cut. The surjectivity of `g` and `m` is not needed: a common point lies in `M`, so it is a value of `Zc`. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ


/-- An immersed chart is injective near the point, on its domain. -/
theorem EdgeChart.injOn_near {M : Set ExteriorAmbient} {D : Set Pl} {Y : Pl → ExteriorAmbient} {r : ℝ} {ξ z : Pl} (ch : EdgeChart M D ξ r Y z) (hr : 0 < r) : ∃ A ∈ 𝓝 z, InjOn Y (A ∩ D) := by
  obtain ⟨E, sE, eq, low, -⟩ := ch.extends_
  obtain ⟨L, -, left⟩ := exists_left_inverse sE (edge_injective hr low)
  refine ⟨_, inter_mem left (mem_nhdsWithin_iff_eventually.mp eq), fun a ha b hb e => ?_⟩
  have e1 : E a = E b := by rw [← ha.1.2 ha.2, ← hb.1.2 hb.2]; exact e
  exact (ha.1.1.symm.trans (congrArg L e1)).trans hb.1.1

/-- The data at the point `p` of a cut. -/
structure CutLink (M : Set ExteriorAmbient) (N X Zc : Pl → ExteriorAmbient) (g m : Pl → Pl) (DN DX K : Set Pl) (p : Pl) : Prop where
  mem : p ∈ K
  zero : p.1 = 0
  covers : 𝓝[M] (Zc p) ≤ map Zc (𝓝[K] p)
  contG : ContinuousWithinAt g K p
  contM : ContinuousWithinAt m K p
  neck : ∀ᶠ x in 𝓝[K] p, N (g x) = Zc x
  sheet : ∀ᶠ x in 𝓝[K] p, X (m x) = Zc x
  left : ∀ᶠ x in 𝓝[K] p, g x ∈ DN ↔ x.1 ≤ 0
  right : ∀ᶠ x in 𝓝[K] p, m x ∈ DX ↔ 0 ≤ x.1
  contN : ContinuousWithinAt N DN (g p)
  contX : ContinuousWithinAt X DX (m p)
  intoN : ∀ᶠ a in 𝓝[DN] (g p), N a ∈ M
  intoX : ∀ᶠ a in 𝓝[DX] (m p), X a ∈ M
  /-- `N` and `X` are injective near the cut, also a little beyond it. -/
  injN : ∃ A ∈ 𝓝 (g p), ∃ KN : Set Pl, DN ⊆ KN ∧ (∀ᶠ x in 𝓝[K] p, g x ∈ KN) ∧ InjOn N (A ∩ KN)
  injX : ∃ B ∈ 𝓝 (m p), ∃ KX : Set Pl, DX ⊆ KX ∧ (∀ᶠ x in 𝓝[K] p, m x ∈ KX) ∧ InjOn X (B ∩ KX)

variable {M : Set ExteriorAmbient} {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {DN DX K : Set Pl} {p : Pl}

/-- **The two pieces cover a neighbourhood of a point of the cut.** -/
theorem CutLink.covers_near (h : CutLink M N X Zc g m DN DX K p) {A B : Set Pl} (hA : A ∈ 𝓝 (g p)) (hB : B ∈ 𝓝 (m p)) : N '' (A ∩ DN) ∪ X '' (B ∩ DX) ∈ 𝓝[M] (Zc p) := by
  refine h.covers (mem_map.mpr ?_)
  filter_upwards [h.contG hA, h.contM hB, h.neck, h.sheet, h.left, h.right] with x h1 h2 h3 h4 h5 h6
  rcases le_total x.1 0 with q | q
  · exact .inl ⟨g x, ⟨h1, h5.mpr q⟩, h3⟩
  · exact .inr ⟨m x, ⟨h2, h6.mpr q⟩, h4⟩

/-- **Near the cut the two pieces are embedded and meet only in the cut.** -/
theorem CutLink.only_cut (h : CutLink M N X Zc g m DN DX K p) {W : Set Pl} (hW : W ∈ 𝓝[K] p) : ∃ A ∈ 𝓝 (g p), ∃ B ∈ 𝓝 (m p), InjOn N (A ∩ DN) ∧ InjOn X (B ∩ DX) ∧
    ∀ a ∈ A ∩ DN, ∀ b ∈ B ∩ DX, N a = X b → ∃ x ∈ W ∩ K, x.1 = 0 ∧ a = g x ∧ b = m x := by
  obtain ⟨A, hA, KN, sN, gN, iN⟩ := h.injN
  obtain ⟨B, hB, KX, sX, mX, iX⟩ := h.injX
  -- the good points of the chart across the cut
  have good : ∀ᶠ x in 𝓝[K] p, x ∈ W ∩ K ∧ g x ∈ A ∩ KN ∧ m x ∈ B ∩ KX ∧ N (g x) = Zc x ∧ X (m x) = Zc x ∧ (g x ∈ DN ↔ x.1 ≤ 0) ∧ (m x ∈ DX ↔ 0 ≤ x.1) := by
    filter_upwards [hW, self_mem_nhdsWithin, h.contG hA, gN, h.contM hB, mX, h.neck, h.sheet, h.left, h.right] with x a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 using ⟨⟨a0, a1⟩, ⟨a2, a3⟩, ⟨a4, a5⟩, a6, a7, a8, a9⟩
  have img := h.covers (image_mem_map good)
  have t : Tendsto N (𝓝[DN] (g p)) (𝓝[M] (Zc p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, h.intoN⟩
    have := h.contN
    rwa [ContinuousWithinAt, h.neck.self_of_nhdsWithin h.mem] at this
  refine ⟨_, inter_mem hA (mem_nhdsWithin_iff_eventually.mp (t img)), B, hB, iN.mono (inter_subset_inter inter_subset_left sN), iX.mono (inter_subset_inter_right _ sX), fun a ha b hb e => ?_⟩
  obtain ⟨x, ⟨b0, b1, b2, b3, b4, b5, b6⟩, hx⟩ := ha.1.2 ha.2
  have ea : a = g x := iN ⟨ha.1.1, sN ha.2⟩ b1 (hx.symm.trans b3.symm)
  have eb : b = m x := iX ⟨hb.1, sX hb.2⟩ b2 (e.symm.trans (hx.symm.trans b4.symm))
  exact ⟨x, b0, le_antisymm (b5.mp (ea ▸ ha.2)) (b6.mp (eb ▸ hb.2)), ea, eb⟩


end Steklov.Realization.Nonlinear
