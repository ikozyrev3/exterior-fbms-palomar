module

public import SteklovLean.Realization.Nonlinear.ClosedJetExtension
public import SteklovLean.Realization.Nonlinear.CutCorner

@[expose] public section

/-! **The glued height is `C²` at all points of a half cut, end points on the free boundary included.** -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_4185ea6e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- **From the interior points to the end points.** `U` is the neck height, `v` the sheet height in the chart of the cut, `g` the coordinate change. -/
theorem glued_height_closed {S s : ℝ} (hS : 0 < S) (hs : |s| = 1) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) {g : Pl → Pl} {v : Pl → ℝ}
    (inner : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → ContDiffAt ℝ 2 (fun z => if z.1 ≤ 0 then s * heightJet hS.le U 0 (g z) else v z) (0, ψ)) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (sg : ContDiffWithinAt ℝ 2 g {x | |x.2| ≤ Real.pi / 2} (0, φ))
    (g0 : ∀ ψ : ℝ, |ψ| ≤ Real.pi / 2 → g (0, ψ) = (s * S, ψ)) (side : ∀ᶠ x in 𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl), x.1 ≤ 0 → s * (g x).1 ≤ S) (val : ∀ ψ : ℝ, |ψ| ≤ Real.pi / 2 → v (0, ψ) = s * heightJet hS.le U 0 (s * S, ψ))
    (ext : ∃ G : Pl → ℝ, ContDiffAt ℝ 2 G (0, φ) ∧ ∀ x ∈ cutStrip, G x = v x) :
    ContDiffWithinAt ℝ 2 (fun z => if z.1 ≤ 0 then s * heightJet hS.le U 0 (g z) else v z) {x | |x.2| ≤ Real.pi / 2} (0, φ) := by
  obtain ⟨E, sE, EU⟩ := heightJet_extension hS U hs φ
  obtain ⟨G, sG, eG⟩ := ext
  have h : ContDiffWithinAt ℝ 2 (fun x => s * E (g x)) {x | |x.2| ≤ Real.pi / 2} (0, φ) := contDiffWithinAt_const.mul (ContDiffAt.comp_contDiffWithinAt (g := E) (0, φ) (by rw [g0 φ hφ]; exact sE) sg)
  obtain ⟨F, sF, eF⟩ := strip_extension_left hφ h
  have tg : Tendsto g (𝓝[{x | |x.2| ≤ Real.pi / 2}] ((0, φ) : Pl)) (𝓝 (s * S, φ)) := by have := sg.continuousWithinAt.tendsto; rwa [g0 φ hφ] at this
  have k := side.and (tg.eventually EU)
  rw [eventually_nhdsWithin_iff] at k
  refine contDiffWithinAt_cut_end hφ sF sG ?_ (Eventually.of_forall fun x h1 h2 => ?_) inner
  · filter_upwards [k] with x h1 h2 h3
    obtain ⟨a, b⟩ := h1 h2
    rw [ite_eq_left h3, eF x h2 h3, b (a h3)]
  · rcases h2.lt_or_eq with q | q
    · rw [ite_eq_right (not_le.mpr q), eG x ⟨h2, h1⟩]
    · have e : x = (0, x.2) := Prod.ext q.symm rfl
      rw [ite_eq_left q.symm.le, eG x ⟨h2, h1⟩, e]
      exact (congrArg (fun y => s * heightJet hS.le U 0 y) (g0 x.2 h1)).trans (val x.2 h1).symm


end Steklov.Realization.Nonlinear
