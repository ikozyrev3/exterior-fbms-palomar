module

public import SteklovLean.Realization.Flux.GlobalHeight
public import SteklovLean.Realization.Nonlinear.EdgeChart

@[expose] public section

/-! **One height on a surface from its pieces.** `ReadsHeight`: near `Y z` the function `w` on `M` is read by the chart with edge `Y` as a `C²` function up to the edge, with a gradient bound and the Neumann condition. `heightOn_of_reads`: if this holds for one chart at
every point, then `w` is a height on `M` in the sense of `heightOn`, that is, in all charts of `M`. The result is general; it is used for the elements of `X_M`. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

/-- An immersion has a `C²` left inverse near a point. -/
theorem exists_left_inverse {E : Pl → ExteriorAmbient} {z : Pl} (h : ContDiffAt ℝ 2 E z) (inj : Injective (fderiv ℝ E z)) :
    ∃ L : ExteriorAmbient → Pl, ContDiffAt ℝ 2 L (E z) ∧ ∀ᶠ q in 𝓝 z, L (E q) = q := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ E z).toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  let P' : ExteriorAmbient →L[ℝ] Pl := LinearMap.toContinuousLinearMap P
  have e (v : Pl) : P' (fderiv ℝ E z v) = v := LinearMap.congr_fun hP v
  have hf : ContDiffAt ℝ 2 (fun q => P' (E q)) z := P'.contDiff.contDiffAt.comp z h
  have d : HasFDerivAt (fun q => P' (E q)) ((ContinuousLinearEquiv.refl ℝ Pl : Pl ≃L[ℝ] Pl) : Pl →L[ℝ] Pl) z := by
    have k := P'.hasFDerivAt.comp z (h.differentiableAt (by norm_num)).hasFDerivAt
    have : P'.comp (fderiv ℝ E z) = ((ContinuousLinearEquiv.refl ℝ Pl : Pl ≃L[ℝ] Pl) : Pl →L[ℝ] Pl) := ContinuousLinearMap.ext e
    rw [this] at k
    exact k
  refine ⟨fun X => hf.localInverse d (by norm_num) (P' X), ?_, ?_⟩
  · exact ContDiffAt.comp (E z) (hf.to_localInverse d (by norm_num)) P'.contDiff.contDiffAt
  · exact (hf.hasStrictFDerivAt' d (by norm_num)).eventually_left_inverse

/-- The function `w` on `M` is read at `Y z` by the chart `Y` on `D`: it is `C²` there, `κ` bounds the gradient measured on the surface, `ξ` is the radial direction on the sphere. -/
structure ReadsHeight (M : Set ExteriorAmbient) (w : ExteriorAmbient → ℝ) (D : Set Pl) (Y : Pl → ExteriorAmbient) (κ : ℝ) (ξ z : Pl) : Prop where
  chart : ∃ r : ℝ, 0 < r ∧ EdgeChart M D ξ r Y z
  unique : UniqueDiffWithinAt ℝ D z
  covers : 𝓝[M] (Y z) ≤ map Y (𝓝[D] z)
  smooth : ContDiffWithinAt ℝ 2 (w ∘ Y) D z
  grad : ∀ v, |fderivWithin ℝ (w ∘ Y) D z v| ≤ κ * ‖fderivWithin ℝ Y D z v‖
  neumann : ‖Y z‖ = 1 → fderivWithin ℝ (w ∘ Y) D z ξ = 0

/-- **Change of the chart**: a second chart `Φ` of `M` at the same point factors through the first one. -/
theorem ReadsHeight.change {M : Set ExteriorAmbient} {w : ExteriorAmbient → ℝ} {D : Set Pl} {Y : Pl → ExteriorAmbient} {κ : ℝ} {ξ z : Pl} (h : ReadsHeight M w D Y κ ξ z) {Φ : Pl → ExteriorAmbient} {D' : Set Pl} {y : Pl} (hΦ : surfaceChart M Φ D' y) (e : Φ y = Y z) :
    ContDiffWithinAt ℝ 2 (w ∘ Φ) D' y ∧ (∀ v, |fderivWithin ℝ (w ∘ Φ) D' y v| ≤ κ * ‖fderiv ℝ Φ y v‖) ∧ (‖Y z‖ = 1 → ∀ v, fderiv ℝ Φ y v = -Φ y → fderivWithin ℝ (w ∘ Φ) D' y v = 0) := by
  obtain ⟨r, hr, hch⟩ := h.chart
  obtain ⟨E, sE, eq, low, rad⟩ := hch.extends_
  have ez : Y z = E z := eq.self_of_nhdsWithin hch.mem
  have inj : Injective (fderiv ℝ E z) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have := low v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (by by_contra hn; push Not at hn; nlinarith)
  obtain ⟨L, sL, left⟩ := exists_left_inverse sE inj
  have LX : L (Φ y) = z := by rw [e, ez]; exact left.self_of_nhds
  let g : Pl → Pl := fun q => L (Φ q)
  have sg : ContDiffAt ℝ 2 g y := ContDiffAt.comp y (by rw [e, ez]; exact sL) hΦ.smooth
  have near : ∀ᶠ X in 𝓝[M] (Φ y), L X ∈ D ∧ Y (L X) = X ∧ E (L X) = X := by
    rw [e]
    refine h.covers (mem_map.mpr ?_)
    filter_upwards [eq, left.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h1 h2 h3
    have k : L (Y q) = q := by rw [h1]; exact h2
    exact ⟨by rw [k]; exact h3, by rw [k], by rw [k]; exact h1.symm⟩
  have near' : ∀ᶠ q in 𝓝[D'] y, g q ∈ D ∧ Y (g q) = Φ q ∧ E (g q) = Φ q := by
    rw [← hΦ.nhds] at near
    exact near
  have t : Tendsto g (𝓝[D'] y) (𝓝[D] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, near'.mono fun q h => h.1⟩
    have := sg.continuousAt.tendsto
    rw [show g y = z from LX] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ew : w ∘ Φ =ᶠ[𝓝[D'] y] (w ∘ Y) ∘ g := near'.mono fun q h => congrArg w h.2.1.symm
  have ew0 : (w ∘ Φ) y = ((w ∘ Y) ∘ g) y := ew.self_of_nhdsWithin hΦ.mem
  have u' : UniqueDiffWithinAt ℝ D' y := (uniqueDiffOn_convex hΦ.convex hΦ.fat) y hΦ.mem
  have gz : g y = z := LX
  have sm : ContDiffWithinAt ℝ 2 (w ∘ Φ) D' y := by
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ ew ew0
    refine ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin y (t := D) (by rw [gz]; exact h.smooth) sg.contDiffWithinAt ?_
    exact near'.mono fun q h => h.1
  have dg := (sg.differentiableAt (by norm_num)).hasFDerivAt
  have du : HasFDerivWithinAt (w ∘ Y) (fderivWithin ℝ (w ∘ Y) D z) D (g y) := by rw [gz]; exact (h.smooth.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have d1 : HasFDerivWithinAt (w ∘ Φ) ((fderivWithin ℝ (w ∘ Y) D z).comp (fderiv ℝ g y)) D' y :=
    (HasFDerivWithinAt.comp_of_tendsto y du dg.hasFDerivWithinAt (by rw [gz]; exact t)).congr_of_eventuallyEq ew ew0
  have dE : HasFDerivAt E (fderiv ℝ E z) (g y) := by rw [gz]; exact (sE.differentiableAt (by norm_num)).hasFDerivAt
  have d2 : HasFDerivWithinAt Φ ((fderiv ℝ E z).comp (fderiv ℝ g y)) D' y :=
    ((HasFDerivAt.comp y dE dg).hasFDerivWithinAt (s := D')).congr_of_eventuallyEq (near'.mono fun q h => h.2.2.symm) (near'.self_of_nhdsWithin hΦ.mem).2.2.symm
  have e2 : fderiv ℝ Φ y = (fderiv ℝ E z).comp (fderiv ℝ g y) := u'.eq (hΦ.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt d2
  have dY : fderivWithin ℝ Y D z = fderiv ℝ E z := by
    rw [eq.fderivWithin_eq ez]; exact (sE.differentiableAt (by norm_num)).fderivWithin h.unique
  refine ⟨sm, fun v => ?_, fun n1 v hv => ?_⟩
  · rw [d1.fderivWithin u', e2, ← dY]
    exact h.grad _
  · obtain ⟨l, l0, hl⟩ := rad (by rw [← ez]; exact n1)
    have hA : fderiv ℝ g y v = -l⁻¹ • ξ := by
      refine inj ?_
      have k : fderiv ℝ E z (fderiv ℝ g y v) = -E z := by
        have := congrArg (fun T => T v) e2
        rw [← ez, ← e, ← hv]; exact this.symm
      rw [k, map_smul, hl, smul_smul, neg_mul, inv_mul_cancel₀ l0, neg_one_smul]
    rw [d1.fderivWithin u']
    change fderivWithin ℝ (w ∘ Y) D z (fderiv ℝ g y v) = 0
    rw [hA, map_smul, h.neumann n1, smul_zero]

/-- **A function which is read at every point by one chart is a height on the surface**, in all charts. `s` is the scale function: the gradient in the chart is at most `μ / s`. -/
theorem heightOn_of_reads {M : Set ExteriorAmbient} {w s : ExteriorAmbient → ℝ} {μ : ℝ} (bound : ∀ X ∈ M, |w X| ≤ μ)
    (reads : ∀ X ∈ M, ∃ (D : Set Pl) (Y : Pl → ExteriorAmbient) (κ : ℝ) (ξ z : Pl), Y z = X ∧ ReadsHeight M w D Y κ ξ z ∧ κ ≤ μ / s X) : heightOn M s μ w := by
  have at' {Φ : Pl → ExteriorAmbient} {D' : Set Pl} {y : Pl} (hΦ : surfaceChart M Φ D' y) : Φ y ∈ M := by
    have : ∀ᶠ X in 𝓝[M] (Φ y), X ∈ M := self_mem_nhdsWithin
    rw [← hΦ.nhds] at this
    exact (eventually_map.mp this).self_of_nhdsWithin hΦ.mem
  refine ⟨fun Φ D' y hΦ _ => ?_, bound, fun Φ D' y hΦ _ v => ?_, fun Φ D' y hΦ _ n1 v hv => ?_⟩
  · obtain ⟨D, Y, κ, ξ, z, e, h, -⟩ := reads _ (at' hΦ)
    exact (h.change hΦ e.symm).1
  · obtain ⟨D, Y, κ, ξ, z, e, h, hκ⟩ := reads _ (at' hΦ)
    exact ((h.change hΦ e.symm).2.1 v).trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))
  · obtain ⟨D, Y, κ, ξ, z, e, h, -⟩ := reads _ (at' hΦ)
    exact (h.change hΦ e.symm).2.2 (by rw [e]; exact n1) v hv


end Steklov.Realization.Nonlinear
