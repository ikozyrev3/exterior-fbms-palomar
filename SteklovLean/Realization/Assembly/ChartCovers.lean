module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Nonlinear.EdgeChart

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Flux
end SteklovLean.Realization.Flux

@[expose] public section

/-! **Charts that run in a surface cover a neighbourhood.** `covers_interior`: an immersed chart which runs in `M` near an interior point of its domain. `covers_edge`: near a point of the edge of its domain, if the edge runs in the sphere, `M` lies outside the ball and
the derivative across the edge is radial: a point across the edge would be inside the ball. The only hypothesis on `M` is that it has some chart at the point (`surfaceChart`). -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ


/-- The common step: `E = Φ ∘ T` with an open map `T`, and points of `M` near the point come from the domain of `E`. -/
theorem covers_of_transition {M : Set ExteriorAmbient} {Φ E : Pl → ExteriorAmbient} {D D' : Set Pl} {y p : Pl} (ch : surfaceChart M Φ D y) (hE : ContDiffAt ℝ 2 E p) (inj : Injective (fderiv ℝ E p)) (u : UniqueDiffWithinAt ℝ D' p) (mem : p ∈ D')
    {T : Pl → Pl} (sT : ContDiffAt ℝ 2 T p) (Tp : T p = y) (eq : ∀ᶠ q in 𝓝[D'] p, E q = Φ (T q)) (back : ∀ᶠ q in 𝓝 p, Φ (T q) ∈ M → q ∈ D') : 𝓝[M] (E p) ≤ map E (𝓝[D'] p) := by
  have e0 : E p = Φ y := by rw [← Tp]; exact eq.self_of_nhdsWithin mem
  have dT := (sT.differentiableAt (by norm_num)).hasFDerivAt
  have dΦ : HasFDerivAt Φ (fderiv ℝ Φ y) (T p) := by rw [Tp]; exact (ch.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have e1 : fderiv ℝ E p = (fderiv ℝ Φ y).comp (fderiv ℝ T p) :=
    u.eq (hE.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt ((HasFDerivAt.comp p dΦ dT).hasFDerivWithinAt.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin mem))
  have iT : Injective (fderiv ℝ T p) := fun a b h => inj (by rw [e1]; exact congrArg (fderiv ℝ Φ y) h)
  have sur : Surjective (fderiv ℝ T p) := (LinearMap.injective_iff_surjective (f := (fderiv ℝ T p).toLinearMap)).mp iT
  have op : map T (𝓝 p) = 𝓝 y := by
    rw [← Tp]; exact (sT.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr sur)
  intro A hA
  have hA' : ∀ᶠ q in 𝓝 p, q ∈ D' → E q ∈ A := eventually_nhdsWithin_iff.mp hA
  rw [e0, ← ch.nhds]
  have inM : ∀ᶠ d in 𝓝 y, d ∈ D → Φ d ∈ M := by
    have : ∀ᶠ X in 𝓝[M] (Φ y), X ∈ M := self_mem_nhdsWithin
    rw [← ch.nhds] at this
    exact eventually_nhdsWithin_iff.mp this
  refine eventually_nhdsWithin_iff.mpr ?_
  change ∀ᶠ d in 𝓝 y, d ∈ D → Φ d ∈ A
  rw [← op]
  rw [← op] at inM
  refine eventually_map.mpr ?_
  filter_upwards [eventually_map.mp inM, back, hA', eventually_nhdsWithin_iff.mp eq] with q h1 h2 h3 h4 hq
  have m := h2 (h1 hq)
  rw [← h4 m]
  exact h3 m

theorem edge_injective {E : Pl → ExteriorAmbient} {p : Pl} {r : ℝ} (hr : 0 < r) (low : ∀ v, r * ‖v‖ ≤ ‖fderiv ℝ E p v‖) : Injective (fderiv ℝ E p) :=
  (injective_iff_map_eq_zero _).mpr fun v hv => by
    have := low v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (by by_contra hn; push Not at hn; nlinarith)

/-- The covering for the chart `Y` from that for its extension. -/
theorem covers_congr {M : Set ExteriorAmbient} {Y E : Pl → ExteriorAmbient} {D : Set Pl} {p : Pl} (mem : p ∈ D) (eq : Y =ᶠ[𝓝[D] p] E) (h : 𝓝[M] (E p) ≤ map E (𝓝[D] p)) : 𝓝[M] (Y p) ≤ map Y (𝓝[D] p) := by
  rw [Filter.map_congr eq, eq.self_of_nhdsWithin mem]; exact h

/-- **Interior points.** -/
theorem covers_interior {M : Set ExteriorAmbient} {Φ Y : Pl → ExteriorAmbient} {D D' : Set Pl} {y p : Pl} {r : ℝ} {ξ : Pl} (ch : surfaceChart M Φ D y) (hr : 0 < r) (h : EdgeChart M D' ξ r Y p) (e : Φ y = Y p) (int : D' ∈ 𝓝 p) :
    𝓝[M] (Y p) ≤ map Y (𝓝[D'] p) := by
  obtain ⟨E, sE, eq, low, -⟩ := h.extends_
  have ez : Y p = E p := eq.self_of_nhdsWithin h.mem
  have into : ∀ᶠ q in 𝓝[D'] p, E q ∈ M := by filter_upwards [h.into, eq] with q a b; rwa [← b]
  obtain ⟨T, sT, Tp, hT⟩ := exists_transition ch sE (e.trans ez) h.mem into
  exact covers_congr h.mem eq (covers_of_transition ch sE (edge_injective hr low) (uniqueDiffWithinAt_of_mem_nhds int) h.mem sT Tp hT (mem_of_superset int fun q hq _ => hq))

/-- **Points of the edge.** Near `p` the domain is the half plane `0 ≤ l (q - p)`, the edge runs in the sphere, and the direction `ξ` is transversal to the edge. -/
theorem covers_edge {M : Set ExteriorAmbient} (ext : ∀ X ∈ M, 1 ≤ ‖X‖) {Φ Y : Pl → ExteriorAmbient} {D D' : Set Pl} {y p : Pl} {r : ℝ} {ξ : Pl} (ch : surfaceChart M Φ D y) (hr : 0 < r) (h : EdgeChart M D' ξ r Y p) (e : Φ y = Y p)
    (u : UniqueDiffWithinAt ℝ D' p) {l : Pl →L[ℝ] ℝ} (hl : l ξ ≠ 0) (half : ∀ᶠ q in 𝓝 p, q ∈ D' ↔ 0 ≤ l (q - p)) (edge : ∀ᶠ q in 𝓝 p, l (q - p) = 0 → ‖Y q‖ = 1) :
    𝓝[M] (Y p) ≤ map Y (𝓝[D'] p) := by
  obtain ⟨E, sE, eq, low, rad⟩ := h.extends_
  have ez : Y p = E p := eq.self_of_nhdsWithin h.mem
  have into : ∀ᶠ q in 𝓝[D'] p, E q ∈ M := by filter_upwards [h.into, eq] with q a b; rwa [← b]
  obtain ⟨T, sT, Tp, hT⟩ := exists_transition ch sE (e.trans ez) h.mem into
  refine covers_congr h.mem eq (covers_of_transition ch sE (edge_injective hr low) u h.mem sT Tp hT ?_)
  -- the square of the norm along the transversal direction
  have n1 : ‖E p‖ = 1 := by rw [← ez]; exact edge.self_of_nhds (by rw [sub_self, map_zero])
  obtain ⟨k, k0, hk⟩ := rad n1
  have sF : ContDiffAt ℝ 2 (fun q => Φ (T q)) p := ContDiffAt.comp p (by rw [Tp]; exact ch.smooth) sT
  have Fp : Φ (T p) = E p := (hT.self_of_nhdsWithin h.mem).symm
  have sρ : ContDiffAt ℝ 2 (fun q => ‖Φ (T q)‖ ^ 2) p := sF.norm_sq ℝ
  have dF : fderiv ℝ (fun q => Φ (T q)) p = fderiv ℝ E p :=
    u.eq ((sF.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hT (hT.self_of_nhdsWithin h.mem)) (sE.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  set ρ : Pl → ℝ := fun q => ‖Φ (T q)‖ ^ 2 with hρ
  let n : Pl := (l ξ)⁻¹ • ξ
  have ln : l n = 1 := by simp only [n, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hl
  have dρ : fderiv ℝ ρ p n = 2 * ((l ξ)⁻¹ * k) := by
    have a := ((sF.differentiableAt (by norm_num)).hasFDerivAt.norm_sq).fderiv
    have b := congrArg (fun A => A n) a
    refine b.trans ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, dF, n, map_smul, hk, Fp, real_inner_self_eq_norm_sq, n1, smul_eq_mul]
    norm_num
    try ring
  have c0 : fderiv ℝ ρ p n ≠ 0 := by rw [dρ]; exact mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero hl) k0)
  have ρp : ρ p = 1 := by simp only [hρ, Fp, n1, one_pow]
  have line : Tendsto (fun t : ℝ => p + t • n) (𝓝 0) (𝓝 p) := by
    have : Continuous fun t : ℝ => p + t • n := by fun_prop
    simpa using this.tendsto 0
  have cpos : 0 < fderiv ℝ ρ p n := by
    refine lt_of_le_of_ne ?_ c0.symm
    have d : HasDerivAt (fun t : ℝ => ρ (p + t • n)) (fderiv ℝ ρ p n) 0 := by
      have a : HasDerivAt (fun t : ℝ => p + t • n) n 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add p
      have b : HasFDerivAt ρ (fderiv ℝ ρ p) (p + (0 : ℝ) • n) := by simpa using (sρ.differentiableAt (by norm_num)).hasFDerivAt
      exact b.comp_hasDerivAt 0 a
    refine ge_of_tendsto d.tendsto_slope_zero_right ?_
    filter_upwards [(line.mono_left nhdsWithin_le_nhds).eventually half, (line.mono_left nhdsWithin_le_nhds).eventually (eventually_nhdsWithin_iff.mp hT), (line.mono_left nhdsWithin_le_nhds).eventually (eventually_nhdsWithin_iff.mp into), self_mem_nhdsWithin]
      with t h1 h2 h3 (t0 : 0 < t)
    have m : p + t • n ∈ D' := h1.mpr (by rw [add_sub_cancel_left, map_smul, ln, smul_eq_mul, mul_one]; exact t0.le)
    have b : 1 ≤ ρ (p + t • n) := by
      simp only [hρ, ← h2 m]
      exact one_le_pow₀ (ext _ (h3 m))
    rw [zero_add, zero_smul, add_zero, ρp]
    exact smul_nonneg (inv_nonneg.mpr t0.le) (by linarith)
  -- strict differentiability: a point across the edge is inside the ball
  set c := fderiv ℝ ρ p n with hc
  have ε0 : 0 < c / (2 * (‖n‖ + 1)) := by positivity
  have st := (sρ.hasStrictFDerivAt (by norm_num)).isLittleO.def ε0
  let π : Pl → Pl := fun q => q + (-l (q - p)) • n
  have cπ : Tendsto π (𝓝 p) (𝓝 p) := by
    have : Continuous π := by fun_prop
    simpa [π] using this.tendsto p
  have near : Tendsto (fun q => (π q, q)) (𝓝 p) (𝓝 (p, p)) := cπ.prodMk_nhds tendsto_id
  filter_upwards [near.eventually st, half, cπ.eventually edge, cπ.eventually half, cπ.eventually (eventually_nhdsWithin_iff.mp hT), cπ.eventually (eventually_nhdsWithin_iff.mp eq)] with q h1 h2 h3 h4 h5 h6 hq
  rw [h2]
  by_contra hn
  push Not at hn
  set t := -l (q - p) with ht
  have t0 : 0 < t := by rw [ht]; linarith
  have lπ : l (π q - p) = 0 := by
    have : π q - p = (q - p) + t • n := by simp only [π, ← ht]; abel
    rw [this, map_add, map_smul, ln, smul_eq_mul, ht]; ring
  have mπ : π q ∈ D' := h4.mpr lπ.ge
  have ρπ : ρ (π q) = 1 := by
    simp only [hρ, ← h5 mπ, ← h6 mπ, h3 lπ, one_pow]
  have ρq : 1 ≤ ρ q := one_le_pow₀ (ext _ hq)
  have dif : π q - q = t • n := by simp only [π, ← ht]; abel
  rw [dif, map_smul, ← hc, ρπ, smul_eq_mul, norm_smul t n, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos t0] at h1
  have b1 : c / (2 * (‖n‖ + 1)) * (t * ‖n‖) ≤ t * c / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos cpos t0, norm_nonneg n]
  have b2 := (abs_le.mp (h1.trans b1)).1
  nlinarith [mul_pos cpos t0]


end Steklov.Realization.Nonlinear
