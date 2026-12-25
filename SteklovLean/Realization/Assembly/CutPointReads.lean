module

public import SteklovLean.Realization.Assembly.CutMatching
public import SteklovLean.Realization.Assembly.CutReads

@[expose] public section

/-! **The height of `X_M` on the surface, at the points of the full cuts and of the half cuts**, for the known pieces of the surface. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_6bb1cdce_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem edgeChart_domain {M : Set ExteriorAmbient} {D D' : Set Pl} {ξ : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient} {z : Pl} (ch : EdgeChart M D ξ r Y z) (hz : z ∈ D') (e : 𝓝[D'] z = 𝓝[D] z) : EdgeChart M D' ξ r Y z := by
  obtain ⟨E, a, b, c, d⟩ := ch.extends_
  exact ⟨hz, by rw [e]; exact ch.into, E, a, by rw [e]; exact b, c, d⟩

/-- A map which is the identity along the cut has the derivative `(0,1)` along the cut, also at the ends of the cut. -/
theorem along_of_cut {g : Pl → Pl} {g' : Pl →L[ℝ] Pl} {c φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (dg : HasFDerivWithinAt g g' {x | |x.2| ≤ Real.pi / 2} (0, φ)) (cut : ∀ ψ, |ψ| ≤ Real.pi / 2 → g (0, ψ) = (c, ψ)) : g' (0, 1) = (0, 1) := by
  have hp := Real.pi_pos
  have d1 : HasDerivWithinAt (fun ψ : ℝ => ((0, ψ) : Pl)) (0, 1) (Icc (-(Real.pi / 2)) (Real.pi / 2)) φ := ((hasDerivAt_const φ (0 : ℝ)).prodMk (hasDerivAt_id φ)).hasDerivWithinAt
  have d2 : HasDerivWithinAt (fun ψ : ℝ => g (0, ψ)) (g' (0, 1)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) φ := dg.comp_hasDerivWithinAt φ d1 fun ψ hψ => abs_le.mpr hψ
  have d3 : HasDerivWithinAt (fun ψ : ℝ => ((c, ψ) : Pl)) (0, 1) (Icc (-(Real.pi / 2)) (Real.pi / 2)) φ := ((hasDerivAt_const φ c).prodMk (hasDerivAt_id φ)).hasDerivWithinAt
  have mem : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.mp hφ
  exact (uniqueDiffOn_Icc (by linarith) φ mem).eq_deriv _ (d2.congr (fun ψ hψ => (cut ψ (abs_le.mpr hψ)).symm) (cut φ hφ).symm) d3

theorem planeJac_injective {g : Pl → Pl} {p : Pl} (h : planeJac g p ≠ 0) : Injective (fderiv ℝ g p) :=
  (LinearMap.injective_iff_surjective (f := (fderiv ℝ g p).toLinearMap)).mpr fun w => planeJac_surjective h w

/-- `cut_reads` with the chart across the cut extended by the sheet. -/
theorem cut_reads_sheet {M : Set ExteriorAmbient} {w : ExteriorAmbient → ℝ} {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {DN DX EX K : Set Pl} {φ : ℝ} (L : CutLink M N X Zc g m DN DX K (0, φ)) (cK : Convex ℝ K)
    (fatL : (interior (K ∩ {x | x.1 ≤ 0})).Nonempty) (fatR : (interior (K ∩ {x | 0 ≤ x.1})).Nonempty)
    {rX : ℝ} (hrX : 0 < rX) (sub : DX ⊆ EX) (chX : EdgeChart M EX (1, 0) rX X (m (0, φ))) (sm : ContDiffAt ℝ 2 m (0, φ)) (jm : planeJac m (0, φ) ≠ 0) (mEX : ∀ᶠ x in 𝓝[K] ((0, φ) : Pl), m x ∈ EX)
    {S r ε : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (hε : |ε| = 1) (sD : DN ⊆ {q | |q.1| ≤ S}) (hr : 0 < r) (chN : EdgeChart M DN (0, 1) r N (g (0, φ))) {g' : Pl →L[ℝ] Pl} (dg : HasFDerivWithinAt g g' K (0, φ)) (g1 : g' (0, 1) = (0, 1))
    (nm : ‖N (g (0, φ))‖ = 1 → Jets.heightJet hS.le U 2 (g (0, φ)) = 0)
    {u : Pl → ℝ} (su : ContDiffWithinAt ℝ 2 u K (0, φ)) (wu : ∀ᶠ x in 𝓝[K] ((0, φ) : Pl), w (Zc x) = u x) (uU : ∀ x : Pl, x.1 ≤ 0 → u x = ε * Jets.heightJet hS.le U 0 (g x)) :
    ReadsHeight M w K Zc (2 * ‖U‖ / r) (0, 1) (0, φ) := by
  obtain ⟨Ex, sx, ex, -, -⟩ := chX.extends_
  have tm : Tendsto m (𝓝[K] (0, φ)) (𝓝[EX] (m (0, φ))) := tendsto_nhdsWithin_iff.mpr ⟨L.contM, mEX⟩
  have eE : Zc =ᶠ[𝓝[K] ((0, φ) : Pl)] fun x => Ex (m x) := by
    filter_upwards [L.sheet, tm.eventually ex] with x h1 h2
    rw [← h1, h2]
  exact cut_reads L cK fatL fatR (sx.comp _ sm) eE hrX sub chX (sm.differentiableAt (by norm_num)).hasFDerivAt (planeJac_injective jm) hS U hε sD hr chN dg g1 nm su wu uU


end Steklov.Realization.Nonlinear
