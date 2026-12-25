module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Analytic.CollarMap
public import SteklovLean.Realization.Finite.InitialDoublingInner
public import SteklovLean.Realization.Finite.InitialFullAnnulus
public import SteklovLean.Realization.Finite.InitialFullSmooth
public import SteklovLean.Realization.Finite.InitialHalfDone

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

@[expose] public section

/-! **prop:operator, the gap of the plateau on the ring of a centre.** `wide_ring`: a function with a scaled `C^{4,α}` bound on the wide annulus `ρ/8 < |x| < 16ρ` has the same
bound for its first derivatives on the unit ring at every scale `ρ/4 ≤ s ≤ 8ρ`, up to the edge of a half centre. `full_gap_wide_ring`: the gap of the plateaus at the full centres of the doubling, as a function
on the whole ring, is bounded by `C τ |log τ|`. -/
noncomputable section
open Set Metric Filter Topology Function Manifold
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter
namespace Steklov.Realization.Analytic.Collar
open Jets
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Plane" => ℝ × ℝ

theorem wide_ring (half : Bool) {α ρ ε s : ℝ} {u : ℂ → ℝ} (hρ : 0 < ρ) (s1 : ρ / 4 ≤ s) (s2 : s ≤ 8 * ρ)
    (m : MemScaledHolder (AuxGraph.domain half ρ) 4 α ρ fun x => u (complexPlaneIsometry.symm x))
    (n : scaledHolderNorm (AuxGraph.domain half ρ) 4 α ρ (fun x => u (complexPlaneIsometry.symm x)) ≤ ε) :
    ContDiffOn ℝ 4 (fun w => u (s • w)) (unitRing half) ∧ ∀ j ≤ 4, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => u (s • w)) (unitRing half) w‖ ≤ 4096 * ε := by
  have hs : 0 < s := by linarith
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')).trans complexPlaneIsometry.toContinuousLinearEquiv
  have nw (w : ℂ) : ‖L w‖ = s * ‖w‖ := by
    change ‖complexPlaneIsometry (s • w)‖ = _
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hs.le]
  have nL : ‖(L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ s := ContinuousLinearMap.opNorm_le_bound _ hs.le fun x => (nw x).le
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans n
  let S := AuxGraph.domain half ρ
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => u (complexPlaneIsometry.symm x)
  have hu : UniqueDiffOn ℝ S := AuxGraph.domain_unique half ρ
  have e0 (w : ℂ) : (L w).ofLp 0 = s * w.re := by change (s • w).re = _; rw [Complex.smul_re, smul_eq_mul]
  let O : Set ℂ := {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  have oO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have eR : unitRing half = L ⁻¹' S ∩ O := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, ?_, fun h => ?_⟩, h2⟩
      · rw [nw]; nlinarith [h2.1]
      · rw [nw]; nlinarith [h2.2]
      · subst h; rw [e0]; exact mul_nonneg hs.le h1
    · rintro ⟨⟨-, -, h⟩, h2⟩
      refine ⟨?_, h2⟩
      cases half
      · exact mem_univ _
      · have := h rfl; rw [e0] at this; exact nonneg_of_mul_nonneg_right this hs
  have eu : (fun w => u (s • w)) = Q ∘ L := by
    funext w
    change _ = u (complexPlaneIsometry.symm (complexPlaneIsometry (s • w)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hS : UniqueDiffOn ℝ (L ⁻¹' S) := L.uniqueDiffOn_preimage_iff.mpr hu
  have sub : unitRing half ⊆ L ⁻¹' S := by rw [eR]; exact inter_subset_left
  rw [eu]
  refine ⟨(m.2.2.2.1.comp L.contDiff.contDiffOn fun _ h => h).mono sub, fun j hj w hw => ?_⟩
  have mw : L w ∈ S := sub hw
  rw [eR, iteratedFDerivWithin_inter_open oO hw.2, L.iteratedFDerivWithin_comp_right Q hu mw j]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have q1 : ENNReal.ofReal (ρ ^ j) * ENNReal.ofReal ‖iteratedFDerivWithin ℝ j Q S (L w)‖ ≤ eScaledHolderNorm S 4 α ρ Q := by
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (ρ ^ j) * eSupNormOn S (iteratedFDerivWithin ℝ j Q S)) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega : j < 4 + 1)))
    exact mul_le_mul_right (le_iSup (fun x : S => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j Q S x‖) ⟨L w, mw⟩) _
  rw [← ENNReal.ofReal_mul (by positivity)] at q1
  have q2 := ((ENNReal.ofReal_le_iff_le_toReal m.2.2.2.2.ne).mp q1).trans n
  calc _ ≤ ‖iteratedFDerivWithin ℝ j Q S (L w)‖ * (8 * ρ) ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (nL.trans s2) j) (norm_nonneg _)
    _ = 8 ^ j * (ρ ^ j * ‖iteratedFDerivWithin ℝ j Q S (L w)‖) := by rw [mul_pow]; ring
    _ ≤ 8 ^ 4 * ε := mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) q2 (by positivity) (by positivity)
    _ = _ := by norm_num

/-- **The gap of the plateaus at the full centres**, continued to the whole ring by the field on the catenoid. -/
theorem full_gap_wide_ring (γ b : ℕ) [NeZero γ] [NeZero b] {α K₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ (ε₀ r₀ K C : ℝ), 0 < ε₀ ∧ 0 < r₀ ∧ 0 < K ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (i : ZMod γ) (B gap : Plane → ℝ), fullMatchedData A τ d α K₀ i B gap →
        ∃ (B' : Plane → ℝ) (k : ℝ) (v : ℂ → ℝ), EqOn B B' (closedBall 0 (4 * Real.sqrt τ)) ∧ BridgeTail.MiddleGraph false α K r₀ k 0 0 B' ∧
          (∀ w ∈ ball (0 : Plane) ε₀, tangentProjection c (A.fullPole i).val (extChartAt (𝓡∂ 2) (A.fullPole i).val (A.fullPole i).val + increment w) ∈ ball (0 : Plane) r₀ →
            B' (tangentProjection c (A.fullPole i).val (extChartAt (𝓡∂ 2) (A.fullPole i).val (A.fullPole i).val + increment w)) =
              BridgeScale.height c (A.fullPole i).val (extChartAt (𝓡∂ 2) (A.fullPole i).val (A.fullPole i).val + increment w)) ∧
          (∀ x ∈ BridgeTail.ringP false (Real.sqrt τ), pull gap x = v x) ∧
          ∀ s : ℝ, Real.sqrt τ / 4 ≤ s → s ≤ 8 * Real.sqrt τ → ContDiffOn ℝ 4 (fun w => v (s • w)) (unitRing false) ∧
            ∀ j ≤ 4, ∀ w ∈ unitRing false, ‖iteratedFDerivWithin ℝ j (fun w => v (s • w)) (unitRing false) w‖ ≤ C * (τ * |Real.log τ|) := by
  obtain ⟨ε₀, r₀, K, hε₀, hr₀, hK, data⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨δs, hδs, source⟩ := full_source
  obtain ⟨C₁, δw, h₁, hδw, wide⟩ := wide_full_gap γ b ha ha1 hε₀ hr₀
  obtain ⟨εg, hεg, gapeq⟩ := full_gap_eq
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨ε₀, r₀, K, 4096 * C₁, hε₀, hr₀, hK, by positivity, ?_⟩
  filter_upwards [data, win, wide, matched_centres γ b, high_centres one_pos, waist_eventually gp (root_log_small (show 0 < min (min ε₀ (δs / 32)) (min (δw / 128) εg) by positivity)),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d data win wide hts high small hd hd1 F hF z hz c A τ i B gap hdata
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  obtain ⟨hv, _, _, _, hp, _, _, _, _, _, _, hsep, _⟩ := win F hF z hz
  have sm := (small _ hv).1
  change Real.sqrt τ ≤ _ at sm
  simp only [le_min_iff] at sm
  obtain ⟨⟨t₁, t₂⟩, t₃, t₄⟩ := sm
  let p := (A.fullPole i).val
  have hh := hts F hF z hz
  obtain ⟨up, _, Lp⟩ := high p.1 (hh i)
  obtain ⟨B', k, eB, mid, -, native⟩ := data τ ht t₁ A hp hh hsep K₀ i B gap hdata
  obtain ⟨q, hq⟩ := source c0 c1 p up Lp (32 * Real.sqrt τ) (by positivity) (by linarith)
  have hq' (x : ℂ) (hx : ‖x‖ < 32 * Real.sqrt τ) : physicalProjectedCoordinates p (q x) = (x.re, x.im) ∧ ‖cylinderPoleCoordinates p (q x)‖ ≤ 128 * Real.sqrt τ :=
    ⟨(hq x hx).1, (hq x hx).2.1.le.trans (by linarith only)⟩
  obtain ⟨mu, nu⟩ := wide F hF z hz i q (fun x hx => ⟨(hq' x hx).1, (hq' x hx).2.trans (by linarith)⟩) B' native
  have geq := gapeq d hd hd1 τ ht t₄ A α K₀ i B gap hdata (hp i) B' q eB hq'
  refine ⟨B', k, fun x => fullBaseDensity B' (x.re, x.im) * finiteDoublingField τ d A (q x), eB, mid, native, geq, fun s s1 s2 => ?_⟩
  obtain ⟨r1, r2⟩ := wide_ring false (u := fun x => fullBaseDensity B' (x.re, x.im) * finiteDoublingField τ d A (q x)) hρ s1 s2 mu nu
  exact ⟨r1, fun j hj w hw => (r2 j hj w hw).trans (le_of_eq (by ring))⟩


end Steklov.Realization.Analytic.Collar
