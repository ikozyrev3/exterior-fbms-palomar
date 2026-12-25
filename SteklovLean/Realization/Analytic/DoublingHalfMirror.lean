module

public import SteklovLean.Realization.Analytic.DoublingFullMirror
public import SteklovLean.Realization.Analytic.HalfBridgeSymmetry
public import SteklovLean.Realization.Analytic.HalfNeckMirror
public import SteklovLean.Realization.Analytic.HalfOuterMirror
public import SteklovLean.Realization.Finite.DoublingFreeBoundaryFamilies

@[expose] public section

/-! **The half bridges of the doublings are mirror images in space.** For small `d` and all small forces the half bridges at the centres `j` and `-j`, built from any matched data, are carried to each other by the reflection of space (`doubling_half_necks_mirror`). The boundary forces at `j` and `-j` are opposite and need not vanish. -/
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.FraserSargentProperEmbedding
namespace Steklov.Realization.Analytic
open Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror

theorem halfNeck_reflected {γ b : ℕ} [NeZero γ] [NeZero b] {d τ r : ℝ} (ht : 0 < τ) {A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)} (hA : FiniteDoublingDataReflected A) (a : collarAtlas A τ d r) {χ ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    {S : ℝ} (hS : 0 ≤ S - 1) (hS2 : 2 ≤ Real.cosh (S - 1)) (j : ZMod b) {B B' : ℝ → ℝ → ℝ} {v v' : ℂ → ℝ}
    (small : SmallHalfForce χ (τ * A.boundaryWeight j) (articleBridgeMiddleGraphTraceFreeCoefficient B) (τ * A.boundaryWeight j * finiteDoublingBoundaryForce d A j / realizationCriticalParameter d) (Real.sqrt τ))
    (hB : ∀ x : Pl, ‖x‖ ≤ 4 * Real.sqrt τ → uncurry B' (flp x) = uncurry B x) (hg : ∀ x ∈ halfCollar (Real.sqrt τ), gapPlane v' (flp x) = gapPlane v x)
    (ho : ∀ s, ∀ x ∈ BridgeScale.halfAnnulus (Real.sqrt τ), a.outerData (-j) s (flp x) = a.outerData j s x) {w : Pl} (hw : |w.2| ≤ Real.pi / 2) (hr : τ * A.boundaryWeight j * Real.cosh w.1 ≤ 3 * Real.sqrt τ) :
    halfFrame (realizationCriticalParameter d) (A.boundaryAngle (-j)) (doublingHalfNeck a χ ψ S (-j) B' v' (flp w)) = Mir (halfFrame (realizationCriticalParameter d) (A.boundaryAngle j) (doublingHalfNeck a χ ψ S j B v w)) := by
  have q0 : 0 < 4 * Real.sqrt τ := by have := Real.sqrt_pos.mpr ht; positivity
  have hB' : ∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * Real.sqrt τ) ^ 2 → uncurry B' (flp x) = uncurry B x := fun x hx =>
    hB x (max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) q0.le) (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) q0.le))
  have k : articleBridgeMiddleGraphTraceFreeCoefficient B' = articleBridgeMiddleGraphTraceFreeCoefficient B := traceFree_flp (B := uncurry B) (B' := uncurry B') q0 hB
  have wt : A.boundaryWeight (-j) = A.boundaryWeight j := hA.2.1 j
  have f := finiteDoublingBoundaryForce_reflection d A hA j
  have ang : A.boundaryAngle (-j) = -A.boundaryAngle j := hA.2.2.2.1 j
  have e : doublingHalfNeck a χ ψ S (-j) B' v' (flp w) = Mir (doublingHalfNeck a χ ψ S j B v w) := by
    unfold doublingHalfNeck
    rw [wt, f, k, mul_neg, neg_div]
    exact halfNeckPiece_mirror hψ small hS hS2 hB' hg ho hw hr
  rw [e, ang, halfFrame_reflected]

/-- The half bridges at `j` and `-j` are mirror images, for all matched data. -/
def HalfNecksMirror (χ ψ : ℝ → ℝ) {γ b : ℕ} [NeZero γ] [NeZero b] (d τ α K r : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)) : Prop :=
  ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), (∀ j, forcedHalfData A τ d α K j (B j) (v j)) →
    ∀ (j : ZMod b) (S : ℝ), 0 < S → τ * A.boundaryWeight j * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ w : Pl, |w.2| ≤ Real.pi / 2 → τ * A.boundaryWeight j * Real.cosh w.1 ≤ 3 * Real.sqrt τ →
      halfFrame (realizationCriticalParameter d) (A.boundaryAngle (-j)) (doublingHalfNeck a χ ψ S (-j) (B (-j)) (v (-j)) (flp w)) = Mir (halfFrame (realizationCriticalParameter d) (A.boundaryAngle j) (doublingHalfNeck a χ ψ S j (B j) (v j) w))

/-- **The half bridges of the doublings are mirror images in space.** -/
theorem doubling_half_necks_mirror (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (α K : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → ∀ r : ℝ, HalfNecksMirror χ ψ d (referenceWaist γ b d) α K r (referenceData γ b d z) := by
  obtain ⟨ε₁, h₁, refl⟩ := half_bridges_reflected
  obtain ⟨ε₂, h₂, sheet⟩ := outerSheet_reflected
  let N := (|K| + 1) ^ 2 * (10 + 3 * |K| / 4)
  have hN : 0 < N := by positivity
  let η := min (min (ε₁ / 5) ε₂) (min 1 (1 / (4 * N)))
  have hη : 0 < η := by positivity
  obtain ⟨_, _, win⟩ := matched_normal_window γ b hη one_pos
  filter_upwards [win, StackOuter.window_collar_height (U := ZMod γ) (V := ZMod b) (half_pos (doublingSourceGamma_pos γ b)), self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d win size hd hd1 F hF z hz r a B v hD j S hS hcut w hw hr
  change 0 < d at hd
  have hA := referenceData_reflected z
  have ht : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _
  obtain ⟨hv, -, -, -, -, high, small, -, sw, -⟩ := win F hF z hz
  have s0 : 0 < Real.sqrt (referenceWaist γ b d) := Real.sqrt_pos.mpr ht
  have hc01 := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have sm1 := small.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sm2 := small.trans ((min_le_left _ _).trans (min_le_right _ _))
  have sN : Real.sqrt (referenceWaist γ b d) * N ≤ 1 / 4 := by
    have := small.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨a0, -, a1, a2, -, -, -, m, n, -⟩ := hD j
  have hR : 0 < articleInitialErrorMatchingRadius (referenceWaist γ b d) := by
    change 0 < 5 / 2 * Real.sqrt (referenceWaist γ b d); positivity
  have kK : |articleBridgeMiddleGraphTraceFreeCoefficient (B j)| ≤ 3 * |K| := by
    refine (articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six _ α (B j) hR m).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left n (by norm_num)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg (articleInitialErrorMatchingRadius (referenceWaist γ b d)))]
  obtain ⟨t1, t2, t3, t4⟩ := thin_bounds (b := 0) (c := referenceWaist γ b d * (referenceData γ b d z).boundaryWeight j * finiteDoublingBoundaryForce d (referenceData γ b d z) j / realizationCriticalParameter d) (by positivity) s0 (small.trans ((min_le_right _ _).trans (min_le_left _ _))) sN a0 (by rw [Real.sq_sqrt ht.le]; exact a1) (by rw [abs_zero, zero_add]; exact a2)
  obtain ⟨S1, S2⟩ := cut_large a0 t4 hS hcut
  obtain ⟨hB, hg⟩ := refl hd hd1.le ht (by linarith) hA j (hD j) (hD (-j))
  refine halfNeck_reflected ht hA a hψ S1 S2 j ?_ hB hg ?_ hw hr
  · refine smallHalfForce_of_le hc he hs hn hm a0 t1 ?_ (by rwa [abs_zero, zero_add] at t3)
    exact (mul_le_mul_of_nonneg_left (by linarith) a0.le).trans t2
  · refine fun s x hx => collar_outerData_mirror hA a (fun i k y hy => ?_) j s hx
    obtain ⟨p1, -, -⟩ := a.source_spec i k hy
    have h1 := size _ hv (referenceData γ b d z) high sw i _ p1.1
    refine sheet ?_ (annulusCylinderPosition_exterior hc01.1 hc01.2 _) (h1.trans sm2)
    simp only [doublingSheets, finiteDoublingField_reflection _ d _ hA]


end Steklov.Realization.Analytic
