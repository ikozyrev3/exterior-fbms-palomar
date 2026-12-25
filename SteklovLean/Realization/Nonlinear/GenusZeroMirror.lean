module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Analytic.GenusZeroGlued
public import SteklovLean.Realization.Finite.DoublingFreeBoundaryFamilies
public import SteklovLean.Realization.Nonlinear.MirrorCollar
public import SteklovLean.Realization.Nonlinear.MirrorCollarChart
public import SteklovLean.Realization.Nonlinear.MirrorMiddle

@[expose] public section

/-! **The charts of the doubling with genus zero are symmetric.** For the reflection of the polygon in the direction of the mark `k` the half bridges and the collar charts at the marks `j` and `polygonReflect k j` are mirror images
(`genusZero_charts_mirror`): `Y' (σ, -φ) = mirror (Y (σ, φ))` and `Z' (conj y) = mirror (Z y)`, in the ambient space. This holds for every member of the common family, for small `d`. -/
noncomputable section
open scoped Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Circ" => AddCircle (2 * Real.pi)

/-- The data of the collars of the member are symmetric. -/
theorem genusZero_data_mirror (b : ℕ) [NeZero b] {r α K : ℝ} (hK : 0 < K) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (a : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
    polygonFields d B v → polygonMarks d B → (∀ i, forcedHalfData (genusZeroNativeData b d) (genusZeroWaist b d) d α K i (B i) (v i)) →
    ∀ {ω : Circ} {ς : Equiv.Perm (ZMod b)}, DoublingMirror (genusZeroNativeData b d) ω ς → ∀ j,
      (∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * Real.sqrt (genusZeroWaist b d)) ^ 2 → uncurry (B (ς j)) (flp x) = uncurry (B j) x) ∧
      (∀ x ∈ halfCollar (Real.sqrt (genusZeroWaist b d)), gapPlane (v (ς j)) (flp x) = gapPlane (v j) x) ∧
      (∀ s, ∀ x ∈ BridgeScale.halfAnnulus (Real.sqrt (genusZeroWaist b d)), a.outerData (ς j) s (flp x) = a.outerData j s x) ∧
      articleBridgeMiddleGraphTraceFreeCoefficient (B (ς j)) = articleBridgeMiddleGraphTraceFreeCoefficient (B j) ∧
      SmallHalf (genusZeroWaist b d) (articleBridgeMiddleGraphTraceFreeCoefficient (B j)) (Real.sqrt (genusZeroWaist b d)) := by
  have gp := genusZeroGamma_pos b
  obtain ⟨ε₁, hε₁, even⟩ := polygonMarks_even
  obtain ⟨ε₂, hε₂, gaps⟩ := polygonFields_mirror
  obtain ⟨ε₃, hε₃, uniq⟩ := sheetUnique_of_small
  have sm0 : 0 < min (min (ε₁ / 5) (ε₂ / 5)) (min ε₃ (min (1 / 2) (1 / (10 + 3 * K / 4)))) := by positivity
  filter_upwards [waist_eventually_small gp sm0, window_collar_height (U := Fin 0) (V := ZMod b) gp, genusZero_window_height b one_pos one_pos, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d sm size w1 hd hd1 a B v hf hk hD ω ς hm j
  change 0 < d at hd
  have ht : 0 < genusZeroWaist b d := genusZeroWaist_pos b d
  have hρ : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr ht
  have sm := sm _ le_rfl
  change Real.sqrt (genusZeroWaist b d) ≤ _ at sm
  simp only [le_min_iff] at sm
  obtain ⟨⟨s1, s2⟩, s3, s4, s5⟩ := sm
  have ev := even b d hd hd1.le (by linarith) B hk
  have norm_le (x : Pl) (hx : x.1 ^ 2 + x.2 ^ 2 ≤ (4 * Real.sqrt (genusZeroWaist b d)) ^ 2) : ‖x‖ ≤ 4 * Real.sqrt (genusZeroWaist b d) :=
    max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) (by positivity)) (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) (by positivity))
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  refine ⟨fun x hx => (ev j (ς j) x (norm_le x hx)).1, gaps b d hd hd1.le ht (by linarith) B v hf hk hm j, ?_, ?_, ?_⟩
  · refine fun s x hx => outerData_mirror hm a (fun i k y hy => ?_) j s hx
    obtain ⟨p1, -, -⟩ := a.source_spec i k hy
    have h1 := size _ le_rfl (genusZeroNativeData b d) (fun k => Fin.elim0 k) w1.2.2 i _ p1.1
    have q (p : HalfCylinder (Real.artanh (realizationCriticalParameter d))) : 1 ≤ ‖annulusCylinderPosition (realizationCriticalParameter d) p‖ ∧ ‖articleAnnulusCylinderNormal (realizationCriticalParameter d) p‖ = 1 := by
      obtain ⟨t, θ⟩ := p
      induction θ using QuotientAddGroup.induction_on with
      | H θ =>
        rw [show ((θ : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))) = ((θ : ℝ) : AddCircle (2 * Real.pi)) from rfl, annulusCylinderPosition_coe, articleAnnulusCylinderNormal_coe]
        refine ⟨annulusPosition_norm_ge_one_of_boundary hc.1 hc.2 t.2, ?_⟩
        have h := annulusNormal_unit (t : ℝ) θ
        rw [real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (annulusNormal (t : ℝ) θ)]
    obtain ⟨q1, q2⟩ := q (a.source i k y)
    exact uniq _ _ q1 q2 (h1.trans (s3.trans (le_mul_of_one_le_right hε₃.le q1)))
  · exact traceFree_congr (r := 4 * Real.sqrt (genusZeroWaist b d)) (by positivity) fun x hx => (ev j (ς j) x hx).2
  · have sq := Real.mul_self_sqrt ht.le
    have hD' := hD j
    have hR : 0 < articleInitialErrorMatchingRadius (genusZeroWaist b d) := by
      change 0 < 5 / 2 * Real.sqrt (genusZeroWaist b d); positivity
    have k0 := articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six _ α (B j) hR hD'.2.2.2.2.2.2.2.1
    have k1 : |articleBridgeMiddleGraphTraceFreeCoefficient (B j)| ≤ 3 * K := by
      refine k0.trans ?_
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hD'.2.2.2.2.2.2.2.2.1 (by norm_num)).trans_eq (by ring)
    refine ⟨ht, by nlinarith, ?_⟩
    rw [le_div_iff₀ (by positivity)] at s5
    have t1 : genusZeroWaist b d ≤ Real.sqrt (genusZeroWaist b d) := by nlinarith
    have t2 : genusZeroWaist b d * (10 + |articleBridgeMiddleGraphTraceFreeCoefficient (B j)| / 4) ≤ 1 := by
      calc _ ≤ Real.sqrt (genusZeroWaist b d) * (10 + 3 * K / 4) := mul_le_mul t1 (by linarith) (by positivity) hρ.le
        _ ≤ 1 := s5
    calc genusZeroWaist b d ^ 2 * (10 + |articleBridgeMiddleGraphTraceFreeCoefficient (B j)| / 4) = genusZeroWaist b d * (genusZeroWaist b d * (10 + |articleBridgeMiddleGraphTraceFreeCoefficient (B j)| / 4)) := by ring
      _ ≤ genusZeroWaist b d * 1 := mul_le_mul_of_nonneg_left t2 ht.le
      _ = _ := mul_one _

/-- **The half bridges and the collar charts of a member are symmetric.** -/
theorem genusZero_charts_mirror (b : ℕ) [NeZero b] {χ ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {r α K : ℝ} (hK : 0 < K) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (a : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r)
    (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), polygonFields d B v → polygonMarks d B → (∀ i, forcedHalfData (genusZeroNativeData b d) (genusZeroWaist b d) d α K i (B i) (v i)) →
    ∀ (k j : Fin b) {c : ℝ}, (c : Circ) = articleRegularPolygonAngle b k + articleRegularPolygonAngle b k →
      (∀ {S σ φ : ℝ}, 0 ≤ S - 1 → 2 ≤ Real.cosh (S - 1) → genusZeroWaist b d * Real.cosh σ ≤ 3 * Real.sqrt (genusZeroWaist b d) → |φ| ≤ Real.pi / 2 →
        halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b (polygonReflect k j))) (doublingHalfNeck a χ ψ S (residue b (polygonReflect k j)) (B (residue b (polygonReflect k j))) (v (residue b (polygonReflect k j))) (σ, -φ)) =
          planeMirror (c : Circ) (halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b j)) (doublingHalfNeck a χ ψ S (residue b j) (B (residue b j)) (v (residue b j)) (σ, φ)))) ∧
      ∀ {sign : ℝ} {Z Z' : ℂ → E3}, IsCanonicalCollar a (residue b j) (B (residue b j)) (v (residue b j)) sign Z → IsCanonicalCollar a (residue b (polygonReflect k j)) (B (residue b (polygonReflect k j))) (v (residue b (polygonReflect k j))) sign Z' →
        ∀ y ∈ side true, 3 / 4 * (5 / 2 * Real.sqrt (genusZeroWaist b d)) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt (genusZeroWaist b d)) → Z' ((starRingEnd ℂ) y) = planeMirror (c : Circ) (Z y) := by
  obtain ⟨ε, hε, collar⟩ := CanonicalCollar.mirror
  filter_upwards [genusZero_data_mirror b (r := r) (α := α) hK, waist_eventually_small (genusZeroGamma_pos b) (show 0 < ε / 7 by positivity), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d data sm hd hd1 a B v hf hk hD k j c hc
  change 0 < d at hd
  have ht : 0 < genusZeroWaist b d := genusZeroWaist_pos b d
  have sm := sm _ le_rfl
  change Real.sqrt (genusZeroWaist b d) ≤ _ at sm
  have cp := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have hm := genusZero_mirror d k hc
  obtain ⟨p1, p2, p3, p4, p5⟩ := data a B v hf hk hD hm (residue b j)
  have ang := hm.angle (residue b j)
  rw [residueReflect_residue] at p1 p2 p3 p4 ang
  refine ⟨fun {S σ φ} hS hS2 hσ hφ => ?_, fun {sign Z Z'} hZ hZ' y y0 y1 y2 => ?_⟩
  · have one (i : ZMod b) : genusZeroWaist b d * (genusZeroNativeData b d).boundaryWeight i = genusZeroWaist b d := mul_one _
    have force (i : ZMod b) : finiteDoublingBoundaryForce d (genusZeroNativeData b d) i = 0 := genusZeroNativeData_boundary_force_zero b ⟨hd, hd1⟩ i
    unfold doublingHalfNeck
    simp only [one, force, mul_zero, zero_div, p4]
    rw [← planeMirror_halfFrame _ ang]
    exact congrArg _ (neckPiece_mirror hψ p5 hS hS2 p1 p2 p3 (v := (σ, φ)) hφ hσ)
  · obtain ⟨Φ, ξ, f, H, C⟩ := hZ
    obtain ⟨Φ', ξ', f', H', C'⟩ := hZ'
    rw [← residueReflect_residue] at C' p1 p2 p3
    exact collar cp.1 cp.2 ht (by linarith) hm a (residue b j) C C' p1 p2 p3 y y0 y1 y2


end Steklov.Realization.Nonlinear
