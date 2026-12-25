module

public import Mathlib
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! **prop:operator, the cuts.** The collar map `z ↦ z + χ(|z|/R) δ(z/|z|)` moves the round cut `|z| = R` to the actual cut `R e + δ(e)`. If `δ = O(ε R)` with
derivatives, it is a homeomorphism of the plane, at a half centre of the closed half plane, of relative size `O(ε)` at the scale `R`; it is the identity off the
collar and preserves the edge and its transverse normal line. -/
noncomputable section
open Set Metric
open scoped ContDiff NNReal
namespace Steklov.Realization.Analytic.Collar

/-- The plane, or the closed half plane at a half centre. -/
def side (half : Bool) : Set ℂ := if half then {z | 0 ≤ z.re} else univ

theorem side_convex (half : Bool) : Convex ℝ (side half) := by
  cases half
  · exact convex_univ
  · exact convex_halfSpace_re_ge 0

theorem side_unique (half : Bool) : UniqueDiffOn ℝ (side half) := by
  cases half
  · exact uniqueDiffOn_univ
  · refine uniqueDiffOn_convex (side_convex true) ⟨1, ?_⟩
    refine mem_interior.mpr ⟨{z : ℂ | 0 < z.re}, fun z hz => (le_of_lt hz : 0 ≤ z.re), isOpen_lt continuous_const Complex.continuous_re, ?_⟩
    simp

theorem side_smul {half : Bool} {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ side half) : (r : ℂ) * z ∈ side half := by
  cases half
  · exact mem_univ _
  · change 0 ≤ ((r : ℂ) * z).re
    rw [Complex.re_ofReal_mul]; exact mul_nonneg hr hz

/-- The nearest point of the side. -/
def clip (half : Bool) (z : ℂ) : ℂ := if half then ⟨max 0 z.re, z.im⟩ else z

theorem clip_mem (half : Bool) (z : ℂ) : clip half z ∈ side half := by
  cases half
  · exact mem_univ _
  · exact le_max_left 0 z.re

theorem clip_of_mem {half : Bool} {z : ℂ} (hz : z ∈ side half) : clip half z = z := by
  cases half
  · rfl
  · apply Complex.ext
    · exact max_eq_right hz
    · rfl

theorem clip_dist (half : Bool) (z w : ℂ) : ‖clip half z - clip half w‖ ≤ ‖z - w‖ := by
  cases half
  · exact le_rfl
  · rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, clip, ite_true]
    have h : |max 0 z.re - max 0 w.re| ≤ |z.re - w.re| := by
      have := abs_max_sub_max_le_abs z.re w.re 0
      rwa [max_comm z.re, max_comm w.re] at this
    have := mul_self_le_mul_self (abs_nonneg _) h
    rw [abs_mul_abs_self, abs_mul_abs_self] at this
    linarith

/-- **Perturbations of the identity.** If `ψ` is `κ`-Lipschitz on the side, `κ < 1`, and at a half centre is tangential along the edge, then `z ↦ z + ψ z` is
a bi-Lipschitz bijection of the side that maps the edge onto itself. -/
theorem perturbation {half : Bool} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) {ψ : ℂ → ℂ} (h : ∀ z ∈ side half, ∀ w ∈ side half, ‖ψ z - ψ w‖ ≤ κ * ‖z - w‖)
    (he : half = true → ∀ z : ℂ, z.re = 0 → (ψ z).re = 0) :
    BijOn (fun z => z + ψ z) (side half) (side half) ∧
      (∀ z ∈ side half, ∀ w ∈ side half, (1 - κ) * ‖z - w‖ ≤ ‖(z + ψ z) - (w + ψ w)‖ ∧ ‖(z + ψ z) - (w + ψ w)‖ ≤ (1 + κ) * ‖z - w‖) ∧
      (half = true → BijOn (fun z => z + ψ z) {z | z.re = 0} {z | z.re = 0}) := by
  have bi : ∀ z ∈ side half, ∀ w ∈ side half, (1 - κ) * ‖z - w‖ ≤ ‖(z + ψ z) - (w + ψ w)‖ ∧ ‖(z + ψ z) - (w + ψ w)‖ ≤ (1 + κ) * ‖z - w‖ := by
    intro z hz w hw
    have e : (z + ψ z) - (w + ψ w) = (z - w) + (ψ z - ψ w) := by ring
    have h1 := h z hz w hw
    have h2 := norm_add_le (z - w) (ψ z - ψ w)
    have h3 := norm_sub_le ((z - w) + (ψ z - ψ w)) (ψ z - ψ w)
    rw [add_sub_cancel_right] at h3
    rw [e]
    constructor <;> linarith
  have inj : InjOn (fun z => z + ψ z) (side half) := by
    intro z hz w hw e
    have h1 := (bi z hz w hw).1
    have e' : z + ψ z = w + ψ w := e
    rw [e', sub_self, norm_zero] at h1
    have : ‖z - w‖ ≤ 0 := by
      by_contra hc
      have := mul_pos (by linarith : 0 < 1 - κ) (not_le.mp hc)
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have maps : MapsTo (fun z => z + ψ z) (side half) (side half) := by
    intro z hz
    cases half
    · exact mem_univ _
    · have hz' : 0 ≤ z.re := hz
      have h1 := h z hz ⟨0, z.im⟩ (le_refl (0 : ℝ))
      have h2 : ‖z - ⟨0, z.im⟩‖ = z.re := by
        have : z - ⟨0, z.im⟩ = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_of_nonneg hz']
      have h3 := (Complex.abs_re_le_norm (ψ z - ψ ⟨0, z.im⟩)).trans h1
      rw [Complex.sub_re, he rfl ⟨0, z.im⟩ rfl, sub_zero, h2] at h3
      change 0 ≤ (z + ψ z).re
      rw [Complex.add_re]
      nlinarith [(abs_le.mp h3).1]
  have surj : SurjOn (fun z => z + ψ z) (side half) (side half) := by
    intro y hy
    let T : ℂ → ℂ := fun z => y - ψ (clip half z)
    have hT : ContractingWith ⟨κ, hκ0⟩ T := by
      refine ⟨by exact_mod_cast hκ, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have : T z - T w = ψ (clip half w) - ψ (clip half z) := by simp only [T]; ring
      rw [this, norm_sub_rev]
      exact (h _ (clip_mem half z) _ (clip_mem half w)).trans (mul_le_mul_of_nonneg_left (clip_dist half z w) hκ0)
    obtain ⟨z, hz⟩ : ∃ z, T z = z := ⟨_, hT.fixedPoint_isFixedPt⟩
    have hs : z ∈ side half := by
      cases half
      · exact mem_univ _
      · by_contra hc
        have hc' : z.re < 0 := not_le.mp hc
        have h1 := congrArg Complex.re hz
        simp only [T, Complex.sub_re] at h1
        rw [he rfl (clip true z) (max_eq_left hc'.le), sub_zero] at h1
        have : 0 ≤ y.re := hy
        linarith
    refine ⟨z, hs, ?_⟩
    simp only [T, clip_of_mem hs] at hz
    change z + ψ z = y
    linear_combination -hz
  refine ⟨⟨maps, inj, surj⟩, bi, fun hh => ?_⟩
  subst hh
  have ed (z : ℂ) (hz : z.re = 0) : z ∈ side true := (le_of_eq hz.symm : 0 ≤ z.re)
  refine ⟨fun z hz => ?_, inj.mono ed, fun y hy => ?_⟩
  · change (z + ψ z).re = 0
    rw [Complex.add_re, he rfl z hz, show z.re = 0 from hz, add_zero]
  · obtain ⟨z, hz, e⟩ := surj (ed y hy)
    refine ⟨z, ?_, e⟩
    have hz' : 0 ≤ z.re := hz
    have h1 := (bi z hz ⟨0, z.im⟩ (le_refl (0 : ℝ)))
    have h3 := (Complex.abs_re_le_norm (ψ z - ψ ⟨0, z.im⟩)).trans (h z hz ⟨0, z.im⟩ (le_refl (0 : ℝ)))
    have h2 : ‖z - ⟨0, z.im⟩‖ = z.re := by
      have : z - ⟨0, z.im⟩ = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [this, Complex.norm_real, Real.norm_of_nonneg hz']
    rw [Complex.sub_re, he rfl ⟨0, z.im⟩ rfl, sub_zero, h2] at h3
    have e1 := congrArg Complex.re e
    change (z + ψ z).re = y.re at e1
    rw [Complex.add_re, show y.re = 0 from hy] at e1
    change z.re = 0
    nlinarith [(abs_le.mp h3).1]

/-- The unit ring on the given side. -/
def unitRing (half : Bool) : Set ℂ := side half ∩ {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}

theorem ring_open : IsOpen {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem unitRing_unique (half : Bool) : UniqueDiffOn ℝ (unitRing half) := (side_unique half).inter ring_open

/-- The direction. -/
def dir (w : ℂ) : ℂ := ‖w‖⁻¹ • w

theorem norm_dir {w : ℂ} (hw : w ≠ 0) : ‖dir w‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem dir_mem {half : Bool} {w : ℂ} (hw : w ∈ side half) (h0 : w ≠ 0) : dir w ∈ unitRing half := by
  refine ⟨?_, ?_⟩
  · rw [dir, Complex.real_smul]; exact side_smul (inv_nonneg.mpr (norm_nonneg _)) hw
  · change 1 / 2 < ‖dir w‖ ∧ ‖dir w‖ < 2
    rw [norm_dir h0]; norm_num

theorem dir_smooth {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ dir w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id

/-- The displacement of the collar map at scale one. -/
def shift (χ : ℝ → ℝ) (G : ℂ → ℂ) (w : ℂ) : ℂ := χ ‖w‖ • G (dir w)

/-- The displacement is bounded, with derivatives, by the displacement of the cut. -/
theorem shift_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (half : Bool) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℂ → ℂ) (ε : ℝ), 0 ≤ ε → ContDiffOn ℝ n G (unitRing half) →
      (∀ j ≤ n, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j G (unitRing half) w‖ ≤ ε) →
      ContDiffOn ℝ n (shift χ G) (side half) ∧ ∀ j ≤ n, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (shift χ G) (side half) w‖ ≤ C * ε := by
  let K : Set ℂ := {w | 2 / 3 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (3 / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => ?_
    rw [mem_closedBall_zero_iff]; exact hw.2
  have K0 {w : ℂ} (hw : w ∈ K) : w ≠ 0 := by
    rintro rfl
    have := hw.1
    rw [norm_zero] at this
    norm_num at this
  have sc {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => χ ‖w‖) w := hχ.contDiffAt.comp w (contDiffAt_norm ℝ hw)
  have bd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (hf : ∀ w ≠ 0, ContDiffAt ℝ ∞ f w) :
      ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ n, ∀ w ∈ K, ‖iteratedFDeriv ℝ j f w‖ ≤ D := by
    have (j : ℕ) : ∃ D : ℝ, ∀ w ∈ K, ‖iteratedFDeriv ℝ j f w‖ ≤ D :=
      hK.exists_bound_of_continuousOn fun w hw => ((hf w (K0 hw)).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
    choose D hD using this
    refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |D j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun j hj w hw => ?_⟩
    have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < n + 1))
    linarith [hD j w hw, le_abs_self (D j)]
  obtain ⟨D₁, hD₁, d₁⟩ := bd fun w hw => dir_smooth hw
  obtain ⟨D₂, hD₂, d₂⟩ := bd fun w hw => sc hw
  refine ⟨2 ^ n * D₂ * (n.factorial * D₁ ^ n), by positivity, fun G ε hε hG bG => ?_⟩
  have uR := unitRing_unique half
  have R0 {w : ℂ} (hw : w ∈ unitRing half) : w ≠ 0 := by
    rintro rfl
    have := hw.2.1
    rw [norm_zero] at this
    norm_num at this
  have sd : ContDiffOn ℝ n dir (unitRing half) := fun w hw => ((dir_smooth (R0 hw)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have sx : ContDiffOn ℝ n (fun w : ℂ => χ ‖w‖) (unitRing half) := fun w hw => ((sc (R0 hw)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have md : MapsTo dir (unitRing half) (unitRing half) := fun w hw => dir_mem hw.1 (R0 hw)
  have sR : ContDiffOn ℝ n (shift χ G) (unitRing half) := sx.smul (hG.comp sd md)
  have KR {w : ℂ} (hw : w ∈ K) (hs : w ∈ side half) : w ∈ unitRing half := ⟨hs, by linarith [hw.1], by linarith [hw.2]⟩
  -- off the collar the displacement vanishes
  have off {w : ℂ} (hw : w ∉ K) : shift χ G =ᶠ[nhds w] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with y hy
    have : χ ‖y‖ = 0 := by by_contra hc; exact hy (hs _ hc)
    simp only [shift, this, zero_smul]
  constructor
  · intro w hw
    by_cases hk : w ∈ K
    · exact ((sR w (KR hk hw)).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (ring_open.mem_nhds (KR hk hw).2)))
    · exact (contDiffAt_const.congr_of_eventuallyEq (off hk)).contDiffWithinAt
  · intro j hj w hw
    by_cases hk : w ∈ K
    · have hr := KR hk hw
      have e : iteratedFDerivWithin ℝ j (shift χ G) (side half) w = iteratedFDerivWithin ℝ j (shift χ G) (unitRing half) w :=
        (iteratedFDerivWithin_inter_open ring_open hr.2).symm
      rw [e]
      have jd (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i dir (unitRing half) w‖ ≤ D₁ := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv uR ((dir_smooth (R0 hr)).of_le (by exact_mod_cast le_top)) hr]; exact d₁ i hi w hk
      have jx (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i (fun w : ℂ => χ ‖w‖) (unitRing half) w‖ ≤ D₂ := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv uR ((sc (R0 hr)).of_le (by exact_mod_cast le_top)) hr]; exact d₂ i hi w hk
      have jG (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i (fun w => G (dir w)) (unitRing half) w‖ ≤ n.factorial * D₁ ^ n * ε := by
        have := norm_iteratedFDerivWithin_comp_le (n := i) (hG.of_le (by exact_mod_cast hi)) (sd.of_le (by exact_mod_cast hi)) le_rfl uR uR md hr
          (C := ε) (D := D₁) (fun k hk => bG k (hk.trans hi) _ (md hr)) fun k h1 hk => (jd k (hk.trans hi)).trans (le_self_pow₀ hD₁ (by omega))
        refine this.trans ?_
        calc (i.factorial : ℝ) * ε * D₁ ^ i = i.factorial * D₁ ^ i * ε := by ring
          _ ≤ n.factorial * D₁ ^ n * ε := by
            have := Nat.factorial_le hi
            gcongr
      refine (norm_iteratedFDerivWithin_smul_le sx (hG.comp sd md) uR hr (n := j) (by exact_mod_cast hj)).trans ?_
      calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * D₂ * (n.factorial * D₁ ^ n * ε) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
            exact mul_le_mul (mul_le_mul_of_nonneg_left (jx i (hi'.trans hj)) (by positivity)) (jG (j - i) (by omega)) (norm_nonneg _) (by positivity)
        _ = 2 ^ j * D₂ * (n.factorial * D₁ ^ n * ε) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            congr 2
            exact_mod_cast Nat.sum_range_choose j
        _ ≤ 2 ^ n * D₂ * (n.factorial * D₁ ^ n * ε) := by gcongr; norm_num
        _ = _ := by ring
    · rw [((off hk).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq (off hk).self_of_nhds j]
      rw [iteratedFDerivWithin_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      positivity

/-- A function that is symmetric about the edge has zero normal derivative there. -/
theorem normal_zero {f : ℂ → ℝ} (hf : ∀ z : ℂ, f ⟨-z.re, z.im⟩ = f z) {z : ℂ} (hz : z.re = 0) {L : ℂ →L[ℝ] ℝ} (h : HasFDerivAt f L z) : L 1 = 0 := by
  let ρ : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have e (w : ℂ) : ρ w = ⟨-w.re, w.im⟩ := by apply Complex.ext <;> simp [ρ]
  have ez : ρ z = z := by rw [e]; apply Complex.ext <;> simp [hz]
  have h1 : HasFDerivAt (f ∘ ρ) (L.comp ρ) z := HasFDerivAt.comp z (by rw [ez]; exact h) ρ.hasFDerivAt
  have h2 : f ∘ ρ = f := by funext w; simp only [Function.comp, e, hf]
  rw [h2] at h1
  have h3 := congrArg (fun T : ℂ →L[ℝ] ℝ => T 1) (h.unique h1)
  have h4 : ρ 1 = -1 := by simp [ρ]
  simp only [ContinuousLinearMap.comp_apply, h4, map_neg] at h3
  linarith

/-- The collar map of a cut of radius `R` with displacement `δ`, a function of the direction. -/
def collarMap (χ : ℝ → ℝ) (R : ℝ) (δ : ℂ → ℂ) (z : ℂ) : ℂ := z + χ (‖z‖ / R) • δ (dir z)

theorem collarMap_scale (χ : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (δ : ℂ → ℂ) (z : ℂ) :
    χ (‖z‖ / R) • δ (dir z) = R • shift χ (fun e => R⁻¹ • δ e) (R⁻¹ • z) := by
  have h1 : ‖R⁻¹ • z‖ = ‖z‖ / R := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have h2 : dir (R⁻¹ • z) = dir z := by
    rw [dir, h1, dir, smul_smul]
    congr 1
    by_cases h : ‖z‖ = 0
    · simp [h]
    · field_simp
  rw [shift, h1, h2, smul_comm (χ _) R⁻¹, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- **The cuts of prop:operator.** Let the actual cut be `R e + δ(e)`, `|e| = 1`, where `δ` is bounded by `ε R` with derivatives through order `n`, `ε ≤ ε₀`; at a
half centre let `δ` be tangential at the edge. Then `Φ z = z + χ(|z|/R) δ(z/|z|)` is a bijection of the plane (of the closed half plane), bi-Lipschitz with
constants `1 ± C ε`. It takes the round cut to the actual one, is the identity off `2R/3 ≤ |z| ≤ 3R/2`, and at the scale `R` differs from the identity by `C ε`
with derivatives through order `n`. At a half centre it maps the edge onto itself, and it maps the transverse normal line of the edge to itself if `∂_φ δ_y`
vanishes at the two endpoints. -/
theorem collar_map {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) (half : Bool) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (R ε : ℝ) (δ : ℂ → ℂ), 0 < R → 0 ≤ ε → ε ≤ ε₀ → ContDiffOn ℝ n δ (unitRing half) →
      (∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j δ (unitRing half) e‖ ≤ ε * R) →
      (half = true → ∀ e : ℂ, ‖e‖ = 1 → e.re = 0 → (δ e).re = 0) →
      let Φ := collarMap χ R δ
      BijOn Φ (side half) (side half) ∧
      (∀ z ∈ side half, ∀ w ∈ side half, (1 - C * ε) * ‖z - w‖ ≤ ‖Φ z - Φ w‖ ∧ ‖Φ z - Φ w‖ ≤ (1 + C * ε) * ‖z - w‖) ∧ C * ε ≤ 1 / 2 ∧
      (∀ e : ℂ, ‖e‖ = 1 → Φ (R • e) = R • e + δ e) ∧ (∀ z, ¬ (2 / 3 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * R) → Φ z = z) ∧
      ContDiffOn ℝ n (fun w => R⁻¹ • Φ (R • w) - w) (side half) ∧
      (∀ j ≤ n, ∀ w ∈ side half, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side half) w‖ ≤ C * ε) ∧
      (half = true → BijOn Φ {z | z.re = 0} {z | z.re = 0} ∧
        ((∀ e : ℂ, ‖e‖ = 1 → e.re = 0 → (fderivWithin ℝ δ (unitRing half) e 1).im = 0) →
          ∀ z : ℂ, z.re = 0 → (fderivWithin ℝ Φ (side half) z 1).im = 0)) := by
  obtain ⟨C, hC, bound⟩ := shift_bound hχ hs half n
  refine ⟨1 / (2 * (C + 1)), C, by positivity, hC, ?_⟩
  intro R ε δ hR hε hε0 hδ bδ ed Φ
  have small : C * ε ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε0
    linarith
  let G : ℂ → ℂ := fun e => R⁻¹ • δ e
  have hG : ContDiffOn ℝ n G (unitRing half) := hδ.const_smul R⁻¹
  obtain ⟨sm, bd⟩ := bound G ε hε hG fun j hj e he => by
    have : iteratedFDerivWithin ℝ j G (unitRing half) e = R⁻¹ • iteratedFDerivWithin ℝ j δ (unitRing half) e :=
      iteratedFDerivWithin_const_smul_apply (a := R⁻¹) (f := δ) ((hδ e he).of_le (by exact_mod_cast hj)) (unitRing_unique half) he
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR, mul_comm R]
    exact bδ j hj e he
  have lip : ∀ z ∈ side half, ∀ w ∈ side half, ‖shift χ G z - shift χ G w‖ ≤ C * ε * ‖z - w‖ := fun z hz w hw =>
    (side_convex half).norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (sm.differentiableOn (by exact_mod_cast (by omega : n ≠ 0)))
      (fun x hx => by rw [← norm_iteratedFDerivWithin_one _ (side_unique half x hx)]; exact bd 1 hn x hx) hw hz
  have sS {z : ℂ} (hz : z ∈ side half) : R⁻¹ • z ∈ side half := by rw [Complex.real_smul]; exact side_smul (by positivity) hz
  let ψ : ℂ → ℂ := fun z => χ (‖z‖ / R) • δ (dir z)
  have lipψ : ∀ z ∈ side half, ∀ w ∈ side half, ‖ψ z - ψ w‖ ≤ C * ε * ‖z - w‖ := by
    intro z hz w hw
    simp only [ψ, collarMap_scale χ hR]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
    refine (mul_le_mul_of_nonneg_left (lip _ (sS hz) _ (sS hw)) hR.le).trans (le_of_eq ?_)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have χ0 {r : ℝ} (hr : ¬ (2 / 3 ≤ r ∧ r ≤ 3 / 2)) : χ r = 0 := by by_contra hc; exact hr (hs r hc)
  have off {z : ℂ} (hz : ¬ (2 / 3 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * R)) : ψ z = 0 := by
    have : χ (‖z‖ / R) = 0 := χ0 (by rwa [le_div_iff₀ hR, div_le_iff₀ hR])
    simp only [ψ, this, zero_smul]
  have edψ : half = true → ∀ z : ℂ, z.re = 0 → (ψ z).re = 0 := by
    intro hh z hz
    by_cases h0 : z = 0
    · rw [off (by rw [h0, norm_zero]; intro h; linarith [h.1, mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hR])]; rfl
    · have : (δ (dir z)).re = 0 := ed hh _ (norm_dir h0) (by simp [dir, hz])
      simp only [ψ, Complex.real_smul, Complex.re_ofReal_mul, this, mul_zero]
  obtain ⟨p1, p2, p3⟩ := perturbation (mul_nonneg hC hε) (by linarith) lipψ edψ
  have eS : (fun w => R⁻¹ • Φ (R • w) - w) = shift χ G := by
    funext w
    simp only [Φ, collarMap, collarMap_scale χ hR, smul_add, smul_smul, inv_mul_cancel₀ hR.ne', one_smul, G]
    ring
  refine ⟨p1, p2, small, ?_, fun z hz => ?_, by rw [eS]; exact sm, by rw [eS]; exact bd, fun hh => ⟨p3 hh, fun hd z hz => ?_⟩⟩
  · intro e he
    have n1 : ‖R • e‖ = R := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hR.le]
    have n2 : dir (R • e) = e := by rw [dir, n1, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    simp only [Φ, collarMap, n1, n2, div_self hR.ne', h1, one_smul]
  · change z + ψ z = z
    rw [off hz, add_zero]
  · have zs : z ∈ side half := by subst hh; exact (le_of_eq hz.symm : 0 ≤ z.re)
    by_cases hk : 2 / 3 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * R
    · have z0 : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hk
        linarith [hk.1, mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hR]
      have ns : ∀ w : ℂ, ‖(⟨-w.re, w.im⟩ : ℂ)‖ = ‖w‖ := fun w => by simp [Complex.norm_def, Complex.normSq_apply]
      have dn := contDiffAt_norm ℝ (n := 1) z0
      have d1 : HasFDerivAt (fun w : ℂ => χ (‖w‖ / R)) _ z := (((hχ.of_le (by simp)).contDiffAt.comp z (dn.div_const R)).differentiableAt one_ne_zero).hasFDerivAt
      have d2 : HasFDerivAt (fun w : ℂ => ‖w‖⁻¹) _ z := ((dn.inv (norm_ne_zero_iff.mpr z0)).differentiableAt one_ne_zero).hasFDerivAt
      have l1 := normal_zero (fun w => by rw [ns]) hz d1
      have l2 := normal_zero (fun w => by rw [ns]) hz d2
      have d3 : HasFDerivAt dir _ z := d2.smul (hasFDerivAt_id z)
      have d4 := ((hδ.differentiableOn (by exact_mod_cast (by omega : n ≠ 0))) _ (dir_mem zs z0)).hasFDerivWithinAt
      have d5 := (d4.comp z d3.hasFDerivWithinAt (s := side half ∩ {w | w ≠ 0}) fun w hw => dir_mem hw.1 hw.2)
      have d6 : HasFDerivWithinAt (fun w => δ (dir w)) _ (side half) z :=
        (hasFDerivWithinAt_inter (isOpen_ne.mem_nhds z0)).mp d5
      have d7 : HasFDerivWithinAt Φ _ (side half) z := (hasFDerivWithinAt_id z _).add (d1.hasFDerivWithinAt.smul d6)
      rw [d7.fderivWithin (side_unique half z zs)]
      have q := hd _ (norm_dir z0) (by simp [dir, hz])
      have m : fderivWithin ℝ δ (unitRing half) (dir z) (((‖z‖⁻¹ : ℝ) : ℂ) * 1) = ((‖z‖⁻¹ : ℝ) : ℂ) * fderivWithin ℝ δ (unitRing half) (dir z) 1 := by
        rw [← Complex.real_smul, map_smul, Complex.real_smul]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, l1, l2, zero_smul,
        add_zero, Complex.add_im, Complex.one_im, Complex.real_smul, Complex.im_ofReal_mul, m, q, mul_zero]
    · have oc : IsOpen {w : ℂ | ¬ (2 / 3 * R ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2 * R)} :=
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)).isOpen_compl
      have e : Φ =ᶠ[nhds z] id := by
        filter_upwards [oc.mem_nhds hk] with w hw
        change w + ψ w = w
        rw [off hw, add_zero]
      rw [(e.filter_mono nhdsWithin_le_nhds).fderivWithin_eq e.self_of_nhds, fderivWithin_id (side_unique half z zs)]
      simp


end Steklov.Realization.Analytic.Collar
