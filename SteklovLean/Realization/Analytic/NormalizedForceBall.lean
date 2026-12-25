module

public import SteklovLean.Realization.Analytic.DoublingUniformTheorems
public import SteklovLean.Realization.Analytic.ForceRadiusBranch
public import SteklovLean.Realization.Analytic.ReferenceInstanceScales
public import SteklovLean.Realization.Finite.ArticleReferenceWaist

@[expose] public section

/-! **thm:reference for the constructed doubling, with one cut radius on the force ball.** In the article the cut radius is `R = (5/2)√τ` with `τ` the
waist scale at `F = 0`, while the centres, their weights and the neck lengths are those of the balanced configuration with force `F`. The waist of the
bridge `e` is `τ` times the normalized weight of `e`, as in the construction of the bridges. For these data the reference operator is an isomorphism with polynomial bounds,
uniformly on the force ball. -/
noncomputable section
open scoped NNReal Topology
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
open SteklovLean.Realization.Finite (FiniteDoublingCoordinates doublingVarsigma doublingOffset doublingFullWeight doublingBoundaryWeight
  finiteDoublingWaistScale doublingSourceGamma IndependentDoublingForces)
open SteklovLean.Realization.Finite.ForceBallField (branchRadius referenceWaist referenceWaist_pos referenceWaist_ratio waist)
local instance localInstance_6e11e20d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {γ b : ℕ} [NeZero γ] [NeZero b] {D D' : ℝ} {y : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b)} {w : ℝ → ℝ}

/-- A scale `w` comparable to the waist scale of the path: the same logarithmic rate, and the ratio tends to one. -/
structure IsPathScale (γ b : ℕ) (D : ℝ) (y : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b)) (w : ℝ → ℝ) : Prop where
  pos : ∀ d, 0 < w d
  waist : ∀ᶠ d : ℝ in 𝓝[>] 0, |Real.log (w d) + doublingSourceGamma γ b / d| ≤ D * Real.log (1 / d)
  ratio : Tendsto (fun d => finiteDoublingWaistScale (doublingVarsigma (y d)) d / w d) (𝓝[>] 0) (𝓝 1)

/-- The heights of the path with the scale `w`. -/
def scaleOffsets (h : IsDoublingPath D y) (hw : IsPathScale γ b D y w) : ExactDoublingCentreOffsets (Fin γ) :=
  { pathOffsets h with
    waistScale := w
    waistScale_pos := .of_forall hw.pos
    waistScale_log_bound := by
      have := hw.waist
      rw [sourceGamma_eq] at this
      exact this }

/-- The weights normalized by the scale `w`. -/
def scaleWeight (z : FiniteDoublingCoordinates (ZMod γ) (ZMod b)) (d w : ℝ) : Fin γ ⊕ Fin b → ℝ :=
  fun e => finiteDoublingWaistScale (doublingVarsigma z) d / w *
    Sum.elim (fun i => doublingFullWeight z (residue γ i)) (fun j => doublingBoundaryWeight z (residue b j)) e

/-- The waists of the bridges relative to `w`. -/
def scaleWaists (h : IsDoublingPath D y) (hw : IsPathScale γ b D y w) : ExactDoublingBridgeWaists (Fin γ ⊕ Fin b) where
  kind := (pathWaists h).kind
  ratio := fun d => scaleWeight (y d) d (w d)
  ratio_tendsto := fun e => by
    have := hw.ratio.mul ((pathWaists h).ratio_tendsto e)
    rw [one_mul] at this
    exact this

/-- The full poles do not depend on the scale. -/
def scaleFullPoles (h : IsDoublingPath D y) (hw : IsPathScale γ b D y w) : ExactDoublingFullPoleFieldFamily γ :=
  fullPoleFieldFamily (scaleOffsets h hw) (pathFullAngles h) (pathOffsets_height h)

/-- **The data of the article at the force `F`**: heights, angles and regular values of the configuration with force `F`, the cut radius `(5/2)√w` and
the neck lengths `arcosh (R/a_e)`, where `a_e` is `w` times the normalized weight. -/
def normalizedData (r : ℝ) {d : ℝ} (hd : 0 < d) (F : IndependentDoublingForces γ b) (w : ℝ) : DoublingData γ b where
  R := 5 / 2 * Real.sqrt w
  s := -Real.log w
  len := fun e => stackingCutLength (-Real.log w) (scaleWeight (forcedCoordinates γ b r d F) d w e)
  height := (forcedData r hd F).height
  angleF := (forcedData r hd F).angleF
  angleH := (forcedData r hd F).angleH
  matrix := Real.log (5 / 2 * Real.sqrt w) • 1 + ((forcedData r hd F).matrix - Real.log (forcedData r hd F).R • 1)

/-- The data of the path with the scale `w`. -/
def scaleData (h : IsDoublingPath D y) (hw : IsPathScale γ b D y w) (d : ℝ) : DoublingData γ b where
  R := articleDoublingCutRadius (scaleOffsets h hw) d
  s := articleDoublingReferenceLogScale (scaleOffsets h hw) d
  len := articleDoublingReferenceNeckLength (scaleOffsets h hw) (scaleWaists h hw) d
  height := articleDoublingFullCentreHeight (scaleOffsets h hw) d
  angleF := (pathFullAngles h).angle d
  angleH := (pathHalfAngles h).angle d
  matrix := articleDoublingGreenMatrix (scaleOffsets h hw) (articleDoublingOmegaConjugatedPoleFieldRegularMatrix (scaleFullPoles h hw) (pathHalfPoles h)) d

/-- Along a choice of forces the two data agree. -/
theorem scaleData_eq {r : ℝ} {F : ℝ → IndependentDoublingForces γ b} (h : IsDoublingPath D fun d => forcedCoordinates γ b r d (F d))
    (hw : IsPathScale γ b D (fun d => forcedCoordinates γ b r d (F d)) w) {d : ℝ} (hd : 0 < d) : scaleData h hw d = normalizedData r hd (F d) (w d) := by
  have e : forcedData r hd (F d) = pathData h d := (pathData_congr h (spikePath_isPath hd _) (spikePath_self d _).symm).symm
  have m : (pathData h d).matrix - Real.log (pathData h d).R • (1 : Matrix (Fin γ ⊕ Fin b) (Fin γ ⊕ Fin b) ℝ) =
      articleDoublingOmegaConjugatedPoleFieldRegularMatrix (scaleFullPoles h hw) (pathHalfPoles h) d := add_sub_cancel_left _ _
  unfold normalizedData
  rw [e, m]
  rfl


/-- **The waist scale at `F = 0` is a scale for every choice of forces.** -/
theorem referenceWaist_isPathScale (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ D : ℝ, ∀ F : ℝ → IndependentDoublingForces γ b, (∀ᶠ d : ℝ in 𝓝[>] 0, ‖F d‖ ≤ d ^ 2) →
      IsDoublingPath D (fun d => forcedCoordinates γ b (branchRadius γ b) d (F d)) ∧
      IsPathScale γ b D (fun d => forcedCoordinates γ b (branchRadius γ b) d (F d)) (referenceWaist γ b) := by
  obtain ⟨-, ⟨D, hD⟩, -⟩ := branchRadius_isForceRadius γ b
  obtain ⟨C, hC, hr⟩ := referenceWaist_ratio γ b
  refine ⟨D, fun F hF => ⟨hD F hF, referenceWaist_pos γ b, (hD (fun _ => 0) (.of_forall fun d => by simpa using sq_nonneg d)).waist, ?_⟩⟩
  have h1 : Tendsto (fun d => Real.log (waist γ b (branchRadius γ b) d (F d) / referenceWaist γ b d)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun d => C * d) ?_ ?_
    · filter_upwards [hr, hF] with d h1 h2 using (h1 _ h2).1
    · have : Tendsto (fun d : ℝ => C * d) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  rw [Real.exp_zero] at h2
  exact h2.congr fun d => Real.exp_log (div_pos (SteklovLean.Realization.Finite.finiteDoublingWaistScale_pos _ _) (referenceWaist_pos γ b d))

/-- **From paths to the force ball, with the scale at `F = 0`.** -/
theorem normalized_of_paths {P : ℕ → ℝ → DoublingData γ b → Prop} (hm : ∀ k l d x, 0 < d → k ≤ l → P k d x → P l d x)
    (h : ∀ (D : ℝ) (y : ℝ → FiniteDoublingCoordinates (ZMod γ) (ZMod b)) (w : ℝ → ℝ) (h : IsDoublingPath D y) (hw : IsPathScale γ b D y w),
      ∃ k, ∀ᶠ d : ℝ in 𝓝[>] 0, P k d (scaleData h hw d)) :
    ∃ k, ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ hd : 0 < d, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      P k d (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)) := by
  obtain ⟨D, hD⟩ := referenceWaist_isPathScale γ b
  obtain ⟨k, hk⟩ := exists_forall_of_choice (p := fun d (F : IndependentDoublingForces γ b) => ‖F‖ ≤ d ^ 2)
    (P := fun k d F => ∀ hd : 0 < d, P k d (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)))
    (fun k l d F hd hkl hP hd' => hm k l d _ hd hkl (hP hd')) (.of_forall fun d => by simpa using sq_nonneg d) fun F hF => by
      obtain ⟨k, hk⟩ := h _ _ _ (hD F hF).1 (hD F hF).2
      refine ⟨k, hk.mono fun d hd hd0 => ?_⟩
      rwa [scaleData_eq _ _ hd0] at hd
  exact ⟨k, by filter_upwards [hk, self_mem_nhdsWithin] with d h1 (h2 : 0 < d) using ⟨h2, fun F hF => h1 F hF h2⟩⟩

variable {α : ℝ≥0}

/-- **thm:reference for the constructed doubling with `γ, b ≥ 1`**, with the cut radius `(5/2)√τ`, `τ` the waist scale at `F = 0`, and the centres and
weights at the force `F`: `𝒜₀` is an isomorphism, `‖𝒜₀⁻¹‖ ≤ k s^k` with `k` independent of `d` and `F`. -/
theorem normalized_reference_operator (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (A' : ℝ) (N' k : ℕ), 0 ≤ A' ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ hd : 0 < d, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).Reference χ hα1 δ C K1 Λ0 c0 N0 A' N' d k := by
  obtain ⟨A', N', hA', h'⟩ := exists_reference_operator hα hα1 N0 hδ.le hδ1.le hC hΛ0 hc0 hK1
  refine ⟨A', N', ?_⟩
  suffices h : ∃ k : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ hd : 0 < d, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).Reference χ hα1 δ C K1 Λ0 c0 N0 A' N' d k from h.imp fun k h => ⟨hA', h⟩
  refine normalized_of_paths (P := fun k d q => q.Reference χ hα1 δ C K1 Λ0 c0 N0 A' N' d k) (fun k l d q hd hkl h => ?_) fun D y w h hw => ?_
  · obtain ⟨hs, hd0, hd, hR, hF, hH, h⟩ := h
    exact ⟨hs, hd0, hd, hR, hF, hH, fun tF θF θH hc => (h tF θF θH hc).weaken (mul_pow_le_nat (one_le_logFactor _) (Nat.cast_le.mpr hkl) hkl)
      (mul_pow_le_nat hs (Nat.cast_le.mpr hkl) hkl)⟩
  · obtain ⟨A, B, N, n, hA, hB, h1⟩ := doubling_reference_theorem χ NeZero.one_le NeZero.one_le (scaleFullPoles h hw) (pathHalfPoles h) (scaleWaists h hw) rfl
      hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
    have hsT := articleDoublingReferenceLogScale_tendsto_atTop (scaleOffsets h hw)
    refine ⟨max (max ⌈A⌉₊ ⌈B⌉₊) (max N n), ?_⟩
    have k1 : A ≤ (max (max ⌈A⌉₊ ⌈B⌉₊) (max N n) : ℕ) := (Nat.le_ceil A).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _)))
    have k2 : B ≤ (max (max ⌈A⌉₊ ⌈B⌉₊) (max N n) : ℕ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _)))
    have k3 : N ≤ max (max ⌈A⌉₊ ⌈B⌉₊) (max N n) := (le_max_left _ _).trans (le_max_right _ _)
    have k4 : n ≤ max (max ⌈A⌉₊ ⌈B⌉₊) (max N n) := (le_max_right _ _).trans (le_max_right _ _)
    filter_upwards [h1, eventually_centre_far (scaleOffsets h hw), eventually_centre_top (scaleOffsets h hw),
      hsT.eventually (eventually_operator_small hB n), hsT.eventually (eventually_ge_atTop 1)] with d h1 a1 a2 a3 a4
    obtain ⟨hd0, hd, hF, hH, hinv⟩ := h1
    have hRe : articleDoublingCutRadius (scaleOffsets h hw) d = 5 / 2 * Real.exp (-articleDoublingReferenceLogScale (scaleOffsets h hw) d / 2) :=
      articleDoublingReferenceCutRadius_eq_exp (scaleOffsets h hw) (hw.pos d)
    have hR : 0 < articleDoublingCutRadius (scaleOffsets h hw) d := hRe ▸ mul_pos (by norm_num) (Real.exp_pos _)
    refine ⟨a4, hd0, hd, hR, hF, hH, fun tF θF θH hc => ?_⟩
    have hop := h' χ (fun _ : Bool => doublingSheetData hd0 hd tF θF θH (scaleData h hw d).matrix) hR
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans a4) N)) (fun _ j => (a1 j).trans_eq (hc.1 j).symm)
      (fun _ j => (congrArg (· + 1) (hc.1 j)).trans_lt (a2 j)) (a3 _ hR hRe) (hinv tF θF θH hc.1 hc.2.1 hc.2.2)
    exact hop.weaken (mul_pow_le_nat (one_le_logFactor _) k2 k4) (mul_pow_le_nat a4 k1 k3)

/-- **Scale functions exist on these sheets**, uniformly on the force ball. -/
theorem normalized_reference_scales (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ hd : 0 < d, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ (hd1 : d ≤ 1 / 2) tF θF θH, (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).Centres tF θF θH →
        HasReferenceScales (fun _ : Bool => doublingSheetData hd hd1 tF θF θH (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).matrix)
          (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).R k (1 / d) := by
  obtain ⟨k, hk⟩ := normalized_of_paths (γ := γ) (b := b) (P := fun k d q => ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) tF θF θH, q.Centres tF θF θH →
      HasReferenceScales (fun _ : Bool => doublingSheetData hd hd1 tF θF θH q.matrix) q.R k (1 / d))
    (fun k l d q hd hkl h hd0 hd1 tF θF θH hc => (h hd0 hd1 tF θF θH hc).mono (Nat.cast_le.mpr hkl) (by positivity)) fun D y w h hw => by
      obtain ⟨K1, hK1, h1⟩ := doubling_reference_scales (scaleFullPoles h hw) (pathHalfPoles h)
      exact ⟨⌈K1⌉₊, h1.mono fun d h1 hd0 hd1 tF θF θH hc => (h1 hd0 hd1 tF θF θH hc).mono (Nat.le_ceil K1) (by positivity)⟩
  refine ⟨max k 1, le_max_right _ _, hk.mono fun d h => h.imp fun hd h F hF hd1 tF θF θH hc => ?_⟩
  exact (h F hF hd hd1 tF θF θH hc).mono (Nat.cast_le.mpr (le_max_left _ _)) (by positivity)


end Steklov.Realization.Analytic
