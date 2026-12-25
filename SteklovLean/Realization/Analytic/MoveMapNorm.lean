module

public import SteklovLean.Realization.Analytic.MoveMap
public import SteklovLean.Realization.Analytic.PatchComposition
public import SteklovLean.Realization.Analytic.SheetPerturbationMap

@[expose] public section

/-! **prop:operator, lem:continuity: the identification of the sheets preserves the `C^{2,α}` norms.** The derivatives of `moveMap` are bounded by a constant that depends only on `ρ` and on a bound for
the sum of the displacements, not on the position of the centres. Hence `g ↦ g ∘ moveMap` is bounded in the `C^{2,α}` norms on convex sets. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Jets Filter
set_option autoImplicit false

theorem contDiff_two_of_smooth {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := contDiff_infty.mp h 2

theorem smoothJet_congr {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) (i : Fin 6) : smoothJet f i =ᶠ[𝓝 p] smoothJet g i := by
  have d {f g : ℝ × ℝ → ℝ} (h : f =ᶠ[𝓝 p] g) (w : ℝ × ℝ) : partialD w f =ᶠ[𝓝 p] partialD w g := (h.fderiv (𝕜 := ℝ)).mono fun q hq => by
    change fderiv ℝ f q w = fderiv ℝ g q w
    rw [hq]
  fin_cases i
  · exact h
  · exact d h _
  · exact d h _
  · exact d (d h _) _
  · exact d (d h _) _
  · exact d (d h _) _

theorem smoothJet_translate (g : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (i : Fin 6) : smoothJet (fun p => g (p - v)) i = fun p => smoothJet g i (p - v) := by
  have d (g : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : partialD w (fun p => g (p - v)) = fun p => partialD w g (p - v) := by
    funext p
    change fderiv ℝ (fun p => g (p - v)) p w = fderiv ℝ g (p - v) w
    rw [fderiv_comp_sub]
  fin_cases i
  · rfl
  · exact d g _
  · exact d g _
  · exact (congrArg _ (d g _)).trans (d _ _)
  · exact (congrArg _ (d g _)).trans (d _ _)
  · exact (congrArg _ (d g _)).trans (d _ _)

/-- A smooth function whose derivatives up to the second order are at most `B` and Hölder with constant `B` on the whole plane. -/
structure JetBounded (α : ℝ≥0) (B : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ i, HB univ (hd α) B (smoothJet f i)

theorem JetBounded.combination {α : ℝ≥0} {A B : ℝ} {f g : ℝ × ℝ → ℝ} (hf : JetBounded α A f) (hg : JetBounded α B g) (k : ℝ) : JetBounded α (|k| * A + B) fun p => k * f p + g p := by
  refine ⟨(contDiff_const.mul hf.smooth).add hg.smooth, fun i => ?_⟩
  have e (p) : smoothJet (fun p => k * f p + g p) i p = k * smoothJet f i p + smoothJet g i p :=
    smoothJet_combination k (contDiff_two_of_smooth hf.smooth).contDiffAt (contDiff_two_of_smooth hg.smooth).contDiffAt i
  refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
  · rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((hg.bound i).bound p hp))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hf.bound i).bound p hp) (abs_nonneg k)
  · rw [e, e, show k * smoothJet f i p + smoothJet g i p - (k * smoothJet f i q + smoothJet g i q) = k * (smoothJet f i p - smoothJet f i q) + (smoothJet g i p - smoothJet g i q) by ring, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((hg.bound i).incr p hp q hq))
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hf.bound i).incr p hp q hq) (abs_nonneg k)

theorem jetBounded_zero (α : ℝ≥0) : JetBounded α 0 fun _ => 0 := by
  have e (i) (p : ℝ × ℝ) : smoothJet (fun _ => 0) i p = 0 := smoothJet_zero (.refl _ _) i
  refine ⟨contDiff_const, fun i => ⟨fun p _ => by rw [e, abs_zero], fun p _ q _ => by rw [e, e, sub_zero, abs_zero, zero_mul]⟩⟩

theorem JetBounded.sum {α : ℝ≥0} {ι : Type*} (s : Finset ι) {B : ι → ℝ} {f : ι → ℝ × ℝ → ℝ} (h : ∀ j, JetBounded α (B j) (f j)) : JetBounded α (∑ j ∈ s, B j) fun p => ∑ j ∈ s, f j p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jetBounded_zero α
  | insert j s hj ih =>
    have := (h j).combination ih 1
    simp only [one_mul, abs_one] at this
    simpa only [Finset.sum_insert hj] using this

/-- **Functions of the centred coordinate**: the bounds do not depend on the centre. -/
theorem exists_centred_jetBounded {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {r : ℝ} (hr : r < Real.pi) (h0 : ∀ z : ℝ × ℝ, r ≤ |z.2| → g z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t₀ θ₀ : ℝ, JetBounded α B fun p => g (centred t₀ θ₀ p) := by
  obtain ⟨M, hM, hb⟩ := exists_smoothJet_bound hg hs (α := 1) le_rfl
  obtain ⟨hv, hl⟩ := hb univ
  refine ⟨2 * M, by positivity, fun t₀ θ₀ => ?_⟩
  have loc (p : ℝ × ℝ) : ∃ v : ℝ × ℝ, (fun p => g (centred t₀ θ₀ p)) =ᶠ[𝓝 p] fun q => g (q - v) := by
    obtain ⟨v, hv⟩ := centred_eventually (P := Unit) (g := fun _ z => g z) hr (fun _ z hz => h0 z hz) t₀ θ₀ p
    have c : Tendsto (fun q : ℝ × ℝ => (((), q) : Unit × (ℝ × ℝ))) (𝓝 p) (𝓝 ((), p)) := (Continuous.prodMk continuous_const continuous_id).tendsto p
    exact ⟨v, c.eventually (hv ())⟩
  have jl (i : Fin 6) (p : ℝ × ℝ) : ∃ v : ℝ × ℝ, smoothJet (fun p => g (centred t₀ θ₀ p)) i =ᶠ[𝓝 p] fun q => smoothJet g i (q - v) := by
    obtain ⟨v, hv⟩ := loc p
    refine ⟨v, (smoothJet_congr hv i).trans ?_⟩
    rw [smoothJet_translate]
  have sm : ContDiff ℝ ∞ fun p => g (centred t₀ θ₀ p) := contDiff_iff_contDiffAt.mpr fun p => by
    obtain ⟨v, hv⟩ := loc p
    exact ContDiffAt.congr_of_eventuallyEq (hg.comp (contDiff_id.sub contDiff_const)).contDiffAt hv
  have hbd (i p) : |smoothJet (fun p => g (centred t₀ θ₀ p)) i p| ≤ M := by
    obtain ⟨v, hv'⟩ := jl i p
    rw [hv'.self_of_nhds]
    exact hv _ (mem_univ _) i
  have gl (i) : LipschitzWith ⟨M, hM⟩ (smoothJet g i) := LipschitzWith.of_dist_le_mul fun z w => by
    have := hl i z (mem_univ _) w (mem_univ _)
    rw [NNReal.coe_one, Real.rpow_one] at this
    exact this
  have dg (i) : Differentiable ℝ (smoothJet g i) := by
    have a1 (v) := partialD_contDiff hg v
    have d {f : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Differentiable ℝ f := h.differentiable (by simp)
    fin_cases i
    · exact d hg
    · exact d (a1 _)
    · exact d (a1 _)
    · exact d (partialD_contDiff (a1 _) _)
    · exact d (partialD_contDiff (a1 _) _)
    · exact d (partialD_contDiff (a1 _) _)
  have lip (i) : LipschitzWith ⟨M, hM⟩ (smoothJet (fun p => g (centred t₀ θ₀ p)) i) := by
    have df (p) : DifferentiableAt ℝ (smoothJet (fun p => g (centred t₀ θ₀ p)) i) p ∧ ‖fderiv ℝ (smoothJet (fun p => g (centred t₀ θ₀ p)) i) p‖₊ ≤ ⟨M, hM⟩ := by
      obtain ⟨v, hv⟩ := jl i p
      have h1 : DifferentiableAt ℝ (fun q => smoothJet g i (q - v)) p := ((dg i) (p - v)).comp p (differentiableAt_id.sub_const v)
      refine ⟨h1.congr_of_eventuallyEq hv, ?_⟩
      rw [hv.fderiv_eq, fderiv_comp_sub]
      exact norm_fderiv_le_of_lipschitz ℝ (gl i)
    exact lipschitzWith_of_nnnorm_fderiv_le (fun p => (df p).1) fun p => (df p).2
  refine ⟨sm, fun i => ⟨fun p _ => (hbd i p).trans (by linarith), fun p _ q _ => ?_⟩⟩
  refine holder_of_lipschitz (B := 2 * M) dist_nonneg α.coe_nonneg hα1 (by linarith) ?_ ((abs_sub _ _).trans (by linarith [hbd i p, hbd i q])) le_rfl
  have := (lip i).dist_le_mul p q
  rw [Real.dist_eq] at this
  exact this.trans (mul_le_mul_of_nonneg_right (show M ≤ 2 * M by linarith) dist_nonneg)

/-- **The derivatives of the identification are bounded**, uniformly in the centres. -/
theorem exists_moveMap_bound {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type*} [Fintype ι] (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ), SmallMove ρ τ c Δ μ → ∀ D : Set (ℝ × ℝ),
      PatchMapBound α D (moveMap ρ τ c Δ μ) (smoothJet fun p => (moveMap ρ τ c Δ μ p).1) (smoothJet fun p => (moveMap ρ τ c Δ μ p).2) (2 + B * ∑ j, (‖Δ j‖ + |μ j|)) := by
  let g₀ : ℝ × ℝ → ℝ := fun z => moveCut (ρ⁻¹ • z)
  have s0 : ContDiff ℝ ∞ g₀ := moveCut_contDiff.comp (contDiff_const_smul _)
  have c0 : HasCompactSupport g₀ := moveCut_compact.comp_smul (inv_ne_zero hρ.ne')
  have z0 (z : ℝ × ℝ) (hz : 2 * ρ ≤ |z.2|) : g₀ z = 0 := by
    refine moveCut_zero ?_
    change 4 ≤ (ρ⁻¹ * z.1) ^ 2 + (ρ⁻¹ * z.2) ^ 2
    have h1 : 2 ≤ |ρ⁻¹ * z.2| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hρ), inv_mul_eq_div, le_div_iff₀ hρ]
      exact hz
    nlinarith [sq_abs (ρ⁻¹ * z.2), sq_nonneg (ρ⁻¹ * z.1)]
  obtain ⟨B₀, hB₀, b0⟩ := exists_centred_jetBounded hα1 s0 c0 hπ z0
  obtain ⟨B₁, hB₁, b1⟩ := exists_centred_jetBounded hα1 (g := fun z => g₀ z * z.1) (s0.mul contDiff_fst) c0.mul_right hπ fun z hz => by rw [z0 z hz, zero_mul]
  obtain ⟨B₂, hB₂, b2⟩ := exists_centred_jetBounded hα1 (g := fun z => g₀ z * z.2) (s0.mul contDiff_snd) c0.mul_right hπ fun z hz => by rw [z0 z hz, zero_mul]
  refine ⟨B₀ + B₁ + B₂, by positivity, fun {ι} _ τ c Δ μ hsm D => ?_⟩
  have hsum : 0 ≤ ∑ j, (‖Δ j‖ + |μ j|) := Finset.sum_nonneg fun j _ => by positivity
  have hBs : 0 ≤ (B₀ + B₁ + B₂) * ∑ j, (‖Δ j‖ + |μ j|) := by positivity
  -- a component of the sum of the displacements
  have comp {B' : ℝ} (hB' : 0 ≤ B') (hB'' : B' ≤ B₁ + B₂) (π : ℝ × ℝ →L[ℝ] ℝ) (hπ' : ∀ z, |π z| ≤ ‖z‖) (b' : ∀ t₀ θ₀ : ℝ, JetBounded α B' fun p => g₀ (centred t₀ θ₀ p) * π (centred t₀ θ₀ p)) :
      JetBounded α ((B₀ + B₁ + B₂) * ∑ j, (‖Δ j‖ + |μ j|)) fun p => π (moveSum ρ τ c Δ μ p) := by
    have h1 (j) := ((b0 (τ j) (c j)).combination ((b' (τ j) (c j)).combination (jetBounded_zero α) (μ j)) (π (Δ j)))
    have h2 := JetBounded.sum Finset.univ h1
    have e : (fun p => π (moveSum ρ τ c Δ μ p)) = fun p => ∑ j, (π (Δ j) * g₀ (centred (τ j) (c j) p) + (μ j * (g₀ (centred (τ j) (c j) p) * π (centred (τ j) (c j) p)) + 0)) := by
      funext p
      unfold moveSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change π (g₀ _ • (Δ j + μ j • _)) = _
      rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    refine ⟨h2.smooth, fun i => (h2.bound i).mono (hd_nonneg _) ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have q1 := mul_le_mul_of_nonneg_right (hπ' (Δ j)) hB₀
    have q2 := mul_le_mul_of_nonneg_left hB'' (abs_nonneg (μ j))
    nlinarith [norm_nonneg (Δ j), abs_nonneg (μ j), mul_nonneg (norm_nonneg (Δ j)) (add_nonneg hB₁ hB₂), mul_nonneg (abs_nonneg (μ j)) hB₀]
  have k1 := comp hB₁ (by linarith) (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun z => norm_fst_le z) b1
  have k2 := comp hB₂ (by linarith) (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun z => norm_snd_le z) b2
  have sm := moveMap_contDiff_point hρ hπ τ c Δ μ
  -- the derivatives of a coordinate
  have coord (π : ℝ × ℝ →L[ℝ] ℝ) (hπ' : ∀ z, |π z| ≤ ‖z‖) (i : Fin 6) (hi : 1 ≤ i.val) : HB univ (hd α) 1 (smoothJet (fun p => π p) i) := by
    have e1 (w : ℝ × ℝ) : partialD w (fun p => π p) = fun _ => π w := by
      funext p
      change fderiv ℝ (fun p => π p) p w = π w
      rw [π.fderiv]
    have e2 (w w' : ℝ × ℝ) : partialD w' (partialD w fun p => π p) = fun _ => 0 := by
      rw [e1]
      funext p
      change fderiv ℝ (fun _ => π w) p w' = 0
      rw [fderiv_const_apply]; rfl
    have hc (k : ℝ) (hk : |k| ≤ 1) : HB univ (hd α) 1 fun _ : ℝ × ℝ => k := (HB.const (hd_nonneg _) k).mono (hd_nonneg _) hk
    have n1 : |π (1, 0)| ≤ 1 := (hπ' _).trans (by simp [Prod.norm_def])
    have n2 : |π (0, 1)| ≤ 1 := (hπ' _).trans (by simp [Prod.norm_def])
    have hcase : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · change HB univ (hd α) 1 (partialD (1, 0) _); rw [e1]; exact hc _ n1
    · change HB univ (hd α) 1 (partialD (0, 1) _); rw [e1]; exact hc _ n2
    · change HB univ (hd α) 1 (partialD (1, 0) (partialD (1, 0) _)); rw [e2]; exact hc 0 (by simp)
    · change HB univ (hd α) 1 (partialD (0, 1) (partialD (1, 0) _)); rw [e2]; exact hc 0 (by simp)
    · change HB univ (hd α) 1 (partialD (0, 1) (partialD (0, 1) _)); rw [e2]; exact hc 0 (by simp)
  have fin (π : ℝ × ℝ →L[ℝ] ℝ) (hπ' : ∀ z, |π z| ≤ ‖z‖) (k : JetBounded α ((B₀ + B₁ + B₂) * ∑ j, (‖Δ j‖ + |μ j|)) fun p => π (moveSum ρ τ c Δ μ p)) (i : Fin 6) (hi : 1 ≤ i.val) :
      HB D (hd α) (2 + (B₀ + B₁ + B₂) * ∑ j, (‖Δ j‖ + |μ j|)) (smoothJet (fun p => π (moveMap ρ τ c Δ μ p)) i) := by
    have e : (fun p => π (moveMap ρ τ c Δ μ p)) = fun p => 1 * π p + π (moveSum ρ τ c Δ μ p) := by
      funext p; unfold moveMap; rw [map_add, one_mul]
    have h := ((coord π hπ' i hi).add (k.bound i)).mono (hd_nonneg _) (show _ ≤ 2 + (B₀ + B₁ + B₂) * ∑ j, (‖Δ j‖ + |μ j|) by linarith)
    refine ⟨fun p _ => ?_, fun p _ q _ => ?_⟩
    all_goals
      have e' (p) : smoothJet (fun p => π (moveMap ρ τ c Δ μ p)) i p = smoothJet (fun p => π p) i p + smoothJet (fun p => π (moveSum ρ τ c Δ μ p)) i p := by
        rw [e, smoothJet_combination 1 (π.contDiff.contDiffAt) (contDiff_two_of_smooth k.smooth).contDiffAt i, one_mul]
    · rw [e']; exact h.bound p (mem_univ _)
    · rw [e', e']; exact h.incr p (mem_univ _) q (mem_univ _)
  refine ⟨smoothJet_isPatchJet (contDiff_fst.comp sm) D, smoothJet_isPatchJet (contDiff_snd.comp sm) D, fin _ (fun z => norm_fst_le z) k1, fin _ (fun z => norm_snd_le z) k2, fun z _ w _ => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (hsm.upper z w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **The `C^{2,α}` norm of `g ∘ moveMap`** is at most `C` times the norm of `g` on a convex set, with `C` depending only on `ρ`. -/
theorem exists_comp_moveMap_bound {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ), SmallMove ρ τ c Δ μ → ∑ j, (‖Δ j‖ + |μ j|) ≤ 1 →
      ∀ (D E : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → Convex ℝ E → MapsTo (moveMap ρ τ c Δ μ) D E → PatchC2Bound α E g M → PatchC2Bound α D (fun p => g (moveMap ρ τ c Δ μ p)) (C * M) := by
  obtain ⟨B, hB, h⟩ := exists_moveMap_bound hα1 hρ hπ
  have h1 : 1 ≤ (2 + B) ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨100 * (2 + B) ^ 3, by linarith, fun τ c Δ μ hs hsum D E g M hM hE hD hg => ?_⟩
  have h0 : 0 ≤ ∑ j, (‖Δ j‖ + |μ j|) := Finset.sum_nonneg fun j _ => by positivity
  have h2 : B * ∑ j, (‖Δ j‖ + |μ j|) ≤ B := mul_le_of_le_one_right hB hsum
  have h3 : 0 ≤ B * ∑ j, (‖Δ j‖ + |μ j|) := by positivity
  refine (hg.comp_map hα1 hM (by linarith) hE (h τ c Δ μ hs D) hD).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by norm_num)) hM)


end Steklov.Realization.Analytic
