module

public import SteklovLean.Realization.Analytic.DoublingSheetOperator
public import SteklovLean.Realization.Analytic.NeckActual
public import SteklovLean.Realization.Finite.BridgeFullCurvature

@[expose] public section

/-! **prop:operator, the derivative traces at the neck ends.** The auxiliary metric is `g_A = Ω² g_E`, so the auxiliary conormal derivative is `Ω⁻¹` times the conormal derivative of the
induced Euclidean metric. On the reference neck `a cosh σ` times the conormal derivative along `{σ = const}` is exactly `∂_σ`. On a chart that is `C 𝔯`-close to a translated
catenoid the normalized auxiliary conormal derivative differs from `∂_σ` by `C 𝔯` from `C^{2,α}` to `C^{1,α}` of the cut. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

theorem HB1.mono' {J : Set ℝ} {α A B : ℝ} {f : ℝ → ℝ} (h : HB1 J α A f) (hAB : A ≤ B) : HB1 J α B f := by
  obtain ⟨h1, f', h2, h3⟩ := h
  exact ⟨h1.mono (hd_nonneg α) hAB, f', h2, h3.mono (hd_nonneg α) hAB⟩

theorem HB1.add {J : Set ℝ} {α A B : ℝ} {f g : ℝ → ℝ} (hf : HB1 J α A f) (hg : HB1 J α B g) : HB1 J α (A + B) fun t => f t + g t := by
  obtain ⟨h1, f', h2, h3⟩ := hf
  obtain ⟨g1, g', g2, g3⟩ := hg
  exact ⟨h1.add g1, _, fun t ht => (h2 t ht).add (g2 t ht), h3.add g3⟩

theorem HB1.mul {J : Set ℝ} {α A B : ℝ} {f g : ℝ → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HB1 J α A f) (hg : HB1 J α B g) : HB1 J α (4 * (A * B)) fun t => f t * g t := by
  obtain ⟨h1, f', h2, h3⟩ := hf
  obtain ⟨g1, g', g2, g3⟩ := hg
  have hh := hd_nonneg (Y := ℝ) α
  have P := mul_nonneg hA hB
  exact ⟨(h1.mul hh hA hB g1).mono hh (by linarith), _, fun t ht => (h2 t ht).mul (g2 t ht), ((h3.mul hh hA hB g1).add (h1.mul hh hA hB g3)).mono hh (by linarith)⟩

theorem HB1.neg {J : Set ℝ} {α A : ℝ} {f : ℝ → ℝ} (h : HB1 J α A f) : HB1 J α A fun t => -f t := by
  obtain ⟨h1, f', h2, h3⟩ := h
  exact ⟨h1.neg, _, fun t ht => (h2 t ht).neg, h3.neg⟩

theorem HB1.const_mul {J : Set ℝ} {α A : ℝ} {f : ℝ → ℝ} (h : HB1 J α A f) {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (hA : 0 ≤ A) : HB1 J α (R * A) fun t => r * f t := by
  have k {g : ℝ → ℝ} (hg : HB J (hd α) A g) : HB J (hd α) (R * A) fun t => r * g t :=
    ⟨fun t ht => by rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul hR (hg.bound t ht) (abs_nonneg _) (hr.trans hR),
      fun t ht s hs => by
        rw [← mul_sub, abs_mul, abs_of_nonneg hr, mul_assoc]
        exact mul_le_mul hR (hg.incr t ht s hs) (abs_nonneg _) (hr.trans hR)⟩
  obtain ⟨h1, f', h2, h3⟩ := h
  exact ⟨k h1, _, fun t ht => (h2 t ht).const_mul r, k h3⟩

/-- The jet of the catenoid of waist `a`. -/
theorem jet_cat {D : Set (ℝ × ℝ)} (hD : IsOpen D) {a : ℝ} (ha : 0 < a) (k : Fin 3) (j : Fin 5) {p : ℝ × ℝ} (hp : p ∈ D) :
    jetOf (fun x : ℝ × ℝ => a • cat x.1 x.2) k j.succ p = catJet a⁻¹ k j.succ p := by
  have cg : ContDiffOn ℝ 2 (fun x : ℝ × ℝ => a • cat x.1 x.2) D := ((cat_contDiff.const_smul a).of_le (by norm_num)).contDiffOn
  refine IsJet.unique hD (isJet_jetOf hD cg k) (isJet_catJet _ _ k) (c := 0) (fun q _ => ?_) j p hp
  fin_cases k <;> simp [jetOf, catJet, cat, vec] <;> ring

/-- On the catenoid the normalized conormal derivative is `∂_σ`. -/
theorem cat_conormal {D : Set (ℝ × ℝ)} (hD : IsOpen D) {a : ℝ} (ha : 0 < a) (w : Fin 6 → ℝ × ℝ → ℝ) (u : Fin 6 → ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    a * Real.cosh p.1 * conormal (entries (jetOf fun x : ℝ × ℝ => a • cat x.1 x.2) w p) u = u 1 ∧
      gdet (entries (jetOf fun x : ℝ × ℝ => a • cat x.1 x.2) w p) = (a * Real.cosh p.1) ^ 4 := by
  obtain ⟨d00, d01, d11, -⟩ := cat_dot a⁻¹ p
  have e (i j : Fin 5) : dot (entries (jetOf fun x : ℝ × ℝ => a • cat x.1 x.2) w p) i j = dot (entries (catJet a⁻¹) oneJet p) i j := by
    simp only [dot, entries, Sum.elim_inl, jet_cat hD ha _ _ hp]
  have c0 : 0 < a * Real.cosh p.1 := mul_pos ha (Real.cosh_pos _)
  have ec : Real.cosh p.1 / a⁻¹ = a * Real.cosh p.1 := by field_simp
  rw [ec] at d00 d11
  have g : gdet (entries (jetOf fun x : ℝ × ℝ => a • cat x.1 x.2) w p) = (a * Real.cosh p.1) ^ 4 := by
    simp only [gdet, e, d00, d01, d11]; ring
  refine ⟨?_, g⟩
  have i1 : i11 (entries (jetOf fun x : ℝ × ℝ => a • cat x.1 x.2) w p) = ((a * Real.cosh p.1)⁻¹) ^ 2 := by
    rw [i11, g, e, d11]; field_simp
  have i2 : i12 (entries (jetOf fun x : ℝ × ℝ => a • cat x.1 x.2) w p) = 0 := by rw [i12, e, d01]; ring
  rw [conormal, con1, con2, i1, i2, Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- **The normalized Euclidean conormal of a chart near the catenoid** differs from `∂_σ` by `C 𝔯`. -/
theorem near_catenoid_conormal {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (α a M : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)) (c : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (w u : Fin 6 → ℝ × ℝ → ℝ), IsOpen D → Convex ℝ D →
      D ⊆ ball x₀ 1 → 0 ≤ α → α ≤ 1 → 0 < a → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε → 0 ≤ M →
      C3Bound D (K₁ * (a * Real.cosh x₀.1)) (fun x => (a * Real.cosh x₀.1)⁻¹ • (Y x - (c + a • cat x.1 x.2))) →
      (∀ m, HB D (hd α) M (u m)) → IsJet D u → ∀ v₀ : ℝ,
        HB1 {t | (v₀, t) ∈ D} α (C * (a * Real.cosh x₀.1) * M) fun t =>
          u 1 (v₀, t) - a * Real.cosh v₀ * conormal (entries (jetOf Y) w (v₀, t)) fun m => u m (v₀, t) := by
  obtain ⟨M₀, hM₀, hp⟩ := piece_jets
  obtain ⟨C, N, hC, main⟩ := chart_perturbation
  let K := M₀ + 256
  have hK : 1 ≤ K := by simp only [K]; linarith
  let Q := C * K ^ N * (K₁ + 1)
  have hQ : 0 < Q := by positivity
  refine ⟨1 / Q, 4 * Q, by positivity, by positivity, ?_⟩
  intro α a M x₀ D c Y w u hD hDc hDb hα hα1 apos hx₀ hρ hM m hu ju v₀
  have hcosh := Real.cosh_pos x₀.1
  set ρ := a * Real.cosh x₀.1 with hρd
  have hρ0 : 0 < ρ := mul_pos apos hcosh
  rw [le_div_iff₀ hQ] at hρ
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  let Y₀ := fun x : ℝ × ℝ => a • cat x.1 x.2
  let Y' := fun x : ℝ × ℝ => Y x - c
  have near {p : ℝ × ℝ} (hp : p ∈ D) : |p.1 - x₀.1| ≤ 1 := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_of_lt (hDb hp))
  have b0 : C3Bound D K fun x => ρ⁻¹ • Y₀ x := by
    refine ((C3Bound.of_jet hD fun q hq => (hp x₀ hx₀).1 q (hDb hq)).mono (by simp only [K]; linarith)).congr hD fun x _ => ?_
    have e2 : (Real.cosh x₀.1)⁻¹ = ρ⁻¹ * a := by rw [hρd]; field_simp
    simp only [Y₀, e2, mul_smul]
  have b1 : C3Bound D (K₁ * ρ) fun x => ρ⁻¹ • (Y' x - Y₀ x) := m.congr hD fun x _ => by simp only [Y', Y₀, sub_sub]
  have hdet (p) (hp : p ∈ D) : ρ ^ 4 ≤ K * gdet (entries (jetOf Y₀) oneJet p) := by
    rw [(cat_conormal hD apos oneJet (fun m => u m p) hp).2]
    have h1 : ρ ≤ 4 * (a * Real.cosh p.1) := by
      have := mul_le_mul_of_nonneg_left (cosh_near (by rw [abs_sub_comm]; exact near hp : |x₀.1 - p.1| ≤ 1)) apos.le
      rw [hρd]; linarith
    calc ρ ^ 4 ≤ (4 * (a * Real.cosh p.1)) ^ 4 := pow_le_pow_left₀ hρ0.le h1 4
      _ = 256 * (a * Real.cosh p.1) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (by positivity)
  have one (j : Fin 6) : HB D (hd α) K (oneJet j) := by
    have h (r : ℝ) (hr : |r| ≤ K) : HB D (hd α) K fun _ : ℝ × ℝ => r := (HB.const hh r).mono hh hr
    fin_cases j
    · exact h 1 (by rw [abs_one]; exact hK)
    all_goals exact h 0 (by rw [abs_zero]; linarith)
  have small : C * K ^ N * (K₁ * ρ) ≤ 1 := by
    refine le_trans ?_ hρ
    have : 0 ≤ C * K ^ N * ρ := by positivity
    simp only [Q]; linarith
  obtain ⟨-, -, -, -, tr⟩ := main α ρ K (K₁ * ρ) M D Y₀ Y' oneJet oneJet u hD hDc hα hα1 hρ0 hK (by positivity) small hM b0 b1 hdet one
    (fun p _ => by change 1 ≤ K * 1; linarith) (fun j => ((HB.const hh (0 : ℝ)).congr fun p _ => sub_self _).mono hh (by rw [abs_zero]; positivity)) hu
  have tr := tr ju v₀
  by_cases ne : ∃ t, (v₀, t) ∈ D
  swap
  · have e : {t | (v₀, t) ∈ D} = ∅ := eq_empty_of_forall_notMem fun t ht => ne ⟨t, ht⟩
    rw [e]
    exact ⟨⟨fun t ht => absurd ht (notMem_empty t), fun t ht => absurd ht (notMem_empty t)⟩, 0, fun t ht => absurd ht (notMem_empty t),
      ⟨fun t ht => absurd ht (notMem_empty t), fun t ht => absurd ht (notMem_empty t)⟩⟩
  obtain ⟨t₀, ht₀⟩ := ne
  have r4 : Real.cosh v₀ / Real.cosh x₀.1 ≤ 4 := by rw [div_le_iff₀ hcosh]; exact cosh_near (near ht₀)
  have T := tr.const_mul (div_nonneg (Real.cosh_pos v₀).le hcosh.le) r4 (by positivity)
  refine HB1.congr_on (HB1.mono' T ?_) fun t ht => ?_
  · have : 0 ≤ C * K ^ N * ρ * M := by positivity
    simp only [Q]; linarith
  · have e0 := (cat_conormal hD apos oneJet (fun m => u m (v₀, t)) ht).1
    have ej : conormal (entries (jetOf Y') oneJet (v₀, t)) (fun m => u m (v₀, t)) = conormal (entries (jetOf Y) w (v₀, t)) fun m => u m (v₀, t) := by
      have h1 : fderiv ℝ Y' = fderiv ℝ Y := funext fun p => fderiv_sub_const c
      have d (i j : Fin 5) : dot (entries (jetOf Y') oneJet (v₀, t)) i j = dot (entries (jetOf Y) w (v₀, t)) i j := by
        have q (k : Fin 3) (j : Fin 5) : jetOf Y' k j.succ (v₀, t) = jetOf Y k j.succ (v₀, t) := by
          fin_cases j <;> simp [jetOf, h1]
        simp only [dot, entries, Sum.elim_inl, q]
      simp only [conormal, con1, con2, i11, i12, gdet, d]
    change a * Real.cosh v₀ * conormal (entries (jetOf Y₀) oneJet (v₀, t)) _ = _ at e0
    have e1 : Real.cosh v₀ / Real.cosh x₀.1 * ρ = a * Real.cosh v₀ := by rw [hρd]; field_simp
    rw [ej]
    linear_combination ((conormal (entries (jetOf Y) w (v₀, t)) fun m => u m (v₀, t)) - conormal (entries (jetOf Y₀) oneJet (v₀, t)) fun m => u m (v₀, t)) * e1 - e0

/-- **The conformal factor on a chart near the catenoid** is constant up to `C 𝔯`. -/
theorem near_catenoid_factor {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (α a : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)) (c : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient), IsOpen D → Convex ℝ D → D ⊆ ball x₀ 1 → 0 ≤ α → α ≤ 1 →
      0 < a → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε →
      C3Bound D (K₁ * (a * Real.cosh x₀.1)) (fun x => (a * Real.cosh x₀.1)⁻¹ • (Y x - (c + a • cat x.1 x.2))) →
      ∀ (p : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), 1 ≤ ‖p + Q c‖ →
        let W := fun X => articleAuxiliaryRadialOmegaAmbient (p + Q X)
        0 < W c ∧ IsJet D (scalarJet fun q => W (Y q)) ∧ ∀ j, HB D (hd α) (C * (a * Real.cosh x₀.1)) fun q => oneJet j q - (W c)⁻¹ * scalarJet (fun q => W (Y q)) j q := by
  obtain ⟨M₀, hM₀, hp⟩ := piece_jets
  obtain ⟨K', hK', h₃⟩ := omega_exterior
  let C₂ := K₁ + M₀
  have hC₂ : 0 < C₂ := by simp only [C₂]; linarith
  refine ⟨min 1 (1 / (4 * C₂)), 288 * K' ^ 2 * C₂, by positivity, by positivity, ?_⟩
  intro α a x₀ D c Y hD hDc hDb hα hα1 apos hx₀ hρ m p Q hp1 W
  obtain ⟨r1, r4⟩ : a * Real.cosh x₀.1 ≤ 1 ∧ a * Real.cosh x₀.1 ≤ 1 / (4 * C₂) := by simpa only [le_min_iff] using hρ
  set ρ := a * Real.cosh x₀.1 with hρd
  have hcosh := Real.cosh_pos x₀.1
  have hρ0 : 0 < ρ := mul_pos apos hcosh
  rw [le_div_iff₀ (by positivity)] at r4
  have b : C3Bound D (C₂ * ρ) fun q => Y q - c := by
    have h1 := (m.mono (mul_le_of_le_one_right hK₁ r1)).add hD (C3Bound.of_jet hD fun q hq => (hp x₀ hx₀).1 q (hDb hq))
    refine ((h1.smul hD hρ0.le).mono (le_of_eq (mul_comm _ _))).congr hD fun x _ => ?_
    have h2 : ρ * (Real.cosh x₀.1)⁻¹ = a := by rw [hρd]; field_simp
    simp only [smul_add, smul_inv_smul₀ hρ0.ne', smul_smul, h2]
    abel
  have cY : ContDiffOn ℝ 3 Y D := (b.smooth.add (contDiffOn_const (c := c))).congr fun q _ => (sub_add_cancel _ _).symm
  obtain ⟨cW, bW, sW⟩ := h₃ p c Q hp1
  have mb : MapsTo Y D (ball c (1 / 2)) := fun q hq => by
    rw [mem_ball, dist_eq_norm]
    have h := b.bound 0 (by norm_num) q hq
    rw [norm_iteratedFDeriv_zero] at h
    linarith
  have cL : ContDiff ℝ 3 scalarEmb := scalarEmb.toContinuousLinearMap.contDiff
  refine ⟨articleAuxiliaryRadialOmegaProfile_pos _, isJet_jetOf hD ((cL.comp_contDiffOn (cW.comp cY mb)).of_le (by norm_num)) 0, fun j => ?_⟩
  exact (factor_jet (W := W) hα hα1 hDc hD (by positivity : 0 < C₂ * ρ) (by linarith) (by linarith) cW bW hK' sW cY b.bound j).mono (hd_nonneg α) (le_of_eq (by ring))

/-- **The normalized auxiliary conormal derivative near the catenoid**, `(a cosh v₀) (Ω(c)/Ω) ∂_η u` with `Ω(c)` the conformal factor at the centre, differs from `∂_σ u` by `C 𝔯`
from `C^{2,α}` to `C^{1,α}` of the cut `{σ = v₀}`. At the half centres, and at the full centres at distance at least `3` from the origin, `Ω(c) = 1`. -/
theorem near_catenoid_aux {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (α a M : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)) (c : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (u : Fin 6 → ℝ × ℝ → ℝ), IsOpen D → Convex ℝ D →
      D ⊆ ball x₀ 1 → 0 ≤ α → α ≤ 1 → 0 < a → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε → 0 ≤ M →
      C3Bound D (K₁ * (a * Real.cosh x₀.1)) (fun x => (a * Real.cosh x₀.1)⁻¹ • (Y x - (c + a • cat x.1 x.2))) →
      (∀ m, HB D (hd α) M (u m)) → IsJet D u → ∀ (p : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), 1 ≤ ‖p + Q c‖ →
        let W := fun X => articleAuxiliaryRadialOmegaAmbient (p + Q X)
        ∀ v₀ : ℝ, HB1 {t | (v₀, t) ∈ D} α (C * (a * Real.cosh x₀.1) * M) fun t =>
          u 1 (v₀, t) - a * Real.cosh v₀ * (W c / W (Y (v₀, t)) * conormal (entries (jetOf Y) (scalarJet fun q => W (Y q)) (v₀, t)) fun m => u m (v₀, t)) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := near_catenoid_conormal hK₁
  obtain ⟨ε₂, C₂, hε₂, hC₂, h₂⟩ := near_catenoid_factor hK₁
  refine ⟨min (min ε₁ ε₂) (min (1 / (2 * (C₂ + 1))) (1 / (C₁ + 1))), C₁ + 4 * (400 * C₂) + 16 * (400 * C₂), by positivity, by positivity, ?_⟩
  intro α a M x₀ D c Y u hD hDc hDb hα hα1 apos hx₀ hρ hM m hu ju p Q hp1 W v₀
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := by simpa only [le_min_iff] using hρ
  let w := scalarJet fun q => W (Y q)
  have A := h₁ α a M x₀ D c Y w u hD hDc hDb hα hα1 apos hx₀ r1 hM m hu ju v₀
  obtain ⟨s0, jw, bw⟩ := h₂ α a x₀ D c Y hD hDc hDb hα hα1 apos hx₀ r2 m p Q hp1
  have hρ0 : 0 < a * Real.cosh x₀.1 := mul_pos apos (Real.cosh_pos _)
  set ρ := a * Real.cosh x₀.1 with hρd
  rw [le_div_iff₀ (by positivity)] at r3 r4
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  change 0 < W c at s0
  change IsJet D w at jw
  change ∀ j, HB D (hd α) (C₂ * ρ) fun q => oneJet j q - (W c)⁻¹ * w j q at bw
  let s := fun q => (W c)⁻¹ * w 0 q
  have es (q : ℝ × ℝ) : s q = (W c)⁻¹ * W (Y q) := by simp [s, w, scalarJet, jetOf, scalarEmb]
  have t0 : HB D (hd α) (C₂ * ρ) fun q => 1 - s q := bw 0
  have t2 : HB D (hd α) (C₂ * ρ) fun q => (W c)⁻¹ * w 2 q := (bw 2).neg.congr fun q _ => by simp [oneJet]
  have hs : HB D (hd α) 2 s := ((HB.const hh 1).sub t0).mono hh (by rw [abs_one]; linarith) |>.congr fun q _ => by ring
  have ls (q) (hq : q ∈ D) : 1 ≤ 2 * s q := by have := (abs_le.mp (t0.bound q hq)).2; linarith
  have is : HB D (hd α) 10 fun q => (s q)⁻¹ := (hs.inv hh (by norm_num) (by norm_num : (1 : ℝ) ≤ 2) ls).mono hh (by norm_num)
  have z : 0 ≤ C₂ * ρ := by positivity
  have F : HB1 {t | (v₀, t) ∈ D} α (400 * C₂ * ρ) fun t => 1 - (s (v₀, t))⁻¹ := by
    have k1 : HB D (hd α) (400 * C₂ * ρ) fun q => 1 - (s q)⁻¹ := by
      refine ((t0.mul hh z (by norm_num) is).neg.mono hh (by linarith)).congr fun q hq => ?_
      have : s q ≠ 0 := by have := ls q hq; intro h; rw [h] at this; norm_num at this
      field_simp
      ring
    have k2 : HB D (hd α) (400 * C₂ * ρ) fun q => (W c)⁻¹ * w 2 q * (s q)⁻¹ * (s q)⁻¹ :=
      ((t2.mul hh z (by norm_num) is).mul hh (by positivity) (by norm_num) is).mono hh (by linarith)
    refine ⟨k1.cut v₀, _, fun t ht => ?_, k2.cut v₀⟩
    have n0 : s (v₀, t) ≠ 0 := by have := ls _ ht; intro h; rw [h] at this; norm_num at this
    have d := (((jw.d2 (v₀, t) ht).const_mul (W c)⁻¹).inv n0).const_sub 1
    refine d.congr_deriv ?_
    change -(-((W c)⁻¹ * w 2 (v₀, t)) / s (v₀, t) ^ 2) = _
    field_simp
  have U : HB1 {t | (v₀, t) ∈ D} α M fun t => u 1 (v₀, t) := ⟨(hu 1).cut v₀, _, fun t ht => ju.d12 (v₀, t) ht, (hu 4).cut v₀⟩
  have zA : 0 ≤ C₁ * ρ * M := by positivity
  have T := HB1.add (HB1.add A (HB1.mul (by positivity) hM F U)) (HB1.neg (HB1.mul (by positivity) zA F A))
  refine HB1.congr_on (HB1.mono' T ?_) fun t ht => ?_
  · have h1 : C₁ * ρ ≤ 1 := by linarith
    have h2 : 0 ≤ C₂ * ρ * M := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith
  · have n0 : W c ≠ 0 := s0.ne'
    have e : (s (v₀, t))⁻¹ = W c / W (Y (v₀, t)) := by rw [es, mul_inv, inv_inv, div_eq_mul_inv]
    rw [e]
    ring


end Steklov.Realization.Analytic.Jets
