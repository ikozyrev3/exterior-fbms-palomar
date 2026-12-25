module

public import SteklovLean.Realization.Analytic.MoveHeights

@[expose] public section

/-! **prop:operator, lem:continuity: the inverse of the identification of the sheets.** For small displacements the inverse of `moveMap` has bounded derivatives up to the third order, uniformly in the
position of the centres, and is a map of sheets in the sense of `SheetMap`. Hence the height norms on the two sheets are equivalent under the identification. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Jets Filter Metric
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_4b6ae7ba_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section jets
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth map with derivatives up to the third order at most `B`. -/
structure ThreeJets (B : ℝ) (f : ℝ × ℝ → F) : Prop where
  smooth : ContDiff ℝ 3 f
  bound : ∀ j ≤ 3, ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ B

theorem natCast_le_three {j : ℕ} (h : j ≤ 3) : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast h

theorem ThreeJets.add {A B : ℝ} {f g : ℝ × ℝ → F} (hf : ThreeJets A f) (hg : ThreeJets B g) : ThreeJets (A + B) fun p => f p + g p := by
  refine ⟨hf.smooth.add hg.smooth, fun j hj p => ?_⟩
  have e : iteratedFDeriv ℝ j (fun p => f p + g p) p = _ := iteratedFDeriv_add_apply (f := f) (g := g) (hf.smooth.contDiffAt.of_le (natCast_le_three hj)) (hg.smooth.contDiffAt.of_le (natCast_le_three hj))
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound j hj p) (hg.bound j hj p))

theorem threeJets_zero : ThreeJets 0 fun _ : ℝ × ℝ => (0 : F) := by
  refine ⟨contDiff_const, fun j _ p => ?_⟩
  have : iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => (0 : F)) = 0 := by simp
  rw [this, Pi.zero_apply, norm_zero]

theorem ThreeJets.sum {ι : Type*} (s : Finset ι) {B : ι → ℝ} {f : ι → ℝ × ℝ → F} (h : ∀ j, ThreeJets (B j) (f j)) : ThreeJets (∑ j ∈ s, B j) fun p => ∑ j ∈ s, f j p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using threeJets_zero
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

theorem ThreeJets.clm {B : ℝ} {f : ℝ × ℝ → F} (hf : ThreeJets B f) (L : F →L[ℝ] G) : ThreeJets (‖L‖ * B) fun p => L (f p) :=
  ⟨L.contDiff.comp hf.smooth, fun j hj p => (L.norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt (natCast_le_three hj)).trans (mul_le_mul_of_nonneg_left (hf.bound j hj p) (norm_nonneg _))⟩

theorem ThreeJets.mono {A B : ℝ} {f : ℝ × ℝ → F} (hf : ThreeJets A f) (h : A ≤ B) : ThreeJets B f := ⟨hf.smooth, fun j hj p => (hf.bound j hj p).trans h⟩

/-- Functions of the centred coordinate have derivatives bounded independently of the centre. -/
theorem exists_centred_threeJets {g : ℝ × ℝ → F} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {r : ℝ} (hr : r < Real.pi) (h0 : ∀ z : ℝ × ℝ, r ≤ |z.2| → g z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t₀ θ₀ : ℝ, ThreeJets B fun p => g (centred t₀ θ₀ p) := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ C := (hs.iteratedFDeriv j).exists_bound_of_continuous (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using hb
  have hC0 (j) : 0 ≤ C j := (norm_nonneg _).trans (hC j 0)
  refine ⟨∑ j ∈ Finset.range 4, C j, Finset.sum_nonneg fun j _ => hC0 j, fun t₀ θ₀ => ?_⟩
  have loc (p : ℝ × ℝ) : ∃ v : ℝ × ℝ, (fun p => g (centred t₀ θ₀ p)) =ᶠ[𝓝 p] fun q => g (q - v) := by
    obtain ⟨v, hv⟩ := centred_eventually (P := Unit) (g := fun _ z => g z) hr (fun _ z hz => h0 z hz) t₀ θ₀ p
    have c : Tendsto (fun q : ℝ × ℝ => (((), q) : Unit × (ℝ × ℝ))) (𝓝 p) (𝓝 ((), p)) := (Continuous.prodMk continuous_const continuous_id).tendsto p
    exact ⟨v, c.eventually (hv ())⟩
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_, fun j hj p => ?_⟩
  · obtain ⟨v, hv⟩ := loc p
    exact ContDiffAt.congr_of_eventuallyEq ((contDiff_infty.mp hg 3).comp (contDiff_id.sub contDiff_const)).contDiffAt hv
  · obtain ⟨v, hv⟩ := loc p
    rw [(hv.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_comp_sub]
    exact (hC j _).trans (Finset.single_le_sum (f := C) (fun j _ => hC0 j) (Finset.mem_range.mpr (by omega)))
end jets

/-- **The displacement of the centres has bounded derivatives up to the third order.** -/
theorem exists_moveSum_threeJets {ρ : ℝ} (hρ : 0 < ρ) (hπ : 2 * ρ < Real.pi) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type*} [Fintype ι] (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ), ThreeJets (B * ∑ j, (‖Δ j‖ + |μ j|)) (moveSum ρ τ c Δ μ) := by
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
  obtain ⟨B₀, hB₀, b0⟩ := exists_centred_threeJets s0 c0 hπ z0
  obtain ⟨B₁, hB₁, b1⟩ := exists_centred_threeJets (g := fun z => g₀ z • z) (s0.smul contDiff_id) c0.smul_right hπ fun z hz => by rw [z0 z hz, zero_smul]
  refine ⟨B₀ + B₁, by positivity, fun {ι} _ τ c Δ μ => ?_⟩
  have h1 (j) := ((b0 (τ j) (c j)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (Δ j))).add ((b1 (τ j) (c j)).clm (μ j • ContinuousLinearMap.id ℝ (ℝ × ℝ)))
  have h2 := ThreeJets.sum Finset.univ h1
  have e : moveSum ρ τ c Δ μ = fun p => ∑ j, (((ContinuousLinearMap.id ℝ ℝ).smulRight (Δ j)) (g₀ (centred (τ j) (c j) p)) + (μ j • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (g₀ (centred (τ j) (c j) p) • centred (τ j) (c j) p)) := by
    funext p
    unfold moveSum
    refine Finset.sum_congr rfl fun j _ => ?_
    change g₀ _ • (Δ j + μ j • _) = g₀ _ • Δ j + μ j • (g₀ _ • _)
    rw [smul_add, smul_comm]
  rw [e]
  refine h2.mono ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have n1 : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (Δ j)‖ ≤ ‖Δ j‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have n2 : ‖μ j • ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ |μ j| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  nlinarith [mul_le_mul_of_nonneg_right n1 hB₀, mul_le_mul_of_nonneg_right n2 hB₁, mul_nonneg (norm_nonneg (Δ j)) hB₁, mul_nonneg (abs_nonneg (μ j)) hB₀]

/-- **Derivative bounds up to the third order give the bounds of the jets.** -/
theorem smoothJet_HB {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {k : ℝ × ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (hk : ContDiff ℝ 3 k) (h : ∀ j, 1 ≤ j → j ≤ 3 → ∀ p, ‖iteratedFDeriv ℝ j k p‖ ≤ e) (i : Fin 6) (hi : 1 ≤ i.val) :
    HB univ (hd α) (2 * e) (smoothJet k i) := by
  have u1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have u2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have step {f : ℝ × ℝ → ℝ} {n : ℕ} {w : ℝ × ℝ} (hw : ‖w‖ ≤ 1) (hf : ContDiff ℝ (n + 1 : ℕ) f) (b : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ e) :
      ContDiff ℝ n (partialD w f) ∧ ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j (partialD w f) p‖ ≤ e := by
    have s1 : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
    let L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      rw [one_mul]; exact (T.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)
    refine ⟨L.contDiff.comp s1, fun j hj p => ?_⟩
    have h1 := L.norm_iteratedFDeriv_comp_left (x := p) s1.contDiffAt (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ n)
    refine h1.trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (b (j + 1) (by omega) (by omega) p)
  have fin {f : ℝ × ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hf : ContDiff ℝ n f ∧ ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j f p‖ ≤ e) : HB univ (hd α) (2 * e) f := by
    have b0 (p) : |f p| ≤ e := by simpa using hf.2 0 (by omega) p
    have d : Differentiable ℝ f := hf.1.differentiable (by exact_mod_cast (by omega : n ≠ 0))
    have l (p q) : |f p - f q| ≤ e * dist p q := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => d x) (fun x _ => by rw [← norm_iteratedFDeriv_one]; exact hf.2 1 hn x) (mem_univ q) (mem_univ p)
    exact ⟨fun p _ => (b0 p).trans (by linarith), fun p _ q _ => holder_of_lipschitz (B := 2 * e) dist_nonneg α.coe_nonneg hα1 (by linarith)
      ((l p q).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)) ((abs_sub _ _).trans (by linarith [b0 p, b0 q])) le_rfl⟩
  have p1 (w : ℝ × ℝ) (hw : ‖w‖ ≤ 1) := step (n := 2) hw (by exact_mod_cast hk) h
  have p2 (w w' : ℝ × ℝ) (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) := step (n := 1) hw' (p1 w hw).1 fun j _ hj => (p1 w hw).2 j hj
  have hc : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact fin (by norm_num) (p1 _ u1)
  · exact fin (by norm_num) (p1 _ u2)
  · exact fin le_rfl (p2 _ _ u1 u1)
  · exact fin le_rfl (p2 _ _ u1 u2)
  · exact fin le_rfl (p2 _ _ u2 u2)

/-- The inverse of the identification. -/
def moveInv {ι : Type*} [Fintype ι] (ρ : ℝ) (τ c : ι → ℝ) (Δ : ι → ℝ × ℝ) (μ : ι → ℝ) : ℝ × ℝ → ℝ × ℝ := Function.invFun (moveMap ρ τ c Δ μ)

section
variable {ι : Type*} [Fintype ι] {a S ρ : ℝ} {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ}

theorem SmallMove.map_inv (h : SmallMove ρ τ c Δ μ) (p : ℝ × ℝ) : moveMap ρ τ c Δ μ (moveInv ρ τ c Δ μ p) = p := Function.rightInverse_invFun h.surjective p
theorem SmallMove.inv_map (h : SmallMove ρ τ c Δ μ) (p : ℝ × ℝ) : moveInv ρ τ c Δ μ (moveMap ρ τ c Δ μ p) = p := Function.leftInverse_invFun h.injective p
theorem SmallMove.inv_eq (h : SmallMove ρ τ c Δ μ) {p q : ℝ × ℝ} (e : moveMap ρ τ c Δ μ q = p) : moveInv ρ τ c Δ μ p = q := by rw [← e, h.inv_map]

theorem SmallMove.inv_lipschitz (h : SmallMove ρ τ c Δ μ) (p q : ℝ × ℝ) : dist (moveInv ρ τ c Δ μ p) (moveInv ρ τ c Δ μ q) ≤ 2 * dist p q := by
  have := h.lower (moveInv ρ τ c Δ μ p) (moveInv ρ τ c Δ μ q)
  rw [h.map_inv, h.map_inv] at this
  rw [dist_eq_norm, dist_eq_norm]
  linarith
end

/-- **The inverse of the identification is a map of sheets**, for small displacements. -/
theorem exists_inverse_sheetMap {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hπ : 2 * ρ < Real.pi) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧ ∀ {ι : Type*} [Fintype ι] {a S : ℝ} {τ c : ι → ℝ} {Δ : ι → ℝ × ℝ} {μ : ι → ℝ}, MovedSheet a S ρ τ c Δ μ → ∑ j, (‖Δ j‖ + |μ j|) ≤ s₀ →
      SheetMap α C a S (ρ / 2) (fun j => τ j + (Δ j).1) (fun j => c j + (Δ j).2) τ c (fun j => (1 + μ j)⁻¹) (moveInv ρ τ c Δ μ) := by
  obtain ⟨B, hB, jets⟩ := exists_moveSum_threeJets hρ hπ
  obtain ⟨C, hC, inv⟩ := near_inverse (E := ℝ × ℝ)
  set e := 1 + C with he
  have he1 : 1 ≤ e := by linarith
  refine ⟨100 * (2 * e) ^ 3, 1 / (2 * (B + 1)), by positivity, by positivity, fun {ι} _ {a S τ c Δ μ} h hs => ?_⟩
  set D := moveMap ρ τ c Δ μ with hD
  set Φ := moveInv ρ τ c Δ μ with hΦ
  have DΦ (p) : D (Φ p) = p := h.small.map_inv p
  have pos (j) : 0 < 1 + μ j := by linarith [(h.factor j).1]
  have lipΦ := h.small.inv_lipschitz
  have cΦ : Continuous Φ := (LipschitzWith.of_dist_le_mul (K := 2) fun p q => by exact_mod_cast lipΦ p q).continuous
  -- the derivatives of the inverse
  set ε := B * ∑ j, (‖Δ j‖ + |μ j|) with hε
  have hsum : 0 ≤ ∑ j, (‖Δ j‖ + |μ j|) := Finset.sum_nonneg fun j _ => by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hs
    rw [hε]; nlinarith
  have j3 := jets τ c Δ μ
  obtain ⟨sξ, bξ⟩ := inv univ univ (moveSum ρ τ c Δ μ) (fun p => Φ p - p) ε isOpen_univ isOpen_univ hε0 hε1 j3.smooth.contDiffOn (fun j hj p _ => j3.bound j hj p) (cΦ.sub continuous_id).continuousOn
    fun p _ => ⟨mem_univ _, by rw [add_sub_cancel]; exact DΦ p⟩
  rw [contDiffOn_univ] at sξ
  have eΦ : Φ = fun p => p + (Φ p - p) := by funext p; rw [add_sub_cancel]
  have sΦ : ContDiff ℝ 3 Φ := by rw [eΦ]; exact contDiff_id.add sξ
  have bΦ (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ 3) (p) : ‖iteratedFDeriv ℝ j Φ p‖ ≤ e := by
    have e1 : iteratedFDeriv ℝ j Φ p = iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x) p + iteratedFDeriv ℝ j (fun p => Φ p - p) p := by
      conv_lhs => rw [eΦ]
      exact iteratedFDeriv_add_apply (f := fun x : ℝ × ℝ => x) (g := fun p => Φ p - p) contDiffAt_id (sξ.contDiffAt.of_le (natCast_le_three hj))
    have b1 : ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x) p‖ ≤ 1 := by
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · obtain rfl : j = 1 := by omega
        rw [norm_iteratedFDeriv_one, fderiv_fun_id]; exact ContinuousLinearMap.norm_id_le
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have e : fderiv ℝ (fun x : ℝ × ℝ => x) = fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ) := funext fun _ => fderiv_fun_id
        rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add b1 ((bξ j hj p (mem_univ p)).trans ?_))
    nlinarith
  have comps (π : ℝ × ℝ →L[ℝ] ℝ) (hπ' : ‖π‖ ≤ 1) (i : Fin 6) (hi : 1 ≤ i.val) : HB univ (hd α) (2 * e) (smoothJet (fun p => π (Φ p)) i) :=
    smoothJet_HB hα1 (by linarith) (π.contDiff.comp sΦ) (fun j h1 hj p => (π.norm_iteratedFDeriv_comp_left sΦ.contDiffAt (natCast_le_three hj)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hπ').trans (bΦ j h1 hj p))) i hi
  have pj (D' : Set (ℝ × ℝ)) (π : ℝ × ℝ →L[ℝ] ℝ) : IsPatchJet D' (fun p => π (Φ p)) (smoothJet fun p => π (Φ p)) := by
    have s2 : ContDiff ℝ 2 fun p => π (Φ p) := (π.contDiff.comp sΦ).of_le (by norm_num)
    exact ⟨fun _ _ => rfl, fun z _ => (smoothJet_hasFDerivAt s2.contDiffAt).1.hasFDerivWithinAt, fun z _ => (smoothJet_hasFDerivAt s2.contDiffAt).2.1.hasFDerivWithinAt,
      fun z _ => (smoothJet_hasFDerivAt s2.contDiffAt).2.2.hasFDerivWithinAt⟩
  have rs {D' : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : HB univ (hd α) (2 * e) f) : HB D' (hd α) (2 * e) f := ⟨fun p _ => hf.bound p (mem_univ p), fun p _ q _ => hf.incr p (mem_univ p) q (mem_univ q)⟩
  have bd (D' : Set (ℝ × ℝ)) : PatchMapBound α D' Φ (smoothJet fun p => (Φ p).1) (smoothJet fun p => (Φ p).2) (2 * e) :=
    ⟨pj D' (ContinuousLinearMap.fst ℝ ℝ ℝ), pj D' (ContinuousLinearMap.snd ℝ ℝ ℝ), fun i hi => rs (comps _ (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) i hi), fun i hi => rs (comps _ (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) i hi),
      fun z _ w _ => (lipΦ z w).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩
  refine ⟨sΦ.of_le (by norm_num), lipΦ, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun j => ?_, fun j s p hs hp => ?_, fun j => ⟨0, fun z hz => ?_⟩, fun D' E g M hM hE hm hg => ?_⟩
  · refine h.small.inv_eq ?_
    have := moveMap_periodic ρ τ c Δ μ (Φ p)
    rw [show Φ p + (0, 2 * Real.pi) = ((Φ p).1, (Φ p).2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl, this]
    change D (Φ p) + _ = _
    rw [DΦ]
    exact Prod.ext (add_zero _) rfl
  · refine (h.small.half_plane hρ h.edge (Φ p)).mp ?_
    change a ≤ (D (Φ p)).1
    rwa [DΦ]
  · by_contra hcon
    have h1 := h.small.edge_lower hρ h.edge (Φ p)
    change |(D (Φ p)).1 - (Φ p).1| ≤ _ at h1
    rw [DΦ, abs_of_nonpos (by linarith [not_lt.mp hcon] : (Φ p).1 - a ≤ 0)] at h1
    linarith [(abs_le.mp h1).2, not_lt.mp hcon]
  · by_contra hcon
    have h1 : D (Φ p) = Φ p := h.end_eq hρ (not_lt.mp hcon)
    rw [DΦ] at h1
    rw [← h1] at hcon
    exact hcon hp
  · exact h.small.inv_eq (h.end_eq hρ hp)
  · obtain ⟨h1, h2⟩ := h.factor j
    constructor
    · rw [le_inv_comm₀ (by norm_num) (pos j)]; linarith
    · rw [inv_le_comm₀ (pos j) (by norm_num)]; linarith
  · by_contra hcon
    have h1 : (1 + μ j)⁻¹ * s ≤ ρ := by
      rw [inv_mul_le_iff₀ (pos j)]
      nlinarith [(h.factor j).1]
    have h2 := (h.small.outside hρ hπ h.apart pos (fun j => by nlinarith [(h.factor j).2]) j h1 (Φ p)).mpr (not_lt.mp hcon)
    change holeDist _ _ (D (Φ p)) ≤ _ at h2
    rw [DΦ, mul_inv_cancel_left₀ (pos j).ne'] at h2
    linarith
  · rw [show ((0 : ℝ), 2 * Real.pi * ((0 : ℤ) : ℝ)) = 0 by simp, add_zero]
    refine h.small.inv_eq ?_
    have e1 : Real.exp (-(z - (Real.log (1 + μ j)⁻¹, (0 : ℝ))).1) ≤ ρ := by
      change Real.exp (-(z.1 - Real.log (1 + μ j)⁻¹)) ≤ ρ
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (inv_pos.mpr (pos j)), inv_mul_le_iff₀ (pos j)]
      nlinarith [(h.factor j).1]
    rw [h.polar hρ hρ1 j e1]
    congr 1
    rw [Real.log_inv]
    refine Prod.ext ?_ ?_
    · change z.1 - -Real.log (1 + μ j) - Real.log (1 + μ j) = z.1
      ring
    · change z.2 - 0 - 0 = z.2
      ring
  · exact hg.comp_map hα1 hM (by linarith) hE (bd D') hm


end Steklov.Realization.Analytic
