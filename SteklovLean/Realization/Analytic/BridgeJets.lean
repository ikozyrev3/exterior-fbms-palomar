module

public import SteklovLean.Realization.Analytic.NeckOperatorComparison
public import SteklovLean.Realization.Finite.BridgeCatenoidVariation

@[expose] public section

/-! **prop:operator, the necks of the actual bridges.** The estimate of lem:bridgeerror(1) in the scaled norm gives the jet bounds used in
`neck_operator_comparison`. -/
noncomputable section
open Set Metric
open scoped ContDiff ENNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder

/-- The jet of a component of a map into a Euclidean space. -/
def jetOf {ι : Type*} [Fintype ι] (f : ℝ × ℝ → EuclideanSpace ℝ ι) (k : ι) : Fin 6 → ℝ × ℝ → ℝ :=
  ![fun p => f p k, fun p => (fderiv ℝ f p (1, 0)) k, fun p => (fderiv ℝ f p (0, 1)) k, fun p => (fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0)) k,
    fun p => (fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)) k, fun p => (fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)) k]

section
variable {ι : Type*} [Fintype ι] {f g : ℝ × ℝ → EuclideanSpace ℝ ι} {D : Set (ℝ × ℝ)}

/-- `jetOf` consists of the derivatives of the component. -/
theorem isJet_jetOf (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (k : ι) : IsJet D (jetOf f k) := by
  have pr (y : EuclideanSpace ℝ ι) : HasFDerivAt (fun z : EuclideanSpace ℝ ι => z k) (EuclideanSpace.proj (𝕜 := ℝ) k) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have l1 (p : ℝ × ℝ) : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have l2 (p : ℝ × ℝ) : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have c (p) (hp : p ∈ D) : ContDiffAt ℝ 2 f p := hf.contDiffAt (hD.mem_nhds hp)
  have d1 (p) (hp : p ∈ D) : HasFDerivAt f (fderiv ℝ f p) p := ((c p hp).differentiableAt (by norm_num)).hasFDerivAt
  have d2 (p) (hp : p ∈ D) : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    (((c p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have s (p) (hp : p ∈ D) : fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) :=
    ((c p hp).isSymmSndFDerivAt (by simp)).eq _ _
  have e2 (p) (hp : p ∈ D) (v : ℝ × ℝ) : HasFDerivAt (fun q => fderiv ℝ f q v) ((ContinuousLinearMap.apply ℝ _ v).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) v).hasFDerivAt.comp p (d2 p hp)
  constructor <;> intro p hp
  · exact ((pr _).comp_hasDerivAt p.1 ((d1 p hp).comp_hasDerivAt p.1 (l1 p))).hasDerivWithinAt
  · exact ((pr _).comp_hasDerivAt p.2 ((d1 p hp).comp_hasDerivAt p.2 (l2 p))).hasDerivWithinAt
  · exact ((pr _).comp_hasDerivAt p.1 ((e2 p hp (1, 0)).comp_hasDerivAt p.1 (l1 p))).hasDerivWithinAt
  · exact ((pr _).comp_hasDerivAt p.2 ((e2 p hp (1, 0)).comp_hasDerivAt p.2 (l2 p))).hasDerivWithinAt
  · exact ((pr _).comp_hasDerivAt p.1 ((e2 p hp (0, 1)).comp_hasDerivAt p.1 (l1 p))).hasDerivWithinAt.congr_deriv (congrArg (· k) (s p hp))
  · exact ((pr _).comp_hasDerivAt p.2 ((e2 p hp (0, 1)).comp_hasDerivAt p.2 (l2 p))).hasDerivWithinAt

/-- `jetOf` is linear. -/
theorem jetOf_sub (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D) (k : ι) (j : Fin 6) {p : ℝ × ℝ} (hp : p ∈ D) :
    jetOf (fun q => f q - g q) k j p = jetOf f k j p - jetOf g k j p := by
  have cf (p) (hp : p ∈ D) : ContDiffAt ℝ 2 f p := hf.contDiffAt (hD.mem_nhds hp)
  have cg (p) (hp : p ∈ D) : ContDiffAt ℝ 2 g p := hg.contDiffAt (hD.mem_nhds hp)
  have e (q) (hq : q ∈ D) : fderiv ℝ (fun q => f q - g q) q = fderiv ℝ f q - fderiv ℝ g q :=
    fderiv_fun_sub ((cf q hq).differentiableAt (by norm_num)) ((cg q hq).differentiableAt (by norm_num))
  have e' : fderiv ℝ (fderiv ℝ fun q => f q - g q) p = fderiv ℝ (fderiv ℝ f) p - fderiv ℝ (fderiv ℝ g) p := by
    have h : fderiv ℝ (fun q => f q - g q) =ᶠ[nhds p] fun q => fderiv ℝ f q - fderiv ℝ g q := by
      filter_upwards [hD.mem_nhds hp] with q hq using e q hq
    rw [h.fderiv_eq]
    exact fderiv_fun_sub (((cf p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (((cg p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  fin_cases j <;> simp [jetOf, e p hp, e']

/-- A linear functional of norm at most one of a function with value and derivative bounded by `e`. -/
theorem HB_of_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : ℝ × ℝ → G} {φ' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] G} {α e : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (he : 0 ≤ e) (hc : Convex ℝ D) (h : ∀ p ∈ D, HasFDerivAt φ (φ' p) p) (h0 : ∀ p ∈ D, ‖φ p‖ ≤ e) (h1 : ∀ p ∈ D, ‖φ' p‖ ≤ e) (L : G →ₗ[ℝ] ℝ)
    (hL : ∀ y, |L y| ≤ ‖y‖) : HB D (hd α) (2 * e) fun p => L (φ p) :=
  HB_of_lipschitz hα hα1 he (fun p hp => (hL _).trans (h0 p hp)) fun p hp q hq => by
    rw [← map_sub, dist_eq_norm]
    exact (hL _).trans (hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx => (h x hx).hasFDerivWithinAt) h1 hq hp)

/-- A linear functional of norm at most one of a directional derivative. -/
theorem HB_of_fderiv_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : ℝ × ℝ → G} {α e : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e)
    (hc : Convex ℝ D) (h : ∀ p ∈ D, ContDiffAt ℝ 2 φ p) (h1 : ∀ p ∈ D, ‖iteratedFDeriv ℝ 1 φ p‖ ≤ e) (h2 : ∀ p ∈ D, ‖iteratedFDeriv ℝ 2 φ p‖ ≤ e)
    (L : G →ₗ[ℝ] ℝ) (hL : ∀ y, |L y| ≤ ‖y‖) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) : HB D (hd α) (2 * e) fun p => L (fderiv ℝ φ p v) := by
  refine HB_of_fderiv (φ := fderiv ℝ φ) (φ' := fderiv ℝ (fderiv ℝ φ)) hα hα1 he hc
    (fun p hp => (((h p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt) (fun p hp => ?_) (fun p hp => ?_)
    (L ∘ₗ (ContinuousLinearMap.apply ℝ G v).toLinearMap) fun T => (hL _).trans ((T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
  · rw [← norm_iteratedFDeriv_one]; exact h1 p hp
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h2 p hp

/-- **From derivative bounds to jet bounds.** -/
theorem HB_jetOf {α e : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e) (hc : Convex ℝ D) (hD : IsOpen D) (hf : ContDiffOn ℝ 3 f D)
    (h : ∀ j ≤ 3, ∀ p ∈ D, ‖iteratedFDeriv ℝ j f p‖ ≤ e) (k : ι) (j : Fin 6) : HB D (hd α) (2 * e) (jetOf f k j) := by
  have c (p) (hp : p ∈ D) : ContDiffAt ℝ 3 f p := hf.contDiffAt (hD.mem_nhds hp)
  have c1 (p) (hp : p ∈ D) : ContDiffAt ℝ 2 (fderiv ℝ f) p := (c p hp).fderiv_right (by norm_num)
  have n0 (p) (hp : p ∈ D) : ‖f p‖ ≤ e := by simpa using h 0 (by norm_num) p hp
  have n1 (p) (hp : p ∈ D) : ‖fderiv ℝ f p‖ ≤ e := by rw [← norm_iteratedFDeriv_one]; exact h 1 (by norm_num) p hp
  let P : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ ι →L[ℝ] ℝ).toLinearMap
  have hP (y : EuclideanSpace ℝ ι) : |P y| ≤ ‖y‖ := PiLp.norm_apply_le y k
  have u1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have u2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have s0 := HB_of_fderiv hα hα1 he hc (fun p hp => ((c p hp).differentiableAt (by norm_num)).hasFDerivAt) n0 n1 P hP
  have s1 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) := HB_of_fderiv_apply hα hα1 he hc (fun p hp => (c p hp).of_le (by norm_num)) (h 1 (by norm_num))
    (h 2 (by norm_num)) P hP hv
  have s2 (v w : ℝ × ℝ) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) := HB_of_fderiv_apply (φ := fderiv ℝ f) hα hα1 he hc c1
    (fun p hp => by rw [norm_iteratedFDeriv_fderiv]; exact h 2 (by norm_num) p hp) (fun p hp => by rw [norm_iteratedFDeriv_fderiv]; exact h 3 le_rfl p hp)
    (P ∘ₗ (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) w).toLinearMap)
    (fun T => (hP _).trans ((T.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw))) hv
  fin_cases j
  exacts [s0, s1 _ u1, s1 _ u2, s2 _ _ u1 u1, s2 _ _ u2 u1, s2 _ _ u2 u2]
end

/-- The derivatives are bounded by the scaled norm with scale `1`, on an open set. -/
theorem iteratedFDeriv_le_scaled {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set (ℝ × ℝ)} (hD : IsOpen D) {n : ℕ} {α : ℝ}
    {f : ℝ × ℝ → G} (h : MemScaledHolder D n α 1 f) {j : ℕ} (hj : j ≤ n) {p : ℝ × ℝ} (hp : p ∈ D) :
    ‖iteratedFDeriv ℝ j f p‖ ≤ scaledHolderNorm D n α 1 f := by
  have h1 : ENNReal.ofReal ‖iteratedFDerivWithin ℝ j f D p‖ ≤ eScaledHolderNorm D n α 1 f := by
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal ((1 : ℝ) ^ j) * eSupNormOn D (iteratedFDerivWithin ℝ j f D)) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    rw [one_pow, ENNReal.ofReal_one, one_mul]
    unfold eSupNormOn
    exact le_iSup (fun x : D => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j f D x‖) ⟨p, hp⟩
  rw [← iteratedFDerivWithin_of_isOpen j hD hp]
  exact (ENNReal.ofReal_le_iff_le_toReal h.2.2.2.2.ne).mp h1

/-- On an open set the derivatives in a jet are determined by the function, and do not see an additive constant. -/
theorem IsJet.unique {D : Set (ℝ × ℝ)} (hD : IsOpen D) {u v : Fin 6 → ℝ × ℝ → ℝ} (hu : IsJet D u) (hv : IsJet D v) {c : ℝ}
    (h : ∀ p ∈ D, u 0 p = v 0 p + c) (j : Fin 5) : ∀ p ∈ D, u j.succ p = v j.succ p := by
  have one {f g f' g' : ℝ × ℝ → ℝ} {c : ℝ} (hf : ∀ p ∈ D, HasDerivWithinAt (fun t => f (t, p.2)) (f' p) {t | (t, p.2) ∈ D} p.1)
      (hg : ∀ p ∈ D, HasDerivWithinAt (fun t => g (t, p.2)) (g' p) {t | (t, p.2) ∈ D} p.1) (e : ∀ p ∈ D, f p = g p + c) : ∀ p ∈ D, f' p = g' p := fun p hp =>
    ((hD.preimage (by fun_prop : Continuous fun t : ℝ => (t, p.2))).uniqueDiffWithinAt (x := p.1) hp).eq_deriv _ (hf p hp)
      (((hg p hp).add_const c).congr (fun t ht => e (t, p.2) ht) (e p hp))
  have two {f g f' g' : ℝ × ℝ → ℝ} {c : ℝ} (hf : ∀ p ∈ D, HasDerivWithinAt (fun t => f (p.1, t)) (f' p) {t | (p.1, t) ∈ D} p.2)
      (hg : ∀ p ∈ D, HasDerivWithinAt (fun t => g (p.1, t)) (g' p) {t | (p.1, t) ∈ D} p.2) (e : ∀ p ∈ D, f p = g p + c) : ∀ p ∈ D, f' p = g' p := fun p hp =>
    ((hD.preimage (by fun_prop : Continuous fun t : ℝ => (p.1, t))).uniqueDiffWithinAt (x := p.2) hp).eq_deriv _ (hf p hp)
      (((hg p hp).add_const c).congr (fun t ht => e (p.1, t) ht) (e p hp))
  have e1 := one hu.d1 hv.d1 h
  have e2 := two hu.d2 hv.d2 h
  have z {f g : ℝ × ℝ → ℝ} (e : ∀ p ∈ D, f p = g p) : ∀ p ∈ D, f p = g p + 0 := fun p hp => (e p hp).trans (add_zero _).symm
  fin_cases j
  exacts [e1, e2, one hu.d11 hv.d11 (z e1), two hu.d12 hv.d12 (z e1), two hu.d22 hv.d22 (z e2)]

/-- `jetOf` commutes with multiplication by a constant. -/
theorem jetOf_smul {ι : Type*} [Fintype ι] {f : ℝ × ℝ → EuclideanSpace ℝ ι} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hf : ContDiffOn ℝ 2 f D) (r : ℝ) (k : ι)
    (j : Fin 6) {p : ℝ × ℝ} (hp : p ∈ D) : jetOf (fun q => r • f q) k j p = r * jetOf f k j p := by
  have cf (p) (hp : p ∈ D) : ContDiffAt ℝ 2 f p := hf.contDiffAt (hD.mem_nhds hp)
  have e (q) (hq : q ∈ D) : fderiv ℝ (fun q => r • f q) q = r • fderiv ℝ f q := fderiv_fun_const_smul ((cf q hq).differentiableAt (by norm_num)) r
  have e' : fderiv ℝ (fderiv ℝ fun q => r • f q) p = r • fderiv ℝ (fderiv ℝ f) p := by
    have h : fderiv ℝ (fun q => r • f q) =ᶠ[nhds p] fun q => r • fderiv ℝ f q := by
      filter_upwards [hD.mem_nhds hp] with q hq using e q hq
    rw [h.fderiv_eq]
    exact fderiv_fun_const_smul (((cf p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) r
  fin_cases j <;> simp [jetOf, e p hp, e']

open BridgeCurvature in
theorem cat_contDiff : ContDiff ℝ 3 fun p : ℝ × ℝ => cat p.1 p.2 := by
  unfold cat vec
  have h1 : ContDiff ℝ 3 fun p : ℝ × ℝ => Real.cosh p.1 := Real.contDiff_cosh.comp contDiff_fst
  have h2 : ContDiff ℝ 3 fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have h3 : ContDiff ℝ 3 fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  exact (((h1.mul h2).smul contDiff_const).add ((h1.mul h3).smul contDiff_const)).add (contDiff_fst.smul contDiff_const)

/-- `f` is `C³` on `D` and its derivatives through order three are bounded by `M`. -/
structure C3Bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (D : Set (ℝ × ℝ)) (M : ℝ) (f : ℝ × ℝ → G) : Prop where
  smooth : ContDiffOn ℝ 3 f D
  bound : ∀ j ≤ 3, ∀ p ∈ D, ‖iteratedFDeriv ℝ j f p‖ ≤ M

theorem C3Bound.of_scaled {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Set (ℝ × ℝ)} (hD : IsOpen D) {α M : ℝ} {f : ℝ × ℝ → G}
    (h : MemScaledHolder D 4 α 1 f) (hM : scaledHolderNorm D 4 α 1 f ≤ M) : C3Bound D M f :=
  ⟨h.2.2.2.1.of_le (by norm_num), fun _ hj _ hp => (iteratedFDeriv_le_scaled hD h (by omega) hp).trans hM⟩

open BridgeCurvature in
/-- **A chart close to a translated catenoid.** If on an open convex patch `D` in the unit ball about `x₀` the chart `Y`, divided by the local scale `ρ = a cosh σ₀`, differs from
`c + Cat_a` by at most `δ` with its derivatives through order three, and the conjugating factor differs from `1` by `δ'` through order two, then `(a cosh σ)²` times the
conjugated Jacobi operator of `Y` differs from `L_cat` by `C (δ + δ')`. -/
theorem near_catenoid_operator :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 1 ≤ C ∧ ∀ (α a δ δ' M : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)) (c : EuclideanSpace ℝ (Fin 3)) (Y : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (w u : Fin 6 → ℝ × ℝ → ℝ), IsOpen D → Convex ℝ D → D ⊆ ball x₀ 1 → 0 ≤ α → α ≤ 1 → 0 < a → 0 ≤ δ → 0 ≤ δ' → δ + δ' ≤ ε₀ → 0 ≤ M →
      C3Bound D δ (fun x => (a * Real.cosh x₀.1)⁻¹ • (Y x - (c + a • cat x.1 x.2))) →
      (∀ j, HB D (hd α) δ' fun p => oneJet j p - w j p) → (∀ m, HB D (hd α) M (u m)) →
      (∀ k, IsJet D (jetOf Y k)) ∧ (∀ p ∈ D, 0 < gdet (entries (jetOf Y) w p)) ∧ HB D (hd α) (C * (δ + δ') * M) fun p =>
        catOperator p.1 (fun m => u m p) - (a * Real.cosh p.1) ^ 2 * conjJacobi (entries (jetOf Y) w p) fun m => u m p := by
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := neck_operator_comparison
  refine ⟨ε₀ / 2, 2 * C, by positivity, by linarith, ?_⟩
  intro α a δ δ' M x₀ D c Y w u hD hDc hDb hα hα1 ha hδ hδ' hε hM hY hw hu
  set ρ := a * Real.cosh x₀.1 with hρd
  set N := fun x : ℝ × ℝ => ρ⁻¹ • (Y x - (c + a • cat x.1 x.2)) with hN
  have hcosh := Real.cosh_pos x₀.1
  have hρ : 0 < ρ := mul_pos ha hcosh
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  have cN : ContDiffOn ℝ 3 N D := hY.smooth
  have cg : ContDiff ℝ 3 fun x : ℝ × ℝ => c + a • cat x.1 x.2 := contDiff_const.add (cat_contDiff.const_smul a)
  have cY : ContDiffOn ℝ 3 Y D := ((cN.const_smul ρ).add cg.contDiffOn).congr fun x _ => by
    simp only [hN, smul_inv_smul₀ hρ.ne', sub_add_cancel]
  have cY2 : ContDiffOn ℝ 2 Y D := cY.of_le (by norm_num)
  have cg2 : ContDiffOn ℝ 2 (fun x : ℝ × ℝ => c + a • cat x.1 x.2) D := (cg.of_le (by norm_num)).contDiffOn
  have jN (k) (j) := HB_jetOf hα hα1 hδ hDc hD cN hY.bound k j
  -- the jets of the translated catenoid
  have jcat (k : Fin 3) (j : Fin 5) (p) (hp : p ∈ D) :
      ρ⁻¹ * jetOf (fun x : ℝ × ℝ => c + a • cat x.1 x.2) k j.succ p = catJet (Real.cosh x₀.1) k j.succ p := by
    rw [← jetOf_smul hD cg2 ρ⁻¹ k j.succ hp]
    refine IsJet.unique hD (isJet_jetOf hD (cg2.const_smul ρ⁻¹) k) (isJet_catJet _ _ k) (c := ρ⁻¹ * c k) (fun q _ => ?_) j p hp
    have e : ρ⁻¹ * a = (Real.cosh x₀.1)⁻¹ := by rw [hρd]; field_simp
    have e2 (y : ℝ) : ρ⁻¹ * (a * y) = y / Real.cosh x₀.1 := by rw [← mul_assoc, e]; ring
    fin_cases k <;> simp [jetOf, catJet, cat, vec] <;> rw [e2] <;> ring
  have jets (k : Fin 3) (j : Fin 5) (p) (hp : p ∈ D) :
      jetOf N k j.succ p = ρ⁻¹ * jetOf Y k j.succ p - catJet (Real.cosh x₀.1) k j.succ p := by
    rw [hN, jetOf_smul hD (cY2.sub cg2) ρ⁻¹ k j.succ hp, jetOf_sub hD cY2 cg2 k j.succ hp, mul_sub, jcat k j p hp]
  have sub : D ⊆ window x₀.1 univ := fun p hp => by
    have h1 : |p.1 - x₀.1| < 1 := (le_max_left _ _).trans_lt (mem_ball.mp (hDb hp))
    have h2 := abs_lt.mp h1
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  obtain ⟨hdet, key⟩ := h α x₀.1 (2 * (δ + δ')) M D (fun k j p => ρ⁻¹ * jetOf Y k j p) w u sub hα hα1 (by positivity) (by linarith) hM
    (fun k j => ((jN k j.succ).neg.congr fun p hp => by rw [jets k j p hp]; ring).mono hh (by linarith)) (fun j => (hw j).mono hh (by linarith)) hu
  have scale (p : ℝ × ℝ) : gdet (entries (fun k j p => ρ⁻¹ * jetOf Y k j p) w p) = (ρ⁻¹ ^ 2) ^ 2 * gdet (entries (jetOf Y) w p) := by
    simp only [gdet, dot, entries, Sum.elim_inl]
    ring
  have pos (p) (hp : p ∈ D) : 0 < gdet (entries (jetOf Y) w p) :=
    pos_of_mul_pos_right (scale p ▸ hdet p hp) (by positivity)
  refine ⟨isJet_jetOf hD cY2, pos, (key.congr fun p hp => ?_).mono hh (le_of_eq (by ring))⟩
  rw [conjJacobi_scale hρ (a := entries (jetOf Y) w p) (b := entries (fun k j p => ρ⁻¹ * jetOf Y k j p) w p) (fun _ => rfl) (fun _ => rfl) (pos p hp), ← mul_assoc]
  congr 2
  rw [hρd]
  field_simp

section Bridges
open BridgeCurvature
variable {α K : ℝ}


end Bridges
end Steklov.Realization.Analytic.Jets
