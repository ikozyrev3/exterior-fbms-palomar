module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.AuxiliaryCoefficients
public import SteklovLean.Realization.Analytic.DoublingEndOperator

@[expose] public section

/-! **lem:continuity: a chart that depends smoothly on parameters has a continuous operator.** Let `𝒳 (v, q)` be three times differentiable jointly at `(v₀, q₀)` and let `𝒳 (v₀, ·)` be an immersion at `q₀`. There is a disc about
`q₀`, which does not depend on `ε`, such that on all its convex open subsets the operators and conormals of `𝒳 (v, ·)` and `𝒳 (v₀, ·)` differ by at most `ε` for `v` near `v₀`. By compactness there is one size for a compact
set of points. -/
noncomputable section
open scoped Topology ContDiff NNReal
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open Jets
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section slice
variable {V X G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives in the second variable are the restrictions of the derivatives in both. -/
theorem iteratedFDeriv_slice {f : V × X → G} {v : V} {q : X} {n : ℕ} (h : ContDiffAt ℝ n f (v, q)) :
    iteratedFDeriv ℝ n (fun q => f (v, q)) q = (iteratedFDeriv ℝ n f (v, q)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ V X := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hU, hq⟩ := _root_.mem_nhds_iff.mp hu
  have hs : IsOpen ((fun y : V × X => (v, 0) + y) ⁻¹' U) := hU.preimage (by fun_prop)
  have hg : ContDiffOn ℝ n (fun y : V × X => f ((v, 0) + y)) ((fun y : V × X => (v, 0) + y) ⁻¹' U) := (hf.mono (by exact hUu)).comp (by fun_prop) fun y hy => hy
  have hx : ContinuousLinearMap.inr ℝ V X q ∈ (fun y : V × X => (v, 0) + y) ⁻¹' U := by simpa using hq
  have hs' := hs.preimage (ContinuousLinearMap.inr ℝ V X).continuous
  have e := (ContinuousLinearMap.inr ℝ V X).iteratedFDerivWithin_comp_right hg hs.uniqueDiffOn hs'.uniqueDiffOn hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hs hx, iteratedFDerivWithin_of_isOpen n hs' hx, iteratedFDeriv_comp_add_left] at e
  have k : (fun y : V × X => f ((v, 0) + y)) ∘ ContinuousLinearMap.inr ℝ V X = fun q => f (v, q) := by funext q; simp
  rw [k] at e
  simpa using e

/-- **The derivatives of the slices are close**, on a ball that does not depend on `ε`. -/
theorem exists_slice_close [ProperSpace X] {f : V × X → G} {v₀ : V} {q₀ : X} (h : ContDiffAt ℝ 3 f (v₀, q₀)) : ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
    (∀ q ∈ closedBall q₀ ρ, ContDiffAt ℝ 3 (fun q => f (v₀, q)) q ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => f (v₀, q)) q‖ ≤ B) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 v₀, ∀ q ∈ closedBall q₀ ρ, ContDiffAt ℝ 3 (fun q => f (v, q)) q ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => f (v, q) - f (v₀, q)) q‖ ≤ ε := by
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff_ball.mp (h.eventually (by simp))
  have sl {y : V × X} (hy : ContDiffAt ℝ 3 f y) : ContDiffAt ℝ 3 (fun q => f (y.1, q)) y.2 := ContDiffAt.comp y.2 (g := f) (f := fun q => (y.1, q)) hy (contDiffAt_const.prodMk contDiffAt_id)
  let J : (j : ℕ) → V × X → ContinuousMultilinearMap ℝ (fun _ : Fin j => X) G := fun j y => (iteratedFDeriv ℝ j f y).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ V X
  have le (j : ℕ) (hj : j ≤ 3) : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have cJ (j : ℕ) (hj : j ≤ 3) {y : V × X} (hy : ContDiffAt ℝ 3 f y) : ContinuousAt (J j) y :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (F := G) fun _ : Fin j => ContinuousLinearMap.inr ℝ V X).continuous.continuousAt.comp (hy.continuousAt_iteratedFDeriv (le j hj))
  have mem {q : X} (hq : q ∈ closedBall q₀ (r / 2)) : (v₀, q) ∈ ball (v₀, q₀) r := by
    rw [mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hr ((mem_closedBall.mp hq).trans_lt (by linarith))
  have K : IsCompact (closedBall q₀ (r / 2)) := isCompact_closedBall _ _
  have bd (j : ℕ) (hj : j ≤ 3) : ∃ B, ∀ q ∈ closedBall q₀ (r / 2), ‖J j (v₀, q)‖ ≤ B :=
    K.exists_bound_of_continuousOn fun q hq => (ContinuousAt.comp (g := J j) (f := fun q => (v₀, q)) (cJ j hj (near _ (mem hq))) (by fun_prop)).continuousWithinAt
  choose! B hB using bd
  refine ⟨r / 2, ∑ j ∈ Finset.range 4, |B j|, by positivity, by positivity, fun q hq => ⟨sl (near _ (mem hq)), fun j hj => ?_⟩, fun ε hε => ?_⟩
  · rw [iteratedFDeriv_slice ((near _ (mem hq)).of_le (le j hj))]
    exact (hB j hj q hq).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))))
  · refine K.eventually_forall_of_forall_eventually fun q hq => ?_
    have c0 : Tendsto (fun x : V × X => (x.1, x.2)) (𝓝 (v₀, q)) (𝓝 (v₀, q)) := tendsto_id
    have c1 : Tendsto (fun x : V × X => (v₀, x.2)) (𝓝 (v₀, q)) (𝓝 (v₀, q)) := (by fun_prop : Continuous fun x : V × X => (v₀, x.2)).tendsto (v₀, q)
    have n0 := near _ (mem hq)
    have small : ∀ᶠ x : V × X in 𝓝 (v₀, q), ∀ j ∈ Finset.range 4, ‖J j (x.1, x.2) - J j (v₀, x.2)‖ < ε := by
      rw [Filter.eventually_all_finset]
      intro j hj
      have j3 : j ≤ 3 := by have := Finset.mem_range.mp hj; omega
      have t := (((cJ j j3 n0).tendsto.comp c0).sub ((cJ j j3 n0).tendsto.comp c1)).norm
      rw [sub_self, norm_zero] at t
      exact t.eventually (gt_mem_nhds hε)
    have n1 : ∀ᶠ y in 𝓝 (v₀, q), ContDiffAt ℝ 3 f y := n0.eventually (by simp)
    have n2 : ∀ᶠ x : V × X in 𝓝 (v₀, q), ContDiffAt ℝ 3 f (x.1, x.2) := c0.eventually n1
    have n3 : ∀ᶠ x : V × X in 𝓝 (v₀, q), ContDiffAt ℝ 3 f (v₀, x.2) := c1.eventually n1
    filter_upwards [small, n2, n3] with x h1 h2 h3
    refine ⟨sl h2, fun j hj => ?_⟩
    have e : iteratedFDeriv ℝ j (fun q => f (x.1, q) - f (v₀, q)) x.2 = J j (x.1, x.2) - J j (v₀, x.2) := by
      have := iteratedFDeriv_sub_apply ((sl h2).of_le (le j hj)) ((sl h3).of_le (le j hj))
      refine this.trans ?_
      rw [iteratedFDeriv_slice (h2.of_le (le j hj)), iteratedFDeriv_slice (h3.of_le (le j hj))]
    rw [e]
    exact (h1 j (Finset.mem_range.mpr (by omega))).le
end slice

/-- **The data of two close charts**: the hypotheses of `chart_perturbation` and `chart_aux_perturbation` at the scale `1` with the constants `K` and `ε`, and the smoothness of the second chart. -/
def ChartsClose (α K ε : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → ExteriorAmbient) : Prop :=
  let w := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)
  let w' := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)
  C3Bound D K (fun x => (1 : ℝ)⁻¹ • Y x) ∧ C3Bound D ε (fun x => (1 : ℝ)⁻¹ • (Y' x - Y x)) ∧ (∀ p ∈ D, (1 : ℝ) ^ 4 ≤ K * gdet (entries (jetOf Y) w p)) ∧ (∀ j, HB D (hd α) K (w j)) ∧
    (∀ p ∈ D, 1 ≤ K * w 0 p) ∧ (∀ j, HB D (hd α) ε fun p => w j p - w' j p) ∧ (∀ k, IsJet D (jetOf Y' k)) ∧ IsJet D w ∧ IsJet D w'

/-- **Charts that depend smoothly on parameters are close.** The size `ρ` and the constant `K` do not depend on `ε`. -/
theorem charts_close {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {v₀ : V} {q₀ : ℝ × ℝ} (h : ContDiffAt ℝ 3 𝒳 (v₀, q₀))
    (imm : 0 < gdet (entries (jetOf fun q => 𝒳 (v₀, q)) 0 q₀)) (hΩ : ContDiffAt ℝ 3 articleAuxiliaryRadialOmegaAmbient (𝒳 (v₀, q₀))) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 v₀, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ ball q₀ ρ → ChartsClose α K ε D (fun q => 𝒳 (v₀, q)) fun q => 𝒳 (v, q) := by
  let 𝒲 : V × ℝ × ℝ → EuclideanSpace ℝ (Fin 1) := fun y => scalarEmb (articleAuxiliaryRadialOmegaAmbient (𝒳 y))
  have h𝒲 : ContDiffAt ℝ 3 𝒲 (v₀, q₀) := scalarEmb.contDiff.contDiffAt.comp _ (hΩ.comp (v₀, q₀) h)
  obtain ⟨ρ₁, B₁, hρ₁, hB₁, base₁, close₁⟩ := exists_slice_close h
  obtain ⟨ρ₂, B₂, hρ₂, hB₂, base₂, close₂⟩ := exists_slice_close h𝒲
  let Y := fun q => 𝒳 (v₀, q)
  let w := scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Y q)
  have w0 (Z : ℝ × ℝ → ExteriorAmbient) (p) : scalarJet (fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) 0 p = articleAuxiliaryRadialOmegaAmbient (Z p) := by simp [scalarJet, jetOf, scalarEmb]
  have gi (X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w w' : Fin 6 → ℝ × ℝ → ℝ) (p) : gdet (entries X w p) = gdet (entries X w' p) := rfl
  -- lower bounds near `q₀`
  have cY := (base₁ q₀ (mem_closedBall_self hρ₁.le)).1
  have cg : ContinuousAt (fun q => gdet (entries (jetOf Y) 0 q)) q₀ := by
    have c1 : ContinuousAt (fderiv ℝ Y) q₀ := (cY.fderiv_right (m := 2) (by norm_num)).continuousAt
    have c (v : ℝ × ℝ) (k : Fin 3) : ContinuousAt (fun q => (fderiv ℝ Y q v) k) q₀ :=
      (PiLp.continuous_apply 2 _ k).continuousAt.comp (f := fun q => fderiv ℝ Y q v) (c1.clm_apply continuousAt_const)
    have d (i j : Fin 5) (hi : ∀ k, ContinuousAt (fun q => jetOf Y k i.succ q) q₀) (hj : ∀ k, ContinuousAt (fun q => jetOf Y k j.succ q) q₀) :
        ContinuousAt (fun q => dot (entries (jetOf Y) 0 q) i j) q₀ := by
      unfold dot
      exact (((hi 0).mul (hj 0)).add ((hi 1).mul (hj 1))).add ((hi 2).mul (hj 2))
    have h0 (k) : ContinuousAt (fun q => jetOf Y k (0 : Fin 5).succ q) q₀ := c (1, 0) k
    have h1 (k) : ContinuousAt (fun q => jetOf Y k (1 : Fin 5).succ q) q₀ := c (0, 1) k
    unfold gdet
    exact ((d 0 0 h0 h0).mul (d 1 1 h1 h1)).sub ((d 0 1 h0 h1).mul (d 0 1 h0 h1))
  have cw : ContinuousAt (fun q => articleAuxiliaryRadialOmegaAmbient (Y q)) q₀ := hΩ.continuousAt.comp (f := Y) cY.continuousAt
  have p0 : 0 < articleAuxiliaryRadialOmegaAmbient (Y q₀) := articleAuxiliaryRadialOmegaProfile_pos _
  obtain ⟨ρ₃, hρ₃, low⟩ := Metric.eventually_nhds_iff_ball.mp ((cg.eventually (lt_mem_nhds (half_lt_self imm))).and (cw.eventually (lt_mem_nhds (half_lt_self p0))))
  set g₀ := gdet (entries (jetOf fun q => 𝒳 (v₀, q)) 0 q₀)
  set o₀ := articleAuxiliaryRadialOmegaAmbient (Y q₀)
  let K := 1 + B₁ + 2 * B₂ + 2 / g₀ + 2 / o₀
  have i1 : 0 < 2 / g₀ := by positivity
  have i2 : 0 < 2 / o₀ := by positivity
  have K1 : 1 ≤ K := by simp only [K]; linarith
  refine ⟨min ρ₁ (min ρ₂ ρ₃), K, by positivity, K1, fun ε hε => ?_⟩
  let η := ε / 2
  have hη : 0 < η := by positivity
  have e1 : 2 * η = ε := by simp only [η]; ring
  filter_upwards [close₁ η hη, close₂ η hη] with v c₁ c₂ D hD hDc hDb
  have s1 {p} (hp : p ∈ D) : p ∈ closedBall q₀ ρ₁ := ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (hDb hp))
  have s2 {p} (hp : p ∈ D) : p ∈ closedBall q₀ ρ₂ := ball_subset_closedBall (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hDb hp))
  have s3 {p} (hp : p ∈ D) := low p (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hDb hp))
  let Y' := fun q => 𝒳 (v, q)
  let w' := scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Y' q)
  have hhd := hd_nonneg (Y := ℝ × ℝ) α
  have two : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have bY : C3Bound D K Y := ⟨fun p hp => (base₁ p (s1 hp)).1.contDiffWithinAt, fun j hj p hp => ((base₁ p (s1 hp)).2 j hj).trans (by simp only [K]; linarith)⟩
  have sY' : ContDiffOn ℝ 3 Y' D := fun p hp => (c₁ p (s1 hp)).1.contDiffWithinAt
  have bw : C3Bound D B₂ fun q => 𝒲 (v₀, q) := ⟨fun p hp => (base₂ p (s2 hp)).1.contDiffWithinAt, fun j hj p hp => (base₂ p (s2 hp)).2 j hj⟩
  have sw' : ContDiffOn ℝ 3 (fun q => 𝒲 (v, q)) D := fun p hp => (c₂ p (s2 hp)).1.contDiffWithinAt
  have dY : C3Bound D η fun q => Y' q - Y q := ⟨sY'.sub bY.smooth, fun j hj p hp => (c₁ p (s1 hp)).2 j hj⟩
  have dw : C3Bound D η fun q => 𝒲 (v, q) - 𝒲 (v₀, q) := ⟨sw'.sub bw.smooth, fun j hj p hp => (c₂ p (s2 hp)).2 j hj⟩
  have hw (j) : HB D (hd α) K (w j) := (HB_jetOf hα hα1 hB₂ hDc hD bw.smooth bw.bound 0 j).mono hhd (by simp only [K]; linarith)
  have hww (j) : HB D (hd α) (2 * η) fun p => w j p - w' j p := by
    refine ((HB_jetOf hα hα1 hη.le hDc hD dw.smooth dw.bound 0 j).neg.congr fun p hp => ?_)
    rw [jetOf_sub hD (sw'.of_le two) (bw.smooth.of_le two) 0 j hp, neg_sub]
    rfl
  have hdet (p) (hp : p ∈ D) : (1 : ℝ) ^ 4 ≤ K * gdet (entries (jetOf Y) w p) := by
    have h1 : g₀ / 2 < gdet (entries (jetOf Y) w p) := (s3 hp).1
    calc (1 : ℝ) ^ 4 = 2 / g₀ * (g₀ / 2) := by field_simp
      _ ≤ K * gdet (entries (jetOf Y) w p) := mul_le_mul (by simp only [K]; linarith) h1.le (by positivity) (by linarith)
  have hw0 (p) (hp : p ∈ D) : 1 ≤ K * w 0 p := by
    rw [show w 0 p = articleAuxiliaryRadialOmegaAmbient (Y p) from w0 Y p]
    calc (1 : ℝ) = 2 / o₀ * (o₀ / 2) := by field_simp
      _ ≤ _ := mul_le_mul (by simp only [K]; linarith) (s3 hp).2.le (by positivity) (by linarith)
  rw [e1] at hww
  exact ⟨(bY.congr hD fun x _ => by simp [Y]), (dY.mono (by linarith)).congr hD fun x _ => by simp [Y, Y'], hdet, hw, hw0, hww, isJet_jetOf hD (sY'.of_le two), isJet_jetOf hD (bw.smooth.of_le two) 0, isJet_jetOf hD (sw'.of_le two) 0⟩

/-- **A chart that depends smoothly on parameters has a continuous operator.** The size `ρ` does not depend on `ε`. -/
theorem chart_continuity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {v₀ : V} {q₀ : ℝ × ℝ} (h : ContDiffAt ℝ 3 𝒳 (v₀, q₀))
    (imm : 0 < gdet (entries (jetOf fun q => 𝒳 (v₀, q)) 0 q₀)) (hΩ : ContDiffAt ℝ 3 articleAuxiliaryRadialOmegaAmbient (𝒳 (v₀, q₀))) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 v₀, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ ball q₀ ρ → ChartComparison α 1 ε D (fun q => 𝒳 (v₀, q)) fun q => 𝒳 (v, q) := by
  obtain ⟨C, N, hC, main⟩ := chart_perturbation
  obtain ⟨ρ, K, hρ, K1, close⟩ := charts_close h imm hΩ hα hα1
  have P0 : 0 < C * K ^ N := by positivity
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  have e1 : C * K ^ N * (min ε 1 / (C * K ^ N)) = min ε 1 := by field_simp
  filter_upwards [close (min ε 1 / (C * K ^ N)) (by positivity)] with v close D hD hDc hDb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := close D hD hDc hDb
  have run (M : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (hM : 0 ≤ M) (hu : ∀ m, HB D (hd α) M (u m)) := main α 1 K _ M D _ _ _ _ u hD hDc hα hα1 one_pos K1 (by positivity) (e1.trans_le (min_le_right _ _)) hM h1 h2 h3 h4 h5 h6 hu
  obtain ⟨-, a2, a3, -, -⟩ := run 0 (fun _ _ => 0) le_rfl fun _ => ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  refine ⟨h7, h9, a2, a3, fun M u hM hu => ?_⟩
  obtain ⟨-, -, -, a4, a5⟩ := run M u hM hu
  have le : C * K ^ N * (min ε 1 / (C * K ^ N)) * M ≤ ε * M := mul_le_mul_of_nonneg_right (e1.trans_le (min_le_left _ _)) hM
  exact ⟨a4.mono (hd_nonneg (Y := ℝ × ℝ) α) le, fun hj v₀ => HB1.mono' (a5 hj v₀) le⟩

/-- **The auxiliary conormal of a chart that depends smoothly on parameters is continuous.** -/
theorem chart_aux_continuity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {v₀ : V} {q₀ : ℝ × ℝ} (h : ContDiffAt ℝ 3 𝒳 (v₀, q₀))
    (imm : 0 < gdet (entries (jetOf fun q => 𝒳 (v₀, q)) 0 q₀)) (hΩ : ContDiffAt ℝ 3 articleAuxiliaryRadialOmegaAmbient (𝒳 (v₀, q₀))) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 v₀, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ ball q₀ ρ →
      AuxClose α 1 ε D (fun q => 𝒳 (v₀, q)) (fun q => 𝒳 (v, q)) (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (𝒳 (v₀, q))) (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (𝒳 (v, q))) := by
  obtain ⟨C, N, hC, main⟩ := chart_aux_perturbation
  obtain ⟨ρ, K, hρ, K1, close⟩ := charts_close h imm hΩ hα hα1
  have P0 : 0 < C * K ^ N := by positivity
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  have e1 : C * K ^ N * (min ε 1 / (C * K ^ N)) = min ε 1 := by field_simp
  filter_upwards [close (min ε 1 / (C * K ^ N)) (by positivity)] with v close D hD hDc hDb
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := close D hD hDc hDb
  have r := main α 1 K _ D _ _ _ _ hD hDc hα hα1 one_pos K1 (by positivity) (e1.trans_le (min_le_right _ _)) h1 h2 h3 h4 h5 h6 h8 h9
  exact fun t => ⟨(r t).1.mono' (e1.trans_le (min_le_left _ _)), (r t).2.mono' (e1.trans_le (min_le_left _ _))⟩

/-- The jets of a chart depend only on its values near the point. -/
theorem chartEntries_congr {Y Z : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (h : Y =ᶠ[𝓝 p] Z) :
    entries (jetOf Y) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)) p = entries (jetOf Z) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Z v)) p := by
  have jet {n : ℕ} {f g : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ} (e : f =ᶠ[𝓝 p] g) (k : Fin n) (j : Fin 6) : jetOf f k j p = jetOf g k j p := by
    fin_cases j <;> simp [jetOf, e.eq_of_nhds, e.fderiv_eq, e.fderiv.fderiv_eq]
  funext a
  rcases a with ⟨k, j⟩ | j
  · exact jet h k j.succ
  · exact jet (h.fun_comp fun X => scalarEmb (articleAuxiliaryRadialOmegaAmbient X)) 0 j

/-- The comparison depends only on the values of both charts on the open patch. -/
theorem ChartComparison.congr_both {α R e : ℝ} {D : Set (ℝ × ℝ)} {Y Y' Z Z' : ℝ × ℝ → ExteriorAmbient} (hD : IsOpen D) (h : ChartComparison α R e D Z Z') (eq : ∀ v ∈ D, Y v = Z v) (eq' : ∀ v ∈ D, Y' v = Z' v) :
    ChartComparison α R e D Y Y' := by
  have h' := h.congr hD eq'
  have je (p) (hp : p ∈ D) := chartEntries_congr (Filter.eventuallyEq_of_mem (hD.mem_nhds hp) eq)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h'
  refine ⟨a1, a2, a3, a4, fun M u hM hu => ?_⟩
  obtain ⟨b1, b2⟩ := a5 M u hM hu
  refine ⟨b1.congr fun p hp => ?_, fun hj v₀ => HB1.congr_on (b2 hj v₀) fun s hs => ?_⟩
  · rw [je p hp]
  · rw [je _ hs]

/-- `𝒳` represents the charts `Y p` near `p₀` and `q₀` on the set `S`: it is three times differentiable in the lifted parameter and the point, and an immersion in the point. -/
def IsLocalChart {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : Filter P) (L : P → V) (p₀ : P) (S : Set (ℝ × ℝ)) (Y : P → ℝ × ℝ → ExteriorAmbient) (q₀ : ℝ × ℝ) (𝒳 : V × ℝ × ℝ → ExteriorAmbient) : Prop :=
  ContDiffAt ℝ 3 𝒳 (L p₀, q₀) ∧ 0 < gdet (entries (jetOf fun q => 𝒳 (L p₀, q)) 0 q₀) ∧ ContDiffAt ℝ 3 articleAuxiliaryRadialOmegaAmbient (𝒳 (L p₀, q₀)) ∧
    ∀ᶠ y : P × ℝ × ℝ in l ×ˢ 𝓝[S] q₀, Y y.1 y.2 = 𝒳 (L y.1, y.2)

/-- **From a neighbourhood of a point to a compact set of points**, for any relation `Q ε D` of two charts that depends only on their values on the open set `D`. -/
theorem compact_of_local_charts {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {S K : Set (ℝ × ℝ)} {Y : P → ℝ × ℝ → ExteriorAmbient} (hl : pure p₀ ≤ l)
    (hL : Tendsto L l (𝓝 (L p₀))) (hK : IsCompact K) (loc : ∀ q₀ ∈ K, ∃ 𝒳, IsLocalChart l L p₀ S Y q₀ 𝒳) {Q : ℝ → Set (ℝ × ℝ) → (ℝ × ℝ → ExteriorAmbient) → (ℝ × ℝ → ExteriorAmbient) → Prop}
    (congr : ∀ {ε : ℝ} {D : Set (ℝ × ℝ)} {Y Y' Z Z' : ℝ × ℝ → ExteriorAmbient}, IsOpen D → Q ε D Z Z' → (∀ v ∈ D, Y v = Z v) → (∀ v ∈ D, Y' v = Z' v) → Q ε D Y Y')
    (loc' : ∀ {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {v₀ : V} {q₀ : ℝ × ℝ}, ContDiffAt ℝ 3 𝒳 (v₀, q₀) → 0 < gdet (entries (jetOf fun q => 𝒳 (v₀, q)) 0 q₀) →
      ContDiffAt ℝ 3 articleAuxiliaryRadialOmegaAmbient (𝒳 (v₀, q₀)) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 v₀, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ ball q₀ ρ →
        Q ε D (fun q => 𝒳 (v₀, q)) fun q => 𝒳 (v, q)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∀ q ∈ K, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ S → D ⊆ ball q ρ → Q ε D (Y p₀) (Y p) := by
  refine hK.induction_on (p := fun K => ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∀ q ∈ K, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ S → D ⊆ ball q ρ → Q ε D (Y p₀) (Y p)) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun ε _ => Eventually.of_forall fun p q hq => absurd hq (notMem_empty q)⟩
  · rintro s t hst ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, fun ε hε => (h ε hε).mono fun p hp q hq => hp q (hst hq)⟩
  · rintro s t ⟨ρ, hρ, h⟩ ⟨ρ', hρ', h'⟩
    refine ⟨min ρ ρ', lt_min hρ hρ', fun ε hε => ?_⟩
    filter_upwards [h ε hε, h' ε hε] with p h1 h2 q hq D a b c e
    rcases hq with hq | hq
    · exact h1 q hq D a b c (e.trans (ball_subset_ball (min_le_left _ _)))
    · exact h2 q hq D a b c (e.trans (ball_subset_ball (min_le_right _ _)))
  · intro q₀ hq₀
    obtain ⟨𝒳, s, imm, hΩ, eq⟩ := loc q₀ hq₀
    obtain ⟨ρ, hρ, main⟩ := loc' s imm hΩ
    obtain ⟨pa, ha, pb, hb, eq⟩ := Filter.eventually_prod_iff.mp eq
    obtain ⟨ρ', hρ', hb⟩ := Metric.mem_nhdsWithin_iff.mp hb
    refine ⟨ball q₀ (min ρ ρ' / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), min ρ ρ' / 2, by positivity, fun ε hε => ?_⟩
    have a0 : pa p₀ := hl ha
    filter_upwards [ha, hL.eventually (main ε hε)] with p h1 h2 q hq D a b c e
    have sub : D ⊆ ball q₀ (min ρ ρ') := fun x hx => by
      have k1 := mem_ball.mp (e hx)
      have k2 := mem_ball.mp hq
      exact mem_ball.mpr ((dist_triangle x q q₀).trans_lt (by linarith))
    have inb {x} (hx : x ∈ D) : pb x := hb ⟨ball_subset_ball (min_le_right _ _) (sub hx), c hx⟩
    exact congr a (h2 D a b (sub.trans (ball_subset_ball (min_le_left _ _)))) (fun x hx => eq a0 (inb hx)) fun x hx => eq h1 (inb hx)

/-- **Continuity over a compact set of points.** If the charts `Y p` are represented as above at every point of the compact set `K`, there is one size `ρ` such that on all convex open subsets of `S` in the discs of radius
`ρ` about the points of `K` the operators of `Y p` and `Y p₀` differ by at most `ε` for `p` near `p₀`. -/
theorem charts_continuity_compact {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {S K : Set (ℝ × ℝ)} {Y : P → ℝ × ℝ → ExteriorAmbient} (hl : pure p₀ ≤ l)
    (hL : Tendsto L l (𝓝 (L p₀))) (hK : IsCompact K) (loc : ∀ q₀ ∈ K, ∃ 𝒳, IsLocalChart l L p₀ S Y q₀ 𝒳) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∀ q ∈ K, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ S → D ⊆ ball q ρ → ChartComparison α 1 ε D (Y p₀) (Y p) :=
  compact_of_local_charts hl hL hK loc (fun hD h => ChartComparison.congr_both hD h) fun s i o => chart_continuity s i o hα hα1

/-- **Continuity of the auxiliary conormals over a compact set of points.** If the charts `Y p` are represented as above at every point of the compact set `K`, there is one size `ρ` such that on all convex open subsets of `S` in the discs of radius
`ρ` about the points of `K` the auxiliary conormals of `Y p` and `Y p₀` differ by at most `ε` for `p` near `p₀`. -/
theorem charts_aux_continuity_compact {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {S K : Set (ℝ × ℝ)} {Y : P → ℝ × ℝ → ExteriorAmbient} (hl : pure p₀ ≤ l)
    (hL : Tendsto L l (𝓝 (L p₀))) (hK : IsCompact K) (loc : ∀ q₀ ∈ K, ∃ 𝒳, IsLocalChart l L p₀ S Y q₀ 𝒳) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∀ q ∈ K, ∀ D : Set (ℝ × ℝ), IsOpen D → Convex ℝ D → D ⊆ S → D ⊆ ball q ρ →
      AuxClose α 1 ε D (Y p₀) (Y p) (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Y p₀ q)) (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Y p q)) :=
  compact_of_local_charts hl hL hK loc (Q := fun ε D Y Y' => AuxClose α 1 ε D Y Y' (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Y q)) (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Y' q)))
    (fun hD h e e' v₀ => ⟨(h v₀).1.congr_on fun t ht => by rw [chartEntries_congr (Filter.eventuallyEq_of_mem (hD.mem_nhds ht) e), chartEntries_congr (Filter.eventuallyEq_of_mem (hD.mem_nhds ht) e')],
      (h v₀).2.congr_on fun t ht => by rw [chartEntries_congr (Filter.eventuallyEq_of_mem (hD.mem_nhds ht) e), chartEntries_congr (Filter.eventuallyEq_of_mem (hD.mem_nhds ht) e')]⟩)
    fun s i o => chart_aux_continuity s i o hα hα1


end Steklov.Realization.Analytic
