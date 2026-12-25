module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Analytic.FullTube

@[expose] public section

/-! **prop:operator, the inverse tube maps of the centres, uniformly.** The chart maps used for the cuts give only the base point of a point near a centre. Here the whole inverse of the
tube map is given, with base point and height, with one radius and one bound for the derivatives of each order for all full centres with `λ(t) ≥ 12` and for all half centres with `(c, θ)`
in a compact set. These are the maps `G` of `tube_graph_height`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

/-- `G` is the inverse of the tube map `T` near the centre: `(G y).1` is the base point and `(G y).2` the height. -/
structure TubeInverse (half : Bool) (T G : V → V) (r₁ r₂ : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ G (tube half r₁)
  zero : G 0 = 0
  deriv : fderivWithin ℝ (fun y => (G y).1) (tube half r₁) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ
  edge : half = true → ∀ y ∈ tube half r₁, y.1.re = 0 → (G y).1.re = 0
  left : ∀ x ∈ tube half r₂, T x ∈ tube half r₁ ∧ G (T x) = x ∧ ‖T x‖ ≤ 2 * ‖x‖
  right : ∀ y ∈ tube half r₁, ‖G y‖ ≤ 2 * ‖y‖ ∧ T (G y) = y

theorem tube_upper {half : Bool} {r r₀ : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) {H : V → V} (sH : ContDiffOn ℝ ∞ H (tube half r₀)) (H0 : H 0 = 0)
    (small : ∀ x ∈ tube half r, ‖fderivWithin ℝ H (tube half r₀) x - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2) {x : V} (hx : x ∈ tube half r) : ‖H x‖ ≤ 2 * ‖x‖ := by
  have h := (tube_convex half r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun x => H x - x)
    (f' := fun x => fderivWithin ℝ H (tube half r₀) x - ContinuousLinearMap.id ℝ V)
    (fun z hz => (((sH.differentiableOn (by simp)) z (tube_mono half hrr hz)).hasFDerivWithinAt.mono (tube_mono half hrr)).sub (hasFDerivWithinAt_id z _)) small
    (zero_mem_tube half hr) hx
  simp only [H0, sub_zero] at h
  have h2 := norm_add_le (H x - x) x
  rw [sub_add_cancel] at h2
  linarith [norm_nonneg x]

/-- **The inverses of a family of tube maps**, on one tube and with bounds independent of the parameter. -/
theorem uniform_inverse {Q : Type} {half : Bool} {T : Q → V → V} {K : Set Q} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (facts : ∀ p ∈ K, ContDiffOn ℝ ∞ (T p) (tube half r₀) ∧ T p 0 = 0 ∧ fderivWithin ℝ (T p) (tube half r₀) 0 = ContinuousLinearMap.id ℝ V ∧
      (half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → (T p y).1.re = 0) ∧
      (half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → ∃ k : ℝ, fderivWithin ℝ (T p) (tube half r₀) y (1, 0) = k • ((1, 0) : V)))
    (within : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j (T p) (tube half r₀) y‖ ≤ M) :
    ∃ (r₁ r₂ : ℝ) (G : Q → V → V), 0 < r₁ ∧ 0 < r₂ ∧ (∀ p ∈ K, TubeInverse half (T p) (G p) r₁ r₂) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube half r₁, ‖iteratedFDerivWithin ℝ j (G p) (tube half r₁) y‖ ≤ M := by
  -- one radius on which the tube maps are close to the identity
  obtain ⟨M₂, hM₂, b₂⟩ := within 2
  let r := min (min r₀ 1) (1 / (2 * (M₂ + 1)))
  have hr : 0 < r := by positivity
  have rr : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have r1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have u₀ := tube_unique half r₀
  have small (p) (hp : p ∈ K) : ∀ x ∈ tube half r, ‖fderivWithin ℝ (T p) (tube half r₀) x - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2 := by
    intro x hx
    obtain ⟨f1, -, f3, -, -⟩ := facts p hp
    have hd : DifferentiableOn ℝ (fderivWithin ℝ (T p) (tube half r₀)) (tube half r₀) := (f1.fderivWithin u₀ (m := 1) (by simp)).differentiableOn (by simp)
    have h := (tube_convex half r₀).norm_image_sub_le_of_norm_fderivWithin_le hd (C := M₂) (fun y hy => by
      have h := b₂ p hp 2 le_rfl y hy
      rw [← norm_iteratedFDerivWithin_fderivWithin u₀ hy, norm_iteratedFDerivWithin_one _ (u₀ y hy)] at h
      exact h) (zero_mem_tube half hr₀) (tube_mono half rr hx)
    rw [f3, sub_zero] at h
    have nx := (mem_ball_zero_iff.mp hx.2).le.trans (min_le_right _ _)
    calc _ ≤ _ := h
      _ ≤ M₂ * (1 / (2 * (M₂ + 1))) := mul_le_mul_of_nonneg_left nx hM₂
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have inv (p : Q) : ∃ G : V → V, p ∈ K → ContDiffOn ℝ ∞ G (tube half (r / 4)) ∧ MapsTo G (tube half (r / 4)) (tube half r) ∧ (∀ y ∈ tube half (r / 4), T p (G y) = y) ∧
      G 0 = 0 ∧ (∀ x ∈ tube half (r / 8), T p x ∈ tube half (r / 4) ∧ G (T p x) = x) ∧
      (half = true → ∀ y ∈ tube half (r / 4), y.1.re = 0 → (G y).1.re = 0) ∧
      ∀ y ∈ tube half (r / 4), ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = fderivWithin ℝ (T p) (tube half r₀) (G y) ∧
        fderivWithin ℝ G (tube half (r / 4)) y = (L.symm : V →L[ℝ] V) := by
    by_cases hp : p ∈ K
    · obtain ⟨f1, f2, f3, f4, f5⟩ := facts p hp
      obtain ⟨G, hG⟩ := half_inverse_of_small hr rr f1 f2 (small p hp) f4
      exact ⟨G, fun _ => hG⟩
    · exact ⟨id, fun h => absurd h hp⟩
  choose G hG using inv
  refine ⟨r / 4, r / 8, G, by positivity, by positivity, fun p hp => ?_, fun n => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG p hp
    obtain ⟨f1, f2, f3, -, f5⟩ := facts p hp
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := chart_of_inverse (by positivity : 0 < r / 4) f3 f5 g1 (fun y hy => tube_mono half rr (g2 hy)) g3 g4 g5 g6 g7
    exact ⟨g1, g4, a3, g6, fun x hx => ⟨(g5 x hx).1, (g5 x hx).2, tube_upper hr rr f1 f2 (small p hp) (tube_mono half (by linarith) hx)⟩, fun y hy => ⟨by
      have h := tube_lower hr rr f1 f2 (small p hp) (g2 hy)
      rwa [g3 y hy] at h, g3 y hy⟩⟩
  · obtain ⟨M, hM, bM⟩ := within (n + 1)
    obtain ⟨B, hB, main⟩ := inverse_bound n hM
    refine ⟨B, by linarith, fun p hp j hj y hy => ?_⟩
    obtain ⟨g1, g2, -, -, -, -, g7⟩ := hG p hp
    exact main half r r₀ (r / 4) _ (G p) rr r1 (facts p hp).1 (bM p hp) (small p hp) g1 g2 g7 j hj y hy

/-- **The inverse tube maps at the half centres**, uniformly for `(c, θ)` in a compact subset of `(0, 1) × ℝ`. -/
theorem half_tube_inverse {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK1 : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1) :
    ∃ (r₁ r₂ : ℝ) (G : ℝ × ℝ → V → V), 0 < r₁ ∧ 0 < r₂ ∧ (∀ p ∈ K, TubeInverse true (halfTube p.1 p.2) (G p) r₁ r₂) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube true r₁, ‖iteratedFDerivWithin ℝ j (G p) (tube true r₁) y‖ ≤ M := by
  obtain ⟨η, U, β, O, hη, oU, sβ, β0, flow, oO, cO, sO, gO⟩ := half_tube_joint
  obtain ⟨r₀, hr₀, mO, bd⟩ := uniform_slices oO sO hK fun p hp => cO p.1 p.2 (hK1 p hp).1 (hK1 p hp).2
  have facts (p) (hp : p ∈ K) := half_tube_on (hK1 p hp).1 (hK1 p hp).2 p.2 hη oU sβ β0 flow hr₀ fun y hy => gO _ (mO p hp y hy)
  have within (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ j ≤ n, ∀ y ∈ tube true r₀, ‖iteratedFDerivWithin ℝ j (halfTube p.1 p.2) (tube true r₀) y‖ ≤ M := by
    obtain ⟨M, hM, h⟩ := bd n
    refine ⟨M, hM, fun p hp j hj y hy => ?_⟩
    obtain ⟨h1, h2⟩ := h j hj p hp y hy.2
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (tube_unique true r₀) (h1.of_le (by exact_mod_cast le_top)) hy]
    exact h2
  exact uniform_inverse (half := true) (T := fun p : ℝ × ℝ => halfTube p.1 p.2) (K := K) hr₀
    (fun p hp => by obtain ⟨f1, f2, f3, f4, f5⟩ := facts p hp; exact ⟨f1, f2, f3, fun _ => f4, fun _ => f5⟩) within

/-- The inverse of the rescaled model of the tube map at a full centre. -/
theorem fullModel_inverse : ∃ (r₁ r₂ : ℝ) (G : ℝ × ℝ → V → V), 0 < r₁ ∧ 0 < r₂ ∧ (∀ p ∈ unitPair, TubeInverse false (fullModel p) (G p) r₁ r₂) ∧
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ unitPair, ∀ j ≤ n, ∀ y ∈ tube false r₁, ‖iteratedFDerivWithin ℝ j (G p) (tube false r₁) y‖ ≤ M := by
  let O : Set ((ℝ × ℝ) × V) := {z | shiftCosh z.1.1 z.2.1.re ≠ 0}
  have oO : IsOpen O := by
    refine isOpen_ne_fun ?_ continuous_const
    have h : Continuous fun z : (ℝ × ℝ) × V => z.2.1.re := Complex.continuous_re.comp (continuous_fst.comp continuous_snd)
    exact (Real.continuous_cosh.comp h).add (continuous_fst.fst.mul (Real.continuous_sinh.comp h))
  obtain ⟨r₀, hr₀, mO, bd⟩ := uniform_slices oO (F := fun z : (ℝ × ℝ) × V => fullModel z.1 z.2) (fun z hz => (fullModel_joint hz).contDiffWithinAt) unitPair_compact
    fun q _ => by change shiftCosh q.1 (0 : V).1.re ≠ 0; simp [shiftCosh]
  have sm (p) (hp : p ∈ unitPair) (y : V) (hy : y ∈ ball (0 : V) r₀) : ContDiffAt ℝ ∞ (fullModel p) y := ((bd 0).choose_spec.2 0 le_rfl p hp y hy).1
  exact uniform_inverse (half := false) (T := fullModel) (K := unitPair) hr₀
    (fun p hp => ⟨fun y hy => (sm p hp y hy.2).contDiffWithinAt, fullModel_zero p, by
      rw [((sm p hp 0 (mem_ball_self hr₀)).differentiableAt (by simp)).fderivWithin (tube_unique false r₀ 0 (zero_mem_tube false hr₀))]
      exact fullModel_deriv hp, fun h => absurd h (by simp), fun h => absurd h (by simp)⟩)
    (fun n => by
      obtain ⟨M, hM, h⟩ := bd n
      refine ⟨M, hM, fun p hp j hj y hy => ?_⟩
      obtain ⟨g1, g2⟩ := h j hj p hp y hy.2
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (tube_unique false r₀) ((sm p hp y hy.2).of_le (by exact_mod_cast le_top)) hy]
      exact g2)

/-- **The inverse tube maps at the full centres**, uniformly in `c`, the angle and the height, for `λ(t) ≥ 12`. -/
theorem full_tube_inverse : ∃ (r₁ r₂ : ℝ) (M : ℕ → ℝ), 0 < r₁ ∧ 0 < r₂ ∧ (∀ n, 0 ≤ M n) ∧ ∀ (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ), 12 ≤ annulusRadius c t →
    ∃ G : V → V, TubeInverse false (fullTube hc hc1 t θ) G r₁ r₂ ∧ ∀ n, ∀ j ≤ n, ∀ y ∈ tube false r₁, ‖iteratedFDerivWithin ℝ j G (tube false r₁) y‖ ≤ M n := by
  obtain ⟨r₁, r₂, G, h1, h2, h3, h4⟩ := fullModel_inverse
  choose M hM bM using h4
  let r := min r₁ (1 / 4)
  have hr : 0 < r := lt_min h1 (by norm_num)
  have r4 : r ≤ 1 / 4 := min_le_right _ _
  refine ⟨r, min (min r₂ (1 / 4)) (r / 2), fun n => M (n + 1), hr, by positivity, fun n => hM _, fun c hc hc1 t θ h12 => ?_⟩
  let l := annulusRadius c t
  have l0 : 0 < l := by linarith
  have li : 0 < l⁻¹ := inv_pos.mpr l0
  have l1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let q : ℝ × ℝ := (Real.tanh t, (Real.cosh t)⁻¹)
  have hq : q ∈ unitPair := hyperbolic_unitPair t
  obtain ⟨a1, a2, a3, -, a4, a5⟩ := h3 q hq
  rw [tube_false] at a1 a3 a4 a5
  have shrink {ρ : ℝ} {y : V} (hy : y ∈ ball (0 : V) ρ) : l⁻¹ • y ∈ ball (0 : V) ρ := by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg li.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) l1).trans_lt hy
  have sub : ball (0 : V) r ⊆ ball 0 r₁ := ball_subset_ball (min_le_left _ _)
  have model {x : V} (hx : ‖x‖ ≤ 1 / 2) : fullTube hc hc1 t θ x = l • fullModel q (l⁻¹ • x) :=
    fullTube_model hc hc1 t θ (far_radius t h12 ((Complex.abs_re_le_norm _).trans ((norm_fst_le x).trans hx))) ((norm_snd_le x).trans hx)
  let G' : V → V := fun y => l • G q (l⁻¹ • y)
  have sP (y) (hy : y ∈ ball (0 : V) r₁) : ContDiffAt ℝ ∞ (G q) y := a1.contDiffAt (isOpen_ball.mem_nhds hy)
  have sd (y) (hy : y ∈ ball (0 : V) r) : ContDiffAt ℝ ∞ (fun y => G q (l⁻¹ • y)) y :=
    ContDiffAt.comp y (g := G q) (f := fun y : V => l⁻¹ • y) (sP _ (shrink (sub hy))) (contDiffAt_id.const_smul _)
  have bd (n j : ℕ) (hj : j ≤ n) (y) (hy : y ∈ ball (0 : V) r₁) : ‖iteratedFDeriv ℝ j (G q) y‖ ≤ M n := by
    have h := bM n q hq j hj y (by rw [tube_false]; exact hy)
    rwa [tube_false, iteratedFDerivWithin_of_isOpen j isOpen_ball hy] at h
  have z0 : (0 : V) ∈ ball (0 : V) r := mem_ball_self hr
  have sG' : ContDiffOn ℝ ∞ G' (ball 0 r) := fun y hy => ((sd y hy).const_smul l).contDiffWithinAt
  have dG' : fderiv ℝ (fun y => (G' y).1) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ := by
    rw [fderivWithin_of_isOpen isOpen_ball (sub z0)] at a3
    have d1 : HasFDerivAt (fun y => (G q y).1) (ContinuousLinearMap.fst ℝ ℂ ℝ) (l⁻¹ • (0 : V)) := by
      rw [smul_zero, ← a3]; exact ((sP 0 (sub z0)).fst.differentiableAt (by simp)).hasFDerivAt
    have d2 := (HasFDerivAt.comp (0 : V) (g := fun y => (G q y).1) (f := fun y : V => l⁻¹ • y) d1 ((hasFDerivAt_id (0 : V)).const_smul l⁻¹)).const_smul l
    have d3 : HasFDerivAt (fun y => (G' y).1) _ 0 := d2
    rw [d3.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    change l • (l⁻¹ • v).1 = v.1
    rw [Prod.smul_fst, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
  have nG' (y) (hy : y ∈ ball (0 : V) r) : ‖G' y‖ ≤ 2 * ‖y‖ := by
    have s1 := (a5 (l⁻¹ • y) (shrink (sub hy))).1
    rw [norm_smul, Real.norm_of_nonneg li.le] at s1
    calc ‖G' y‖ = l * ‖G q (l⁻¹ • y)‖ := by simp only [G']; rw [norm_smul, Real.norm_of_nonneg l0.le]
      _ ≤ l * (2 * (l⁻¹ * ‖y‖)) := mul_le_mul_of_nonneg_left s1 l0.le
      _ = _ := by field_simp
  have key : TubeInverse false (fullTube hc hc1 t θ) G' r (min (min r₂ (1 / 4)) (r / 2)) := by
    refine ⟨by rw [tube_false]; exact sG', by simp [G', a2], ?_, fun h => absurd h (by simp), fun x hx => ?_, fun y hy => ?_⟩
    · rw [tube_false, fderivWithin_of_isOpen isOpen_ball z0]; exact dG'
    · rw [tube_false] at hx ⊢
      obtain ⟨x1, x3⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hx)
      obtain ⟨x1, x2⟩ := lt_min_iff.mp x1
      obtain ⟨b1, b2, b3⟩ := a4 _ (shrink (mem_ball_zero_iff.mpr x1))
      have n1 : ‖fullTube hc hc1 t θ x‖ ≤ 2 * ‖x‖ := by
        rw [model (by linarith), norm_smul, Real.norm_of_nonneg l0.le]
        rw [norm_smul, Real.norm_of_nonneg li.le] at b3
        calc _ ≤ l * (2 * (l⁻¹ * ‖x‖)) := mul_le_mul_of_nonneg_left b3 l0.le
          _ = _ := by field_simp
      refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_, n1⟩
      rw [model (by linarith)]
      change l • G q (l⁻¹ • (l • fullModel q (l⁻¹ • x))) = x
      rw [smul_smul, inv_mul_cancel₀ l0.ne', one_smul, b2, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
    · rw [tube_false] at hy
      have n1 := nG' y hy
      have hy' := mem_ball_zero_iff.mp hy
      refine ⟨n1, ?_⟩
      rw [model (by linarith)]
      change l • fullModel q (l⁻¹ • (l • G q (l⁻¹ • y))) = y
      rw [smul_smul, inv_mul_cancel₀ l0.ne', one_smul, (a5 _ (shrink (sub hy))).2, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
  refine ⟨G', key, fun n j hj y hy => ?_⟩
  rw [tube_false] at hy ⊢
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hy]
  have yb := shrink (sub hy)
  have hy1 : ‖y‖ ≤ 1 := by linarith [mem_ball_zero_iff.mp hy]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    have h := (convex_ball (0 : V) r₁).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G q) (C := M (n + 1)) (fun x hx => (sP x hx).differentiableAt (by simp))
      (fun x hx => by have h := bd (n + 1) 1 (by omega) x hx; rwa [norm_iteratedFDeriv_one] at h) (mem_ball_self h1) yb
    rw [a2, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg li.le] at h
    change ‖l • G q (l⁻¹ • y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg l0.le]
    calc _ ≤ l * (M (n + 1) * (l⁻¹ * ‖y‖)) := mul_le_mul_of_nonneg_left h l0.le
      _ = M (n + 1) * ‖y‖ := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (hM _) hy1
  · have e : iteratedFDeriv ℝ j G' y = l • iteratedFDeriv ℝ j (fun y => G q (l⁻¹ • y)) y :=
      iteratedFDeriv_const_smul_apply (a := l) ((sd y hy).of_le (by exact_mod_cast le_top))
    rw [e, norm_smul, Real.norm_of_nonneg l0.le]
    have h := Jets.dilate_jet_apply (G q) y li j
    have hp : l * l⁻¹ ^ j ≤ 1 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ l0.ne', one_mul]
      exact pow_le_one₀ li.le l1
    calc _ ≤ l * (l⁻¹ ^ j * ‖iteratedFDeriv ℝ j (G q) (l⁻¹ • y)‖) := mul_le_mul_of_nonneg_left h l0.le
      _ = l * l⁻¹ ^ j * ‖iteratedFDeriv ℝ j (G q) (l⁻¹ • y)‖ := by ring
      _ ≤ 1 * M (n + 1) := mul_le_mul hp (bd (n + 1) j (by omega) _ yb) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _


end Steklov.Realization.Analytic.Collar
