module

public import SteklovLean.Realization.Analytic.BrokenNeckOperator
public import SteklovLean.Realization.Analytic.NeckData

@[expose] public section

/-! **prop:operator, the operator of an actual neck on the fixed broken space.** The values of `𝔯² Ω J Ω⁻¹ u` are defined on the open neck and satisfy uniform Hölder bounds on
unit patches. They extend uniquely to the closed neck, including the ends and the Neumann edges. This gives a bounded operator from the height space of def:broken to its source
space, and it differs from `ℒ_cat` by `C √τ` in operator norm. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeTail Holder Neck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_d6f8dac7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section Extension
variable {X : Type*} [MetricSpace X] {E : Set X}

/-- A function on a dense set with a bound and a Hölder bound at distances below `1/2` is the restriction of an element of the Hölder space. -/
theorem exists_source_extension (hE : Dense E) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {f : X → ℝ} {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ x ∈ E, |f x| ≤ B)
    (h1 : ∀ x ∈ E, ∀ y ∈ E, dist x y < 1 / 2 → |f x - f y| ≤ B * dist x y ^ (α : ℝ)) :
    ∃ g : Source X α, (∀ x ∈ E, values g x = f x) ∧ ‖g‖ ≤ 4 * B := by
  have hα' : (0 : ℝ) < α := hα
  have h2 : ∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ 4 * B * dist x y ^ (α : ℝ) := by
    intro x hx y hy
    have d0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rcases lt_or_ge (dist x y) (1 / 2) with h | h
    · exact (h1 x hx y hy h).trans (by nlinarith [mul_nonneg hB d0])
    · have e : (1 / 2 : ℝ) ≤ dist x y ^ (α : ℝ) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) h hα'.le
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ 4 * B * (1 / 2) := by linarith [h0 x hx, h0 y hy]
        _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)
  let F : E → ℝ := fun x => f x
  have uc : UniformContinuous F := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
    have hl : Tendsto (fun r : ℝ => 4 * B * r ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hα'.le)).tendsto.const_mul (4 * B)
      rwa [Real.zero_rpow hα'.ne', mul_zero] at this
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hl.eventually (gt_mem_nhds hε))
    refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
    rw [Real.dist_eq]
    refine (h2 x x.2 y y.2).trans_lt (h ?_)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hxy
  let G := hE.extend F
  have cG : Continuous G := (hE.uniformContinuous_extend uc).continuous
  have eG (x) (hx : x ∈ E) : G x = f x := hE.extend_eq uc.continuous ⟨x, hx⟩
  have b0 (x : X) : |G x| ≤ B := by
    refine hE.induction (P := fun x => |G x| ≤ B) (fun x hx => by rw [eG x hx]; exact h0 x hx) (isClosed_le cG.abs continuous_const) x
  have b1 (x y : X) : |G x - G y| ≤ 4 * B * dist x y ^ (α : ℝ) := by
    have cl : IsClosed {p : X × X | |G p.1 - G p.2| ≤ 4 * B * dist p.1 p.2 ^ (α : ℝ)} :=
      isClosed_le ((cG.comp continuous_fst).sub (cG.comp continuous_snd)).abs (continuous_const.mul (continuous_dist.rpow_const fun _ => Or.inr hα'.le))
    exact (hE.prod hE).induction (P := fun p : X × X => |G p.1 - G p.2| ≤ 4 * B * dist p.1 p.2 ^ (α : ℝ))
      (fun p hp => by rw [eG _ hp.1, eG _ hp.2]; exact h2 _ hp.1 _ hp.2) cl (x, y)
  let g := BoundedContinuousFunction.ofNormedAddCommGroup G cG B b0
  refine ⟨ofBounded g (4 * B) b1, eG, ?_⟩
  rw [norm_source_eq]
  refine max_le ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => (b0 x).trans (by linarith)) ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_)
  have hd : 0 < dist p.1.1 p.1.2 ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr p.2) _
  rw [quotient_eq, Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact b1 _ _

theorem source_eq_of_dense (hE : Dense E) {α : ℝ≥0} {f g : Source X α} (h : ∀ x ∈ E, values f x = values g x) : f = g :=
  source_ext fun x => congrFun (Continuous.ext_on hE (values f).continuous (values g).continuous h) x

/-- **Operators given on a dense set.** A family of functions on a dense set, linear in the height, with uniform bounds and Hölder bounds at distances below `1/2`, is given by
exactly one bounded operator into the Hölder space of the whole set. -/
theorem exists_source_operator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hE : Dense E) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (F : V → X → ℝ)
    (ad : ∀ u v, ∀ x ∈ E, F (u + v) x = F u x + F v x) (sm : ∀ (c : ℝ) u, ∀ x ∈ E, F (c • u) x = c * F u x) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ u, ∀ x ∈ E, |F u x| ≤ B * ‖u‖)
    (h1 : ∀ u, ∀ x ∈ E, ∀ y ∈ E, dist x y < 1 / 2 → |F u x - F u y| ≤ B * ‖u‖ * dist x y ^ (α : ℝ)) :
    ∃ T : V →L[ℝ] Source X α, (∀ u, ∀ x ∈ E, values (T u) x = F u x) ∧ ‖T‖ ≤ 4 * B := by
  choose g g1 g2 using fun u => exists_source_extension hE hα hα1 (mul_nonneg hB (norm_nonneg u)) (h0 u) (h1 u)
  let T : V →ₗ[ℝ] Source X α := {
    toFun := g
    map_add' := fun u v => source_eq_of_dense hE fun x hx => by
      change values (g (u + v)) x = values (g u) x + values (g v) x
      rw [g1 _ x hx, g1 _ x hx, g1 _ x hx, ad u v x hx]
    map_smul' := fun c u => source_eq_of_dense hE fun x hx => by
      change values (g (c • u)) x = c * values (g u) x
      rw [g1 _ x hx, g1 _ x hx, sm c u x hx] }
  have bT (u : V) : ‖T u‖ ≤ 4 * B * ‖u‖ := by rw [mul_assoc]; exact g2 u
  exact ⟨T.mkContinuous _ bT, g1, T.mkContinuous_norm_le (by positivity) bT⟩
end Extension

/-- `Y` is `2π`-periodic in `φ`. -/
theorem jetOf_periodic {ι : Type*} [Fintype ι] {f : ℝ × ℝ → EuclideanSpace ℝ ι} {T : ℝ} (h : ∀ x : ℝ × ℝ, f (x + (0, T)) = f x) (k : ι) (j : Fin 6) (x : ℝ × ℝ) :
    jetOf f k j (x + (0, T)) = jetOf f k j x := by
  have e1 (x) : fderiv ℝ f (x + (0, T)) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right]; congr 1; funext y; exact h y
  have e2 (x) : fderiv ℝ (fderiv ℝ f) (x + (0, T)) = fderiv ℝ (fderiv ℝ f) x := by
    rw [← fderiv_comp_add_right]; congr 1; funext y; exact e1 y
  fin_cases j <;> simp [jetOf, h, e1, e2]

theorem neckPiece_periodic (χ ψ : ℝ → ℝ) (S a k b c : ℝ) (B : ℝ × ℝ → ℝ) (I : ℝ → ℂ → ℝ) (x : ℝ × ℝ) :
    neckPiece false χ ψ S a k b c B I (x + (0, 2 * Real.pi)) = neckPiece false χ ψ S a k b c B I x := by
  have e1 : (x + (0, 2 * Real.pi)).1 = x.1 := add_zero x.1
  have e2 : (x + (0, 2 * Real.pi)).2 = x.2 + 2 * Real.pi := rfl
  have a1 : ((x.2 + 2 * Real.pi : ℝ) : Real.Angle) = (x.2 : Real.Angle) := by simp
  have r (y η : ℝ × ℝ) (hη : η.2 = 0) (u : ℂ → ℝ) : ringSurface false a u (y + (0, 2 * Real.pi) + η) = ringSurface false a u (y + η) := by
    have : ringC a (y + (0, 2 * Real.pi) + η) = ringC a (y + η) := by simp [ringC, hη, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [ringSurface, this]
  have s : endShift false χ ψ S a k b c (x + (0, 2 * Real.pi)) = endShift false χ ψ S a k b c x := by
    simp only [endShift, neckTurn, neckRadius, rawRadius, Bool.false_eq_true, ite_false, forceHeight, forceAngle, e1, e2, a1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp only [neckPiece, e1, s, r x (endShift false χ ψ S a k b c x) rfl]
  congr 1
  simp only [forcedBridge, rawPoint, Bool.false_eq_true, ite_false, forceVector, articleBridgeNormal, Real.Angle.cos_coe, Real.Angle.sin_coe, forceHeight, forceAngle, e1, e2, a1, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The functions of a height on the closed cylinder, read in the coordinates `(σ, φ)`. -/
def heightJet {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (m : Fin 6) (q : ℝ × ℝ) : ℝ :=
  values (neckC2CoordinateLinear S α m U.val) (projIcc (-S) S (by linarith) q.1, (q.2 : AddCircle (2 * Real.pi)))

theorem heightJet_HB {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (m : Fin 6) (D : Set (ℝ × ℝ)) : HB D (hd α) ‖U‖ (heightJet hS U m) := by
  have hn : ‖neckC2CoordinateLinear S α m U.val‖ ≤ ‖U‖ := norm_neckC2CoordinateLinear_le S α m U.val
  refine ⟨fun q _ => (abs_values_le_norm _ _).trans hn, fun p _ q _ => (values_holder_bound _ _ _).trans ?_⟩
  refine mul_le_mul hn (Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg) (Real.rpow_nonneg dist_nonneg _) (norm_nonneg _)
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le_max ?_ ?_
  · have h := (LipschitzWith.projIcc (show -S ≤ S by linarith)).dist_le_mul p.1 q.1
    simpa using h
  · rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm

theorem heightJet_add {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U V : NeckC2HolderJet hS α) : heightJet hS (U + V) = fun m q => heightJet hS U m q + heightJet hS V m q := by
  funext m q
  have h : neckC2CoordinateLinear S α m (U + V).val = neckC2CoordinateLinear S α m U.val + neckC2CoordinateLinear S α m V.val := map_add _ _ _
  unfold heightJet
  rw [h]
  rfl

theorem heightJet_smul {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (c : ℝ) (U : NeckC2HolderJet hS α) : heightJet hS (c • U) = fun m q => c * heightJet hS U m q := by
  funext m q
  have h : neckC2CoordinateLinear S α m (c • U).val = c • neckC2CoordinateLinear S α m U.val := map_smul _ _ _
  unfold heightJet
  rw [h]
  rfl

/-- The operator of the reference neck minus that of the actual one, applied to the functions `u`. -/
def neckDefect (Y : ℝ × ℝ → ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ) (a : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  catOperator q.1 (fun m => u m q) - (a * Real.cosh q.1) ^ 2 * conjJacobi (entries (jetOf Y) w q) fun m => u m q

theorem neckDefect_add (Y : ℝ × ℝ → ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ) (a : ℝ) (u v : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    neckDefect Y w a (fun m q => u m q + v m q) q = neckDefect Y w a u q + neckDefect Y w a v q := by
  simp only [neckDefect, conjJacobi_eq, catOperator, mul_add, Finset.sum_add_distrib]; ring

theorem neckDefect_smul (Y : ℝ × ℝ → ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ) (a c : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    neckDefect Y w a (fun m q => c * u m q) q = c * neckDefect Y w a u q := by
  simp only [neckDefect, conjJacobi_eq, catOperator, Fin.sum_univ_six]; ring

/-- The placed conformal factor along the neck. -/
abbrev neckFactor (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) : Fin 6 → ℝ × ℝ → ℝ :=
  scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (P + Q (Y q))

theorem neckDefect_bounds {half : Bool} {χ ψ : ℝ → ℝ} {S a k b c α ρ C : ℝ} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison half χ ψ S a k b c α ρ C B I)
    (hC : 0 ≤ C) (ha : 0 < a) (hcut : a * Real.cosh S = 5 / 2 * ρ) (hρ : 0 ≤ ρ) {P : ExteriorAmbient} {Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    (hP : 1 ≤ ‖P + Q (bridgeCentre half)‖) {N : ℝ} (hN : 0 ≤ N) {u : Fin 6 → ℝ × ℝ → ℝ} (hu : ∀ m, HB univ (hd α) N (u m)) {x : ℝ × ℝ} (hx : |x.1| < S) (hx2 : |x.2| ≤ 4)
    (hxh : half = true → |x.2| < Real.pi / 2) :
    let Y := neckPiece half χ ψ S a k b c B I
    |neckDefect Y (neckFactor P Q Y) a u x| ≤ 5 / 2 * C * ρ * N ∧ ∀ y : ℝ × ℝ, |y.1| < S → (half = true → |y.2| < Real.pi / 2) → dist x y < 1 / 2 →
      |neckDefect Y (neckFactor P Q Y) a u x - neckDefect Y (neckFactor P Q Y) a u y| ≤ 5 / 2 * C * ρ * N * dist x y ^ α := by
  intro Y
  let D : Set (ℝ × ℝ) := ball x 1 ∩ {q | |q.1| < S ∧ (half = true → |q.2| < Real.pi / 2)}
  have c1 : Convex ℝ {q : ℝ × ℝ | |q.1| < S} := by
    have : {q : ℝ × ℝ | |q.1| < S} = (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioo (-S) S := by ext q; simp [abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have c2 : Convex ℝ {q : ℝ × ℝ | |q.2| < Real.pi / 2} := by
    have : {q : ℝ × ℝ | |q.2| < Real.pi / 2} = (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by ext q; simp [abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have o1 : IsOpen {q : ℝ × ℝ | |q.1| < S} := isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => |q.1|) continuous_const
  have o2 : IsOpen {q : ℝ × ℝ | |q.2| < Real.pi / 2} := isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => |q.2|) continuous_const
  have oc : IsOpen {q : ℝ × ℝ | |q.1| < S ∧ (half = true → |q.2| < Real.pi / 2)} ∧ Convex ℝ {q : ℝ × ℝ | |q.1| < S ∧ (half = true → |q.2| < Real.pi / 2)} := by
    cases half
    · simp only [Bool.false_eq_true, false_implies, and_true]; exact ⟨o1, c1⟩
    · simp only [true_implies]; exact ⟨o1.inter o2, c1.inter c2⟩
  have hxρ : a * Real.cosh x.1 ≤ 5 / 2 * ρ := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (hx.le.trans (le_abs_self S))) ha.le
  obtain ⟨-, -, -, m, -⟩ := h x D hx2 (isOpen_ball.inter oc.1) ((convex_ball x 1).inter oc.2) inter_subset_left (hxρ.trans (by linarith)) (fun q hq => ⟨by linarith [hq.2.1], hq.2.2⟩) N u hN
    (fun m => (hu m).subset (subset_univ D)) P Q hP
  have m := m.mono (hd_nonneg α) (show _ ≤ 5 / 2 * C * ρ * N by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxρ hC) hN
    linarith)
  have xD : x ∈ D := ⟨mem_ball_self one_pos, hx, hxh⟩
  exact ⟨m.bound x xD, fun y hy hyh hxy => m.incr x xD y ⟨by rw [mem_ball, dist_comm]; linarith, hy, hyh⟩⟩

theorem dense_interior {L : ℝ} (hL : 0 < L) : Dense {x : Icc (-L) L | |x.1| < L} := by
  rw [Subtype.dense_iff]
  have e : ((↑) '' {x : Icc (-L) L | |x.1| < L} : Set ℝ) = Ioo (-L) L := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact abs_lt.mp hx
    · exact fun h => ⟨⟨y, h.1.le, h.2.le⟩, abs_lt.mpr h, rfl⟩
  rw [e, closure_Ioo (by linarith)]

theorem neckPotential_eq (σ : ℝ) : neckPotential σ = 1 / Real.cosh σ ^ 2 := by
  have hc := (Real.cosh_pos σ).ne'
  simp only [neckPotential, zeroField, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith [Real.cosh_sq σ]

/-- A linear expression `Φ` in the functions of a height, with uniform bounds on the open strip and `2π`-periodic, defines a bounded operator on the closed cylinder. -/
theorem full_extension {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (Φ : (Fin 6 → ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (ad : ∀ u v q, Φ (fun m q => u m q + v m q) q = Φ u q + Φ v q) (sm : ∀ (c : ℝ) u q, Φ (fun m q => c * u m q) q = c * Φ u q)
    (per : ∀ (U : NeckC2HolderJet hS.le α) (σ φ : ℝ), Φ (heightJet hS.le U) (σ, φ + 2 * Real.pi) = Φ (heightJet hS.le U) (σ, φ)) {M : ℝ} (hM : 0 ≤ M)
    (bd : ∀ (N : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ), 0 ≤ N → (∀ m, HB univ (hd α) N (u m)) → ∀ x : ℝ × ℝ, |x.1| < S → |x.2| ≤ 4 →
      |Φ u x| ≤ M * N ∧ ∀ y : ℝ × ℝ, |y.1| < S → dist x y < 1 / 2 → |Φ u x - Φ u y| ≤ M * N * dist x y ^ (α : ℝ)) :
    ∃ T : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α,
      (∀ U, ∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values (T U) (p, (φ : AddCircle (2 * Real.pi))) = Φ (heightJet hS.le U) (p.1, φ)) ∧ ‖T‖ ≤ 4 * M := by
  have per' (U : NeckC2HolderJet hS.le α) (σ : ℝ) : Function.Periodic (fun φ => Φ (heightJet hS.le U) (σ, φ)) (2 * Real.pi) := per U σ
  let F : NeckC2HolderJet hS.le α → AngularCylinder S → ℝ := fun U p => (per' U p.1).lift p.2
  have eF (U) (p : Icc (-S) S) (φ : ℝ) : F U (p, (φ : AddCircle (2 * Real.pi))) = Φ (heightJet hS.le U) (p.1, φ) := (per' U p.1).lift_coe φ
  let E : Set (AngularCylinder S) := {x : Icc (-S) S | |x.1| < S} ×ˢ univ
  have dE : Dense E := (dense_interior hS).prod dense_univ
  have rep (θ : AddCircle (2 * Real.pi)) : ∃ φ : ℝ, (φ : AddCircle (2 * Real.pi)) = θ ∧ |φ| = ‖θ‖ ∧ |φ| ≤ 4 := by
    induction θ using QuotientAddGroup.induction_on with | H z =>
    have n := AddCircle.norm_eq (2 * Real.pi) (x := z)
    refine ⟨z - round ((2 * Real.pi)⁻¹ * z) * (2 * Real.pi), ?_, n.symm, ?_⟩
    · have : ((round ((2 * Real.pi)⁻¹ * z) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
        rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      rw [AddCircle.coe_sub, this, sub_zero]
    · rw [← n]
      refine (AddCircle.norm_le_half_period (2 * Real.pi) (by positivity)).trans ?_
      rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_d2]
  obtain ⟨T, T1, T2⟩ := exists_source_operator dE hα hα1 F
    (fun U V x _ => by
      obtain ⟨p, θ⟩ := x
      obtain ⟨φ, rfl, -⟩ := rep θ
      rw [eF, eF, eF, heightJet_add, ad])
    (fun r U x _ => by
      obtain ⟨p, θ⟩ := x
      obtain ⟨φ, rfl, -⟩ := rep θ
      rw [eF, eF, heightJet_smul, sm]) hM
    (fun U x hx => by
      obtain ⟨p, θ⟩ := x
      obtain ⟨φ, rfl, -, hφ⟩ := rep θ
      rw [eF]
      exact (bd _ _ (norm_nonneg U) (fun m => heightJet_HB hS.le U m univ) (p.1, φ) hx.1 hφ).1)
    (fun U x hx y hy hxy => by
      obtain ⟨p, θ⟩ := x
      obtain ⟨q, θ'⟩ := y
      obtain ⟨φ, rfl, -, hφ⟩ := rep θ
      obtain ⟨δ, hδ, nδ, -⟩ := rep (θ' - φ)
      have e' : θ' = ((φ + δ : ℝ) : AddCircle (2 * Real.pi)) := by rw [AddCircle.coe_add, hδ]; abel
      have ed : dist ((p.1, φ) : ℝ × ℝ) (q.1, φ + δ) = dist (p, (φ : AddCircle (2 * Real.pi))) (q, θ') := by
        rw [Prod.dist_eq, Prod.dist_eq]
        congr 1
        change dist φ (φ + δ) = dist (φ : AddCircle (2 * Real.pi)) θ'
        rw [dist_comm, dist_comm _ θ', dist_eq_norm, dist_eq_norm, ← nδ, add_sub_cancel_left, Real.norm_eq_abs]
      have m := (bd _ _ (norm_nonneg U) (fun m => heightJet_HB hS.le U m univ) (p.1, φ) hx.1 hφ).2 (q.1, φ + δ) hy.1 (by rw [ed]; exact hxy)
      rw [ed] at m
      rw [eF, e', eF, ← e']
      exact m)
  exact ⟨T, fun U p hp φ => (T1 U (p, (φ : AddCircle (2 * Real.pi))) ⟨hp, trivial⟩).trans (eF U p φ), T2⟩

/-- The same for half necks, up to the edges `φ = ±π/2`. -/
theorem half_extension {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (Φ : (Fin 6 → ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (ad : ∀ u v q, Φ (fun m q => u m q + v m q) q = Φ u q + Φ v q) (sm : ∀ (c : ℝ) u q, Φ (fun m q => c * u m q) q = c * Φ u q) {M : ℝ} (hM : 0 ≤ M)
    (bd : ∀ (N : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ), 0 ≤ N → (∀ m, HB univ (hd α) N (u m)) → ∀ x : ℝ × ℝ, |x.1| < S → |x.2| < Real.pi / 2 →
      |Φ u x| ≤ M * N ∧ ∀ y : ℝ × ℝ, |y.1| < S → |y.2| < Real.pi / 2 → dist x y < 1 / 2 → |Φ u x - Φ u y| ≤ M * N * dist x y ^ (α : ℝ)) :
    ∃ T : NeckC2HolderJet hS.le α →L[ℝ] HalfAngularSource S α,
      (∀ U, ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values (T U) p = Φ (heightJet hS.le U) (p.1.1, p.2.1)) ∧ ‖T‖ ≤ 4 * M := by
  let E : Set (HalfAngularCylinder S) := {x : Icc (-S) S | |x.1| < S} ×ˢ {x : NeckHalfAngle | |x.1| < Real.pi / 2}
  have dE : Dense E := (dense_interior hS).prod (dense_interior (by positivity))
  obtain ⟨T, T1, T2⟩ := exists_source_operator dE hα hα1 (fun (U : NeckC2HolderJet hS.le α) p => Φ (heightJet hS.le U) (p.1.1, p.2.1))
    (fun U V x _ => by beta_reduce; rw [heightJet_add, ad]) (fun r U x _ => by beta_reduce; rw [heightJet_smul, sm]) hM
    (fun U x hx => (bd _ _ (norm_nonneg U) (fun m => heightJet_HB hS.le U m univ) (x.1.1, x.2.1) hx.1 hx.2).1)
    (fun U x hx y hy hxy => (bd _ _ (norm_nonneg U) (fun m => heightJet_HB hS.le U m univ) (x.1.1, x.2.1) hx.1 hx.2).2 (y.1.1, y.2.1) hy.1 hy.2 hxy)
  exact ⟨T, fun U p hp hp2 => T1 U p ⟨hp, hp2⟩, T2⟩

theorem jacobi_values {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (U : NeckC2HolderJet hS α) (p : Icc (-S) S) (φ : ℝ) :
    values (neckClosedC2JacobiCLM hS hα1 U) (p, (φ : AddCircle (2 * Real.pi))) = catOperator p.1 fun m => heightJet hS U m (p.1, φ) := by
  rw [neckClosedC2JacobiCLM_values, neckPotential_eq]
  have e : projIcc (-S) S (by linarith) p.1 = p := projIcc_val _ p
  simp only [catOperator, heightJet, e, neckC2CoordinateLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
  ring

theorem neckDefect_periodic (χ ψ : ℝ → ℝ) (S' a k b c : ℝ) (B : ℝ × ℝ → ℝ) (I : ℝ → ℂ → ℝ) (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient)
    {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (σ φ : ℝ) :
    let Y := neckPiece false χ ψ S' a k b c B I
    neckDefect Y (neckFactor P Q Y) a (heightJet hS U) (σ, φ + 2 * Real.pi) = neckDefect Y (neckFactor P Q Y) a (heightJet hS U) (σ, φ) := by
  intro Y
  have e : ((σ, φ + 2 * Real.pi) : ℝ × ℝ) = (σ, φ) + (0, 2 * Real.pi) := by simp
  have pY : ∀ x, Y (x + (0, 2 * Real.pi)) = Y x := neckPiece_periodic χ ψ S' a k b c B I
  clear_value Y
  have h1 (kk : Fin 3) (j : Fin 6) : jetOf Y kk j (σ, φ + 2 * Real.pi) = jetOf Y kk j (σ, φ) := by rw [e]; exact jetOf_periodic pY kk j _
  have h2 (j : Fin 6) : neckFactor P Q Y j (σ, φ + 2 * Real.pi) = neckFactor P Q Y j (σ, φ) := by
    rw [e]; exact jetOf_periodic (fun x => by simp only [pY x]) 0 j _
  have h3 (m : Fin 6) : heightJet hS U m (σ, φ + 2 * Real.pi) = heightJet hS U m (σ, φ) := by simp [heightJet]
  have h4 : entries (jetOf Y) (neckFactor P Q Y) (σ, φ + 2 * Real.pi) = entries (jetOf Y) (neckFactor P Q Y) (σ, φ) := by
    funext i; rcases i with ⟨kk, j⟩ | j
    · exact h1 kk j.succ
    · exact h2 j
  simp only [neckDefect, h3, h4]

/-- **The operator of an actual full neck** on the fixed height space: it is given by `𝔯² Ω J Ω⁻¹` on the open neck and differs from `ℒ_cat` by `10 C √τ` in operator norm. -/
theorem full_neck_operator {χ ψ : ℝ → ℝ} {S a k b c ρ C : ℝ} {α : ℝ≥0} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison false χ ψ S a k b c α ρ C B I)
    (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * ρ) (hρ : 0 ≤ ρ) {P : ExteriorAmbient}
    {Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hP : 1 ≤ ‖P + Q (bridgeCentre false)‖) :
    let Y := neckPiece false χ ψ S a k b c B I
    ∃ T : ArticleBrokenFullNeckHeight hS.le α →L[ℝ] ArticleBrokenFullNeckSource S α,
      (∀ U, ∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values (T U) (p, (φ : AddCircle (2 * Real.pi))) =
        (a * Real.cosh p.1) ^ 2 * conjJacobi (entries (jetOf Y) (neckFactor P Q Y) (p.1, φ)) fun m => heightJet hS.le U m (p.1, φ)) ∧
      ‖T - neckClosedC2JacobiCLM hS.le hα1‖ ≤ 10 * C * ρ := by
  intro Y
  obtain ⟨T, T1, T2⟩ := full_extension hS hα (by exact_mod_cast hα1) (neckDefect Y (neckFactor P Q Y) a) (neckDefect_add Y _ a) (neckDefect_smul Y _ a)
    (neckDefect_periodic χ ψ S a k b c B I P Q hS.le) (by positivity : 0 ≤ 5 / 2 * C * ρ) fun N u hN hu x h1 h2 => by
      have m := neckDefect_bounds h hC ha hcut hρ hP hN hu h1 h2 (by simp)
      exact ⟨m.1, fun y hy hxy => m.2 y hy (by simp) hxy⟩
  clear_value Y
  refine ⟨neckClosedC2JacobiCLM hS.le hα1 - T, fun U p hp φ => ?_, ?_⟩
  · have e : values ((neckClosedC2JacobiCLM hS.le hα1 - T) U) (p, (φ : AddCircle (2 * Real.pi))) =
      values (neckClosedC2JacobiCLM hS.le hα1 U) (p, (φ : AddCircle (2 * Real.pi))) - values (T U) (p, (φ : AddCircle (2 * Real.pi))) := rfl
    rw [e, T1 U p hp φ, jacobi_values, neckDefect, sub_sub_cancel]
  · rw [sub_sub_cancel_left, norm_neg]
    linarith

/-- `ℒ_cat - T` on the half-neck heights. -/
theorem half_restrict {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {M : ℝ} (hM : 0 ≤ M) (T : NeckC2HolderJet hS.le α →L[ℝ] HalfAngularSource S α) (hT : ‖T‖ ≤ M) :
    ∃ T' : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] ArticleBrokenHalfNeckSource S α,
      (∀ U p, values (T' U) p = (catOperator p.1.1 fun m => heightJet hS.le U.val m (p.1.1, p.2.1)) - values (T U.val) p) ∧
      ‖T' - articleBrokenHalfNeckJacobiCLM S hS α hα1‖ ≤ M := by
  let L : NeckC2HolderJet hS.le α →L[ℝ] HalfAngularSource S α := (halfNeckSourceRestrictionCLM S α).comp (neckClosedC2JacobiCLM hS.le hα1)
  have eL (U) (p : HalfAngularCylinder S) : values (L U) p = catOperator p.1.1 fun m => heightJet hS.le U m (p.1.1, p.2.1) := by
    rw [← jacobi_values hS.le hα1]; rfl
  refine ⟨(L - T).comp (ArticleBrokenHalfNeckHeight hS.le α).subtypeL, fun U p => ?_, ContinuousLinearMap.opNorm_le_bound _ hM fun U => ?_⟩
  · have e : values (((L - T).comp (ArticleBrokenHalfNeckHeight hS.le α).subtypeL) U) p = values (L U.val) p - values (T U.val) p := rfl
    rw [e, eL]
  · have e : ((L - T).comp (ArticleBrokenHalfNeckHeight hS.le α).subtypeL - articleBrokenHalfNeckJacobiCLM S hS α hα1) U = -(T U.val) := by
      change (L U.val - T U.val) - L U.val = _
      abel
    rw [e, norm_neg]
    exact (T.le_opNorm U.val).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

/-- **The operator of an actual half neck** on the fixed height space, up to the Neumann edges `φ = ±π/2`. -/
theorem half_neck_operator {χ ψ : ℝ → ℝ} {S a k b c ρ C : ℝ} {α : ℝ≥0} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison true χ ψ S a k b c α ρ C B I)
    (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * ρ) (hρ : 0 ≤ ρ) {P : ExteriorAmbient}
    {Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hP : 1 ≤ ‖P + Q (bridgeCentre true)‖) :
    let Y := neckPiece true χ ψ S a k b c B I
    ∃ T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] ArticleBrokenHalfNeckSource S α,
      (∀ U, ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values (T U) p =
        (a * Real.cosh p.1.1) ^ 2 * conjJacobi (entries (jetOf Y) (neckFactor P Q Y) (p.1.1, p.2.1)) fun m => heightJet hS.le U.val m (p.1.1, p.2.1)) ∧
      ‖T - articleBrokenHalfNeckJacobiCLM S hS α hα1‖ ≤ 10 * C * ρ := by
  have p4 : Real.pi / 2 ≤ 4 := by clear h; linarith [Real.pi_lt_d2]
  have hB : 0 ≤ 5 / 2 * C * ρ := by clear h; positivity
  have hB' : 4 * (5 / 2 * C * ρ) ≤ 10 * C * ρ := by clear h; linarith
  intro Y
  have key := half_extension hS hα (by exact_mod_cast hα1) (neckDefect Y (neckFactor P Q Y) a) (neckDefect_add Y _ a) (neckDefect_smul Y _ a)
    hB fun N u hN hu x h1 h2 => by
      have m := neckDefect_bounds h hC ha hcut hρ hP hN hu h1 (h2.le.trans p4) (fun _ => h2)
      exact ⟨m.1, fun y hy hy2 hxy => m.2 y hy (fun _ => hy2) hxy⟩
  clear h
  clear_value Y
  refine key.elim fun T hT => ?_
  have T1 := hT.1
  have T2 := hT.2
  refine (half_restrict hS hα1 (mul_nonneg (by norm_num) hB) T T2).elim fun T' e => ⟨T', fun U p hp hp2 => ?_, e.2.trans hB'⟩
  rw [e.1, T1 U.val p hp hp2, neckDefect, sub_sub_cancel]


end Steklov.Realization.Analytic.Jets
