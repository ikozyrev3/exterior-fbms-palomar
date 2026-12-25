module

public import SteklovLean.Realization.Nonlinear.HeightFunctions
public import SteklovLean.Realization.Nonlinear.NeckCutChart

@[expose] public section

/-! **lem:nonlinear on whole necks**: the quadratic estimate in the spaces of def:broken. The remainder is read at the interior points of a neck with the scale `𝔯 = a cosh σ` at the point, as the operators of
`SurfaceCharts.HasGluedOperator` are; its bounds on small patches are uniform, so it extends to the closed neck, up to the cuts and the Neumann edges. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck Analytic.Holder
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local instance localInstance_e07d5f89_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section Extension
variable {X : Type*} [MetricSpace X] {E : Set X}

/-- The extension from a dense set, with increments known at distances below `1/64` only. -/
theorem exists_source_extension_small (hE : Dense E) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {f : X → ℝ} {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ x ∈ E, |f x| ≤ B)
    (h1 : ∀ x ∈ E, ∀ y ∈ E, dist x y < 1 / 64 → |f x - f y| ≤ B * dist x y ^ (α : ℝ)) :
    ∃ g : Source X α, (∀ x ∈ E, values g x = f x) ∧ ‖g‖ ≤ 512 * B := by
  obtain ⟨g, g1, g2⟩ := exists_source_extension (f := f) hE hα hα1 (show 0 ≤ 128 * B by positivity) (fun x hx => (h0 x hx).trans (by linarith)) fun x hx y hy _ => by
    have d0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rcases lt_or_ge (dist x y) (1 / 64) with h | h
    · exact (h1 x hx y hy h).trans (by nlinarith [mul_nonneg hB d0])
    · have e : (1 / 64 : ℝ) ≤ dist x y ^ (α : ℝ) := by
        calc (1 / 64 : ℝ) = (1 / 64 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 64 : ℝ) ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) h α.coe_nonneg
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ ≤ 128 * B * (1 / 64) := by linarith [h0 x hx, h0 y hy]
        _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)
  exact ⟨g, g1, g2.trans_eq (by ring)⟩
end Extension

/-- **Functions on the open cylinder**, with uniform bounds on small patches and period `2π`, are elements of the source space of the closed cylinder. -/
theorem full_function_extension {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {f : ℝ × ℝ → ℝ} (per : ∀ σ φ : ℝ, f (σ, φ + 2 * Real.pi) = f (σ, φ)) {B : ℝ} (hB : 0 ≤ B)
    (bd : ∀ x : ℝ × ℝ, |x.1| < S → |x.2| ≤ 4 → |f x| ≤ B ∧ ∀ y : ℝ × ℝ, |y.1| < S → dist x y < 1 / 64 → |f x - f y| ≤ B * dist x y ^ (α : ℝ)) :
    ∃ g : AngularSource S α, (∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values g (p, (φ : AddCircle (2 * Real.pi))) = f (p.1, φ)) ∧ ‖g‖ ≤ 512 * B := by
  have per' (σ : ℝ) : Function.Periodic (fun φ => f (σ, φ)) (2 * Real.pi) := per σ
  let F : AngularCylinder S → ℝ := fun p => (per' p.1).lift p.2
  have eF (p : Icc (-S) S) (φ : ℝ) : F (p, (φ : AddCircle (2 * Real.pi))) = f (p.1, φ) := (per' p.1).lift_coe φ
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
  obtain ⟨g, g1, g2⟩ := exists_source_extension_small (f := F) ((dense_interior hS).prod dense_univ) hα hα1 hB
    (fun x hx => by
      obtain ⟨p, θ⟩ := x
      obtain ⟨φ, rfl, -, hφ⟩ := rep θ
      rw [eF]
      exact (bd (p.1, φ) hx.1 hφ).1)
    (fun x hx y hy hxy => by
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
      have m := (bd (p.1, φ) hx.1 hφ).2 (q.1, φ + δ) hy.1 (by rw [ed]; exact hxy)
      rw [ed] at m
      rw [eF, e', eF, ← e']
      exact m)
  exact ⟨g, fun p hp φ => (g1 (p, (φ : AddCircle (2 * Real.pi))) ⟨hp, trivial⟩).trans (eF p φ), g2⟩

/-- The same for half cylinders, up to the edges `φ = ±π/2`. -/
theorem half_function_extension {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {f : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (bd : ∀ x : ℝ × ℝ, |x.1| < S → |x.2| < Real.pi / 2 → |f x| ≤ B ∧ ∀ y : ℝ × ℝ, |y.1| < S → |y.2| < Real.pi / 2 → dist x y < 1 / 64 → |f x - f y| ≤ B * dist x y ^ (α : ℝ)) :
    ∃ g : HalfAngularSource S α, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values g p = f (p.1.1, p.2.1)) ∧ ‖g‖ ≤ 512 * B := by
  obtain ⟨g, g1, g2⟩ := exists_source_extension_small (f := fun p : HalfAngularCylinder S => f (p.1.1, p.2.1)) ((dense_interior hS).prod (dense_interior (show 0 < Real.pi / 2 by positivity))) hα hα1 hB
    (fun x hx => (bd (x.1.1, x.2.1) hx.1 hx.2).1) fun x hx y hy hxy => (bd (x.1.1, x.2.1) hx.1 hx.2).2 (y.1.1, y.2.1) hy.1 hy.2 hxy
  exact ⟨g, fun p hp hp2 => g1 p ⟨hp, hp2⟩, g2⟩

theorem chartRemainder_scale (β : Phase × ℝ → Phase) (X : ℝ × ℝ → ExteriorAmbient) (r s : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    Nonlinear.chartRemainder β X (s * r) u p = s ^ 2 * Nonlinear.chartRemainder β X r u p := by
  simp only [Nonlinear.chartRemainder]; ring

/-- The remainder is invariant under translations of the coordinates. -/
theorem chartRemainder_translate (β : Phase × ℝ → Phase) (X : ℝ × ℝ → ExteriorAmbient) (r : ℝ) (u : ℝ × ℝ → ℝ) (T p : ℝ × ℝ) :
    Nonlinear.chartRemainder β (fun z => X (z + T)) r (fun z => u (z + T)) p = Nonlinear.chartRemainder β X r u (p + T) := by
  have s (Z : ℝ × ℝ → ExteriorAmbient) : surfaceEntries (fun z => Z (z + T)) p = surfaceEntries Z (p + T) := by
    funext i
    rcases i with ⟨k, j⟩ | j
    · change jetOf _ k j.succ p = jetOf _ k j.succ (p + T)
      rw [jetOf_eq_vjet, jetOf_eq_vjet, vjet_translate]
    · change jetOf _ 0 j p = jetOf _ 0 j (p + T)
      have g1 (f : ℝ × ℝ → EuclideanSpace ℝ (Fin 1)) (q : ℝ × ℝ) : jetOf f 0 j q = vjet f q j 0 := by fin_cases j <;> rfl
      rw [g1, g1, ← vjet_translate]
  have n : chartNormal (fun z => X (z + T)) = fun z => chartNormal X (z + T) := by
    funext z
    simp only [chartNormal]
    rw [fderiv_comp_add_right]
  have g (v : ℝ × ℝ → ℝ) : auxiliaryChartGraph β (fun z => X (z + T)) (chartNormal fun z => X (z + T)) (fun z => v (z + T)) = fun z => auxiliaryChartGraph β X (chartNormal X) v (z + T) := by
    rw [n]; rfl
  simp only [Nonlinear.chartRemainder]
  rw [g u, g fun _ => 0, s, s, s, vjet_translate]

theorem heightJet_sub {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U V : NeckC2HolderJet hS α) (m : Fin 6) (q : ℝ × ℝ) : heightJet hS (U - V) m q = heightJet hS U m q - heightJet hS V m q := by
  have e : U - V = U + (-1 : ℝ) • V := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, heightJet_add, heightJet_smul]; ring

theorem vb_of_coordinates {D : Set (ℝ × ℝ)} {α N : ℝ} (hN : 0 ≤ N) {f : ℝ × ℝ → Fin 6 → ℝ} {g : Fin 6 → ℝ × ℝ → ℝ} (h : ∀ m, HB D (hd α) N (g m)) (e : ∀ p ∈ D, ∀ m, f p m = g m p) : VB D (hd α) N f := by
  refine ⟨fun p hp => (pi_norm_le_iff_of_nonneg hN).mpr fun m => ?_, fun p hp q hq => (pi_norm_le_iff_of_nonneg (mul_nonneg hN (hd_nonneg α p q))).mpr fun m => ?_⟩
  · rw [Real.norm_eq_abs, e p hp]; exact (h m).bound p hp
  · rw [Pi.sub_apply, Real.norm_eq_abs, e p hp, e q hq]; exact (h m).incr p hp q hq

/-- The interior of a neck in the coordinates `(σ, φ)`. -/
def neckInterior (half : Bool) (S : ℝ) : Set (ℝ × ℝ) := {x | |x.1| < S ∧ (half = true → |x.2| < Real.pi / 2)}

theorem neckInterior_open (half : Bool) (S : ℝ) : IsOpen (neckInterior half S) ∧ Convex ℝ (neckInterior half S) := by
  have c1 : Convex ℝ {q : ℝ × ℝ | |q.1| < S} := by
    have : {q : ℝ × ℝ | |q.1| < S} = (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioo (-S) S := by ext q; simp [abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have c2 : Convex ℝ {q : ℝ × ℝ | |q.2| < Real.pi / 2} := by
    have : {q : ℝ × ℝ | |q.2| < Real.pi / 2} = (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by ext q; simp [abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have o1 : IsOpen {q : ℝ × ℝ | |q.1| < S} := isOpen_lt (by fun_prop) continuous_const
  have o2 : IsOpen {q : ℝ × ℝ | |q.2| < Real.pi / 2} := isOpen_lt (by fun_prop) continuous_const
  cases half
  · simp only [neckInterior, Bool.false_eq_true, false_implies, and_true]; exact ⟨o1, c1⟩
  · simp only [neckInterior, true_implies]; exact ⟨o1.inter o2, c1.inter c2⟩

/-- **The nonlinear remainder of a neck** at the point `x`: `Ω 𝔯² H(M_u) - Ω 𝔯² H(M) - 𝔯² Ω J Ω⁻¹ u`, `𝔯 = a cosh σ`. -/
def neckRemainder (β : Phase × ℝ → Phase) (a : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderJet hS α) (x : ℝ × ℝ) : ℝ :=
  Nonlinear.chartRemainder β Y (a * Real.cosh x.1) (heightJet hS U 0) x


/-- What `neck_remainder` gives on the patches of one neck. -/
def PatchwiseQuadratic (half : Bool) (β : Phase × ℝ → Phase) (S a α ρ C : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → Convex ℝ D → D ⊆ ball x₀ (1 / 32) → D ⊆ neckInterior half S →
    ∀ (w w' : ℝ × ℝ → ℝ) (m m' e : ℝ), (∀ p ∈ D, ContDiffAt ℝ 2 w p) → (∀ p ∈ D, ContDiffAt ℝ 2 w' p) → 0 ≤ m → 0 ≤ m' → 0 ≤ e →
      m ≤ ρ * (a * Real.cosh x₀.1) → m' ≤ ρ * (a * Real.cosh x₀.1) → VB D (hd α) m (vjet w) → VB D (hd α) m' (vjet w') → VB D (hd α) e (fun p => vjet w p - vjet w' p) →
      HB D (hd α) (C / (a * Real.cosh x₀.1) * ((m + m') * e)) fun p => Nonlinear.chartRemainder β Y (a * Real.cosh x₀.1) w p - Nonlinear.chartRemainder β Y (a * Real.cosh x₀.1) w' p

/-- The bounds on small patches in the norm of def:broken. -/
theorem patchwise_height {half : Bool} {β : Phase × ℝ → Phase} {S a ρ C : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {Y : ℝ × ℝ → ExteriorAmbient} (h : PatchwiseQuadratic half β S a α ρ C Y) (ha : 0 < a) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hS : 0 ≤ S) (U U' : NeckC2HolderJet hS α) (hU : ‖U‖ ≤ ρ * a) (hU' : ‖U'‖ ≤ ρ * a) {x : ℝ × ℝ} (hx : x ∈ neckInterior half S) (hx2 : |x.2| ≤ 4) :
    let f := fun p => neckRemainder β a Y hS U p - neckRemainder β a Y hS U' p
    let B := 144 * C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖)
    |f x| ≤ B ∧ ∀ y ∈ neckInterior half S, dist x y < 1 / 64 → |f x - f y| ≤ B * dist x y ^ (α : ℝ) := by
  intro f B
  let D := ball x (1 / 32) ∩ neckInterior half S
  have DN : D ⊆ {q | |q.1| < S} := fun q hq => hq.2.1
  have c1 : 1 ≤ Real.cosh x.1 := Real.one_le_cosh _
  have ar : a ≤ a * Real.cosh x.1 := le_mul_of_one_le_right ha.le c1
  have r0 : 0 < a * Real.cosh x.1 := by positivity
  have j (V : NeckC2HolderJet hS α) (p) (hp : p ∈ D) : ContDiffAt ℝ 2 (heightJet hS V 0) p := (heightJet_vjet hS V).1.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (DN hp))
  have v (V : NeckC2HolderJet hS α) : VB D (hd α) ‖V‖ (vjet (heightJet hS V 0)) := vb_of_coordinates (norm_nonneg V) (fun m => heightJet_HB hS V m D) fun p hp m => (heightJet_vjet hS V).2 p (DN hp) m
  have q := h x D hx2 (isOpen_ball.inter (neckInterior_open half S).1) ((convex_ball x _).inter (neckInterior_open half S).2) inter_subset_left inter_subset_right (heightJet hS U 0) (heightJet hS U' 0) ‖U‖ ‖U'‖ ‖U - U'‖
    (j U) (j U') (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hU.trans (mul_le_mul_of_nonneg_left ar hρ)) (hU'.trans (mul_le_mul_of_nonneg_left ar hρ)) (v U) (v U')
    (vb_of_coordinates (norm_nonneg _) (fun m => heightJet_HB hS (U - U') m D) fun p hp m => by
      rw [Pi.sub_apply, (heightJet_vjet hS U).2 p (DN hp), (heightJet_vjet hS U').2 p (DN hp), heightJet_sub])
  have k : HB D (hd α) 6 fun p => Real.cosh p.1 / Real.cosh x.1 := (HB_cosh (T := univ) α.coe_nonneg hα1).subset fun p hp => by
    have : dist p.1 x.1 < 1 / 32 := (le_max_left _ _).trans_lt (mem_ball.mp hp.1)
    rw [Real.dist_eq] at this
    simp only [window, mem_prod, mem_univ, and_true]
    constructor <;> linarith [(abs_lt.mp this).1, (abs_lt.mp this).2]
  have N : 0 ≤ (‖U‖ + ‖U'‖) * ‖U - U'‖ := by positivity
  have K0 : 0 ≤ C / (a * Real.cosh x.1) * ((‖U‖ + ‖U'‖) * ‖U - U'‖) := by positivity
  have t := ((k.mul (hd_nonneg _) (by norm_num) (by norm_num) k).mul (hd_nonneg _) (by norm_num) K0 q).mono (B := B) (hd_nonneg _) (by
    have : C / (a * Real.cosh x.1) ≤ C / a := div_le_div_of_nonneg_left hC ha ar
    have := mul_le_mul_of_nonneg_right this N
    calc _ = 144 * (C / (a * Real.cosh x.1) * ((‖U‖ + ‖U'‖) * ‖U - U'‖)) := by ring
      _ ≤ 144 * (C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖)) := by linarith
      _ = B := by simp only [B]; ring)
  have t := t.congr (g := f) fun p hp => by
    have e : a * Real.cosh p.1 = Real.cosh p.1 / Real.cosh x.1 * (a * Real.cosh x.1) := by field_simp
    simp only [f, neckRemainder]
    have g (u : ℝ × ℝ → ℝ) := chartRemainder_scale β Y (a * Real.cosh x.1) (Real.cosh p.1 / Real.cosh x.1) u p
    rw [e, g, g]; ring
  have xD : x ∈ D := ⟨mem_ball_self (by norm_num), hx⟩
  exact ⟨t.bound x xD, fun y hy hxy => t.incr x xD y ⟨by rw [mem_ball, dist_comm]; linarith, hy⟩⟩

/-- **The quadratic estimate on a whole full neck** in the norms of def:broken. -/
theorem full_neck_quadratic {β : Phase × ℝ → Phase} {S a ρ C : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) {Y : ℝ × ℝ → ExteriorAmbient} (h : PatchwiseQuadratic false β S a α ρ C Y) (per : ∀ x, Y (x + (0, 2 * Real.pi)) = Y x)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hS : 0 < S) (U U' : ArticleBrokenFullNeckHeight hS.le α) (hU : ‖U‖ ≤ ρ * a) (hU' : ‖U'‖ ≤ ρ * a) :
    ∃ E : ArticleBrokenFullNeckSource S α, (∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values E (p, (φ : AddCircle (2 * Real.pi))) = neckRemainder β a Y hS.le U (p.1, φ) - neckRemainder β a Y hS.le U' (p.1, φ)) ∧
      ‖E‖ ≤ 73728 * C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖) := by
  have pr (V : NeckC2HolderJet hS.le α) (σ φ : ℝ) : neckRemainder β a Y hS.le V (σ, φ + 2 * Real.pi) = neckRemainder β a Y hS.le V (σ, φ) := by
    have e : ((σ, φ + 2 * Real.pi) : ℝ × ℝ) = (σ, φ) + (0, 2 * Real.pi) := by simp
    have eY : (fun z => Y (z + (0, 2 * Real.pi))) = Y := funext per
    have eV : (fun z => heightJet hS.le V 0 (z + (0, 2 * Real.pi))) = heightJet hS.le V 0 := by funext z; simp [heightJet]
    have t := chartRemainder_translate β Y (a * Real.cosh σ) (heightJet hS.le V 0) (0, 2 * Real.pi) (σ, φ)
    rw [eY, eV, ← e] at t
    exact t.symm
  obtain ⟨E, E1, E2⟩ := full_function_extension hS hα (by exact_mod_cast hα1) (f := fun p => neckRemainder β a Y hS.le U p - neckRemainder β a Y hS.le U' p) (fun σ φ => by simp only [pr]) (B := 144 * C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖)) (by positivity)
    fun x hx hx2 => by
      have m := patchwise_height hα1 h ha hρ hC hS.le U U' hU hU' (x := x) ⟨hx, by simp⟩ hx2
      exact ⟨m.1, fun y hy => m.2 y ⟨hy, by simp⟩⟩
  exact ⟨E, E1, E2.trans_eq (by ring)⟩

/-- **The quadratic estimate on a whole half neck**, up to the Neumann edges. -/
theorem half_neck_quadratic {β : Phase × ℝ → Phase} {S a ρ C : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) {Y : ℝ × ℝ → ExteriorAmbient} (h : PatchwiseQuadratic true β S a α ρ C Y)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hS : 0 < S) (U U' : ArticleBrokenHalfNeckHeight hS.le α) (hU : ‖U‖ ≤ ρ * a) (hU' : ‖U'‖ ≤ ρ * a) :
    ∃ E : ArticleBrokenHalfNeckSource S α, (∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values E p = neckRemainder β a Y hS.le U.val (p.1.1, p.2.1) - neckRemainder β a Y hS.le U'.val (p.1.1, p.2.1)) ∧
      ‖E‖ ≤ 73728 * C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖) := by
  obtain ⟨E, E1, E2⟩ := half_function_extension hS hα (by exact_mod_cast hα1) (f := fun p => neckRemainder β a Y hS.le U.val p - neckRemainder β a Y hS.le U'.val p) (B := 144 * C / a * ((‖U‖ + ‖U'‖) * ‖U - U'‖)) (by positivity)
    fun x hx hx2 => by
      have m := patchwise_height hα1 h ha hρ hC hS.le U.val U'.val hU hU' (x := x) ⟨hx, fun _ => hx2⟩ (by linarith [Real.pi_lt_d2])
      exact ⟨m.1, fun y hy hy2 => m.2 y ⟨hy, fun _ => hy2⟩⟩
  exact ⟨E, E1, E2.trans_eq (by ring)⟩


end Steklov.Realization.Nonlinear
