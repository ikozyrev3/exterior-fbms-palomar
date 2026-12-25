module

public import SteklovLean.Realization.Analytic.ResidualPoints
public import SteklovLean.Realization.Assembly.SheetGraph

@[expose] public section

/-! # The unweighted `C^{2,α}` norm of a sheet height away from the holes

`IsSheetHeight.heightJets`: a height of weighted norm at most `M` on a sheet has at the distance `2r` from the centres a `C^{2,α}` norm at most `C M / r³`, up to the edge `t = a` of the sheet. The bounds at the edge are limits of the interior bounds (`IsSheetHeight.patch_bound`). -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Interface Steklov.Realization.Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Pl" => ℝ × ℝ

/-- The norm of a functional on the plane is at most the sum of its two values. -/
theorem norm_le_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Pl →L[ℝ] F) : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have e : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  nlinarith [norm_nonneg (L (1, 0)), norm_nonneg (L (0, 1))]

theorem norm_le_four (A : Pl →L[ℝ] Pl →L[ℝ] ℝ) : ‖A‖ ≤ |A (1, 0) (1, 0)| + |A (1, 0) (0, 1)| + |A (0, 1) (1, 0)| + |A (0, 1) (0, 1)| := by
  have h := norm_le_two A
  have h1 := norm_le_two (A (1, 0))
  have h2 := norm_le_two (A (0, 1))
  simp only [Real.norm_eq_abs] at h1 h2
  linarith

/-- The components of the first two derivatives. -/
theorem second_components {u : Pl → ℝ} {p : Pl} (h : ContDiffAt ℝ 2 u p) :
    fderiv ℝ u p (1, 0) = smoothJet u 1 p ∧ fderiv ℝ u p (0, 1) = smoothJet u 2 p ∧ fderiv ℝ (fderiv ℝ u) p (1, 0) (1, 0) = smoothJet u 3 p ∧ fderiv ℝ (fderiv ℝ u) p (0, 1) (1, 0) = smoothJet u 4 p ∧
      fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1) = smoothJet u 4 p ∧ fderiv ℝ (fderiv ℝ u) p (0, 1) (0, 1) = smoothJet u 5 p := by
  have d : DifferentiableAt ℝ (fderiv ℝ u) p := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have k (v w : Pl) : fderiv ℝ (fun z => fderiv ℝ u z w) p v = fderiv ℝ (fderiv ℝ u) p v w := by
    rw [fderiv_clm_apply d (differentiableAt_const w)]
    simp
  have s := h.isSymmSndFDerivAt (by simp)
  exact ⟨rfl, rfl, (k (1, 0) (1, 0)).symm, (k (0, 1) (1, 0)).symm, (s (1, 0) (0, 1)).trans (k (0, 1) (1, 0)).symm, (k (0, 1) (0, 1)).symm⟩

variable {ι : Type*} [Finite ι] {α : ℝ≥0} {δ a S M : ℝ} {τ c Sh κ : ι → ℝ} {u : Pl → ℝ}

omit [Finite ι] in
theorem _root_.Steklov.Realization.Analytic.IsSheetHeight.sign (hu : IsSheetHeight α δ a S τ c Sh κ u M) {σ : ℝ} (hσ : |σ| = 1) : IsSheetHeight α δ a S τ c Sh κ (fun p => σ * u p) M :=
  ⟨fun p hp => contDiffAt_const.mul (hu.regular p hp), fun t θ => by simp only [hu.periodic], by have := hu.bound.smul σ; rwa [hσ, one_mul] at this⟩

/-- The points at the distance more than `r` from the centres. -/
def farSheet (a : ℝ) (τ c : ι → ℝ) (r : ℝ) : Set Pl := openSheet a τ c fun _ => r

/-- **Interior bounds** at the distance `r` from the centres. -/
theorem _root_.Steklov.Realization.Analytic.IsSheetHeight.interior_jets (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hSh : ∀ j, Sh j ≤ r) {p q : Pl} (hp : p ∈ farSheet a τ c r) (hq : q ∈ farSheet a τ c r) :
    |u p| ≤ 108800 * M / r ^ 3 ∧ ‖fderiv ℝ u p‖ ≤ 108800 * M / r ^ 3 ∧ ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ 108800 * M / r ^ 3 ∧
      ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤ 108800 * M / r ^ 3 * dist p q ^ (α : ℝ) := by
  have sub {x : Pl} (hx : x ∈ farSheet a τ c r) : x ∈ openSheet a τ c Sh := ⟨hx.1, fun j => (hSh j).trans_lt (hx.2 j)⟩
  let D : Set Pl := {v | patchPoint 0 0 r v ∈ farSheet a τ c r}
  have B (m : Fin 6) := hu.patch_bound hα hα1 hM hP hS hδ hδ1 (t := 0) (θ := 0) (D := D) hr hr1 (fun v (hv : patchPoint 0 0 r v ∈ farSheet a τ c r) => ⟨sub hv, fun j => (hv.2 j).le⟩) m
  have e (x : Pl) : patchPoint 0 0 r (r⁻¹ • x) = x := by
    ext <;> simp [patchPoint, hr.ne']
  have mem {x : Pl} (hx : x ∈ farSheet a τ c r) : r⁻¹ • x ∈ D := by
    change patchPoint 0 0 r (r⁻¹ • x) ∈ farSheet a τ c r
    rwa [e]
  have r3 : 0 < r ^ 3 := by positivity
  have pw (m : Fin 6) : r ^ 2 ≤ r ^ jetOrder m := pow_le_pow_of_le_one hr.le hr1 (by fin_cases m <;> decide)
  have r32 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
  have b1 (m : Fin 6) {x : Pl} (hx : x ∈ farSheet a τ c r) : |smoothJet u m x| ≤ 27200 * M / r ^ 3 := by
    have h := (B m).bound (r⁻¹ • x) (mem hx)
    unfold patchJet at h
    rw [e, abs_mul, abs_of_pos (pow_pos hr _)] at h
    rw [le_div_iff₀ r3, mul_comm]
    exact (mul_le_mul_of_nonneg_right (r32.trans (pw m)) (abs_nonneg _)).trans h
  have dd : dist (r⁻¹ • p) (r⁻¹ • q) = r⁻¹ * dist p q := by rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]
  have hpow : (r⁻¹ * dist p q) ^ (α : ℝ) ≤ r⁻¹ * dist p q ^ (α : ℝ) := by
    rw [Real.mul_rpow (by positivity) dist_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hr).mpr hr1) hα1).trans_eq (Real.rpow_one _)
  have b2 (m : Fin 6) : |smoothJet u m p - smoothJet u m q| ≤ 27200 * M / r ^ 3 * dist p q ^ (α : ℝ) := by
    have h := (B m).incr (r⁻¹ • p) (mem hp) (r⁻¹ • q) (mem hq)
    unfold patchJet hd at h
    rw [e, e, dd, ← mul_sub, abs_mul, abs_of_pos (pow_pos hr _)] at h
    have h1 : r ^ 2 * |smoothJet u m p - smoothJet u m q| ≤ 27200 * M * (r⁻¹ * dist p q ^ (α : ℝ)) :=
      ((mul_le_mul_of_nonneg_right (pw m) (abs_nonneg _)).trans h).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ r3]
    calc |smoothJet u m p - smoothJet u m q| * r ^ 3 = r * (r ^ 2 * |smoothJet u m p - smoothJet u m q|) := by ring
      _ ≤ r * (27200 * M * (r⁻¹ * dist p q ^ (α : ℝ))) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = 27200 * M * dist p q ^ (α : ℝ) := by field_simp
  have M3 : 0 ≤ 27200 * M / r ^ 3 := by positivity
  have e4 : 108800 * M / r ^ 3 = 4 * (27200 * M / r ^ 3) := by ring
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := second_components (hu.regular p (sub hp))
  obtain ⟨-, -, q3, q4, q5, q6⟩ := second_components (hu.regular q (sub hq))
  rw [e4]
  refine ⟨(b1 0 hp).trans (by linarith), ?_, ?_, ?_⟩
  · refine (norm_le_two _).trans ?_
    rw [p1, p2, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [b1 1 hp, b1 2 hp]
  · refine (norm_le_four _).trans ?_
    rw [p3, p4, p5, p6]
    linarith [b1 3 hp, b1 4 hp, b1 5 hp]
  · refine (norm_le_four _).trans ?_
    simp only [sub_apply]
    rw [p3, p4, p5, p6, q3, q4, q5, q6]
    linarith [b2 3, b2 4, b2 5]

/-- **The `C^{2,α}` norm up to the edge** at the distance `2r` from the centres. -/
theorem _root_.Steklov.Realization.Analytic.IsSheetHeight.heightJets (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hP : SheetPieces a S τ c Sh κ) (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hSh : ∀ j, Sh j ≤ r) {f : Pl → ℝ} (hf : ∀ p ∈ farSheet a τ c r, f p = u p) {W : Set Pl} (hW : ∀ x ∈ W, a ≤ x.1 ∧ ∀ j, 2 * r ≤ holeDist (τ j) (c j) x)
    (sm : ∀ x ∈ W, ContDiffWithinAt ℝ 2 f (upperHalf a) x) (s : ℝ) : SteklovLean.Realization.Assembly.heightJets α s (upperHalf a) W (108800 * M / r ^ 3) f := by
  have uD : UniqueDiffOn ℝ (upperHalf a) := uniqueDiffOn_convex (upperHalf_convex a) (upperHalf_fat a)
  have op : IsOpen (farSheet a τ c r) := isOpen_openSheet a τ c fun _ => r
  have near {p : Pl} (hp : p ∈ farSheet a τ c r) : upperHalf a ∈ 𝓝 p := by
    filter_upwards [op.mem_nhds hp] with y hy using hy.1.le
  have e0 {p : Pl} (hp : p ∈ farSheet a τ c r) : fderivWithin ℝ f (upperHalf a) p = fderiv ℝ u p := by
    rw [fderivWithin_of_mem_nhds (near hp)]
    exact Filter.EventuallyEq.fderiv_eq (by filter_upwards [op.mem_nhds hp] with y hy using hf y hy)
  have e1 {p : Pl} (hp : p ∈ farSheet a τ c r) : fderivWithin ℝ (fderivWithin ℝ f (upperHalf a)) (upperHalf a) p = fderiv ℝ (fderiv ℝ u) p := by
    rw [fderivWithin_of_mem_nhds (near hp)]
    exact Filter.EventuallyEq.fderiv_eq (by filter_upwards [op.mem_nhds hp] with y hy using e0 hy)
  -- the approach from the interior
  let g : ℝ → Pl → Pl := fun t x => x + (t, 0)
  have gl (x : Pl) (hx : x ∈ W) : Tendsto (fun t => g t x) (𝓝[>] 0) (𝓝[upperHalf a] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => g t x := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have z : g 0 x = x := add_zero x
      rwa [z] at h
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change a ≤ x.1 + t
      linarith [(hW x hx).1]
  have gf (x : Pl) (hx : x ∈ W) : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t x ∈ farSheet a τ c r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))] with t (ht : 0 < t) (ht1 : t < r / 2)
    refine ⟨by change a < x.1 + t; linarith [(hW x hx).1], fun j => ?_⟩
    have h := holeDist_sub_le (τ j) (c j) x (g t x)
    have d : dist x (g t x) = t := by
      simp only [g, dist_eq_norm, sub_add_cancel_left, norm_neg, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos ht]
      exact max_eq_left ht.le
    rw [d] at h
    linarith [(hW x hx).2 j]
  have c1 (x : Pl) (hx : x ∈ W) : ContDiffWithinAt ℝ 1 (fderivWithin ℝ f (upperHalf a)) (upperHalf a) x := (sm x hx).fderivWithin_right uD (by norm_num) (hW x hx).1
  have c2 (x : Pl) (hx : x ∈ W) : ContDiffWithinAt ℝ 0 (fderivWithin ℝ (fderivWithin ℝ f (upperHalf a)) (upperHalf a)) (upperHalf a) x := (c1 x hx).fderivWithin_right uD (by norm_num) (hW x hx).1
  have l0 (x) (hx : x ∈ W) := (sm x hx).continuousWithinAt.tendsto.comp (gl x hx)
  have l1 (x) (hx : x ∈ W) := (c1 x hx).continuousWithinAt.tendsto.comp (gl x hx)
  have l2 (x) (hx : x ∈ W) := (c2 x hx).continuousWithinAt.tendsto.comp (gl x hx)
  have J {p q : Pl} (hp : p ∈ farSheet a τ c r) (hq : q ∈ farSheet a τ c r) := hu.interior_jets hα hα1 hM hP hS hδ hδ1 hr hr1 hSh hp hq
  refine ⟨sm, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy _ => ?_⟩
  · refine le_of_tendsto (l0 x hx).norm ?_
    filter_upwards [gf x hx] with t ht
    change ‖f (g t x)‖ ≤ _
    rw [hf _ ht]
    exact (J ht ht).1
  · refine le_of_tendsto (l1 x hx).norm ?_
    filter_upwards [gf x hx] with t ht
    change ‖fderivWithin ℝ f (upperHalf a) (g t x)‖ ≤ _
    rw [e0 ht]
    exact (J ht ht).2.1
  · refine le_of_tendsto (l2 x hx).norm ?_
    filter_upwards [gf x hx] with t ht
    change ‖fderivWithin ℝ (fderivWithin ℝ f (upperHalf a)) (upperHalf a) (g t x)‖ ≤ _
    rw [e1 ht]
    exact (J ht ht).2.2.1
  · refine le_of_tendsto ((l2 x hx).sub (l2 y hy)).norm ?_
    filter_upwards [gf x hx, gf y hy] with t ht ht'
    change ‖fderivWithin ℝ (fderivWithin ℝ f (upperHalf a)) (upperHalf a) (g t x) - fderivWithin ℝ (fderivWithin ℝ f (upperHalf a)) (upperHalf a) (g t y)‖ ≤ _
    rw [e1 ht, e1 ht', ← dist_add_right x y ((t, 0) : Pl)]
    exact (J ht ht').2.2.2


end SteklovLean.Realization.Assembly
