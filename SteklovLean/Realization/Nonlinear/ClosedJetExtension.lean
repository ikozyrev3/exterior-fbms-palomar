module

public import SteklovLean.Realization.Nonlinear.HalfSpaceExtension
public import SteklovLean.Realization.Nonlinear.HeightFunctions

@[expose] public section

/-! **Heights are `C²` up to the cuts.** A jet of functions which are continuous up to the boundary of a convex open set is the jet of a function which is `C²` on the closure. In particular a neck height is `C²` on the closed neck and extends as
a `C²` function across each end. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck Analytic.Holder
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_8421651f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- One derivative up to the boundary. -/
theorem closure_derivative {s : Set Pl} (hs : IsOpen s) (cs : Convex ℝ s) {f g h : Pl → ℝ} (hf : ContinuousOn f (closure s)) (hg : ContinuousOn g (closure s)) (hh : ContinuousOn h (closure s))
    (d : ∀ p ∈ s, HasFDerivAt f (realCoordinateDifferential (g p) (h p)) p) {p : Pl} (hp : p ∈ closure s) : HasFDerivWithinAt f (realCoordinateDifferential (g p) (h p)) (closure s) p := by
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun q hq => (d q hq).differentiableAt.differentiableWithinAt) cs hs (fun q hq => (hf q hq).mono subset_closure) ?_
  have c : ContinuousWithinAt (fun q => realCoordinateDifferential (g q) (h q)) s p :=
    (((hg p hp).mono subset_closure).smul continuousWithinAt_const).add (((hh p hp).mono subset_closure).smul continuousWithinAt_const)
  refine c.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq using (d q hq).fderiv.symm

/-- **A jet which is continuous on the closure is the jet of a function of class `C²` on the closure.** -/
theorem contDiffOn_closure_of_jet {s : Set Pl} (hs : IsOpen s) (cs : Convex ℝ s) (ne : s.Nonempty) {u : Fin 6 → Pl → ℝ} (hu : IsJet s u) (hc : ∀ m, ContinuousOn (u m) (closure s)) : ContDiffOn ℝ 2 (u 0) (closure s) := by
  have uq : UniqueDiffOn ℝ (closure s) := uniqueDiffOn_convex cs.closure (ne.mono (interior_maximal subset_closure hs))
  obtain ⟨c2, j⟩ := isJet_contDiffOn hs hu fun m => (hc m).mono subset_closure
  have at2 (p) (hp : p ∈ s) : ContDiffAt ℝ 2 (u 0) p := c2.contDiffAt (hs.mem_nhds hp)
  have d0 (p) (hp : p ∈ s) : HasFDerivAt (u 0) (realCoordinateDifferential (u 1 p) (u 2 p)) p := by
    have e : fderiv ℝ (u 0) p = realCoordinateDifferential (u 1 p) (u 2 p) := by
      ext
      · simpa [realCoordinateDifferential_apply, vjet] using j p hp 1
      · simpa [realCoordinateDifferential_apply, vjet] using j p hp 2
    exact e ▸ ((at2 p hp).differentiableAt (by norm_num)).hasFDerivAt
  have n1 {p : Pl} (hp : p ∈ s) : {t : ℝ | (t, p.2) ∈ s} ∈ 𝓝 p.1 := (hs.preimage (by fun_prop : Continuous fun t : ℝ => (t, p.2))).mem_nhds hp
  have n2 {p : Pl} (hp : p ∈ s) : {t : ℝ | (p.1, t) ∈ s} ∈ 𝓝 p.2 := (hs.preimage (by fun_prop : Continuous fun t : ℝ => (p.1, t))).mem_nhds hp
  have cc (m) : ContinuousOn (u m) s := (hc m).mono subset_closure
  have d1 (p) (hp : p ∈ s) := (hasStrictFDerivAt_of_continuous_coordinate_partials hs (cc 3) (cc 4) (fun p hp => (hu.d11 p hp).hasDerivAt (n1 hp)) (fun p hp => (hu.d12 p hp).hasDerivAt (n2 hp)) hp).hasFDerivAt
  have d2 (p) (hp : p ∈ s) := (hasStrictFDerivAt_of_continuous_coordinate_partials hs (cc 4) (cc 5) (fun p hp => (hu.d21 p hp).hasDerivAt (n1 hp)) (fun p hp => (hu.d22 p hp).hasDerivAt (n2 hp)) hp).hasFDerivAt
  have one {f g h : Pl → ℝ} (hf : ContinuousOn f (closure s)) (hg : ContinuousOn g (closure s)) (hh : ContinuousOn h (closure s)) (d : ∀ p ∈ s, HasFDerivAt f (realCoordinateDifferential (g p) (h p)) p) :
      ContDiffOn ℝ 1 f (closure s) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin uq]
    refine ⟨fun p hp => (closure_derivative hs cs hf hg hh d hp).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
    exact ((hg.smul continuousOn_const).add (hh.smul continuousOn_const)).congr fun p hp => (closure_derivative hs cs hf hg hh d hp).fderivWithin (uq p hp)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin uq]
  refine ⟨fun p hp => (closure_derivative hs cs (hc 0) (hc 1) (hc 2) d0 hp).differentiableWithinAt, by simp, ?_⟩
  exact (((one (hc 1) (hc 3) (hc 4) d1).smul contDiffOn_const).add ((one (hc 2) (hc 4) (hc 5) d2).smul contDiffOn_const)).congr fun p hp =>
    (closure_derivative hs cs (hc 0) (hc 1) (hc 2) d0 hp).fderivWithin (uq p hp)

/-- A neck height is `C²` on the closed neck. -/
theorem heightJet_contDiffOn_closed {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) : ContDiffOn ℝ 2 (heightJet hS.le U 0) {q | |q.1| ≤ S} := by
  have es : {q : Pl | |q.1| < S} = Ioo (-S) S ×ˢ (univ : Set ℝ) := by ext q; simp [abs_lt]
  have ec : closure {q : Pl | |q.1| < S} = {q | |q.1| ≤ S} := by
    rw [es, closure_prod_eq, closure_Ioo (by linarith), closure_univ]
    ext q; simp [abs_le]
  have cv : Convex ℝ {q : Pl | |q.1| < S} := by rw [es]; exact (convex_Ioo _ _).prod convex_univ
  have := contDiffOn_closure_of_jet (isOpen_lt (by fun_prop) continuous_const) cv ⟨(0, 0), by simpa using hS⟩ (heightJet_isJet hS.le U) fun m => (heightJet_continuous hS.le U m).continuousOn
  rwa [ec] at this

/-- **A neck height extends across an end of the neck** as a function of class `C²`. -/
theorem heightJet_extension {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) {s : ℝ} (hs : |s| = 1) (φ : ℝ) :
    ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (s * S, φ) ∧ ∀ᶠ q in 𝓝 ((s * S, φ) : Pl), s * q.1 ≤ S → E q = heightJet hS.le U 0 q := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have e0 : |s * S| = S := by rw [abs_mul, hs, one_mul, abs_of_pos hS]
  -- the shifted coordinates in which the end is `ℓ = 0`
  let ℓ : Pl →L[ℝ] ℝ := (-s) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hℓ (q : Pl) : ℓ q = -s * q.1 := rfl
  let g : Pl → ℝ := fun q => heightJet hS.le U 0 (q + (s * S, 0))
  have near : ∀ᶠ q : Pl in 𝓝 ((0 : ℝ), φ), 0 ≤ ℓ q → |(q + (s * S, 0)).1| ≤ S := by
    have c : ContinuousAt (fun q : Pl => s * q.1) (0, φ) := by fun_prop
    have : ∀ᶠ q : Pl in 𝓝 ((0 : ℝ), φ), -S < s * q.1 := c.eventually (lt_mem_nhds (by simpa using hS))
    filter_upwards [this] with q h1 h2
    rw [hℓ] at h2
    have : |(q + (s * S, 0)).1| = |s * (q.1 + s * S)| := by rw [abs_mul, hs, one_mul]; rfl
    rw [this, show s * (q.1 + s * S) = s * q.1 + S by linear_combination S * ss, abs_le]
    constructor <;> linarith
  have hg : ContDiffWithinAt ℝ 2 g {q | 0 ≤ ℓ q} (0, φ) := by
    have a := heightJet_contDiffOn_closed hS U ((0, φ) + (s * S, 0)) (by simp [e0])
    have b : ContDiffWithinAt ℝ 2 g ((fun q : Pl => q + (s * S, 0)) ⁻¹' {q | |q.1| ≤ S}) (0, φ) :=
      ContDiffWithinAt.comp (g := heightJet hS.le U 0) (0, φ) a (by fun_prop) fun q hq => hq
    refine b.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds near] with q h1 h2 using h2 h1
  obtain ⟨E, cE, eE⟩ := half_space_extension (ℓ := ℓ) (e := ((-s, 0) : Pl)) (by rw [hℓ]; linarith) (x₀ := (0, φ)) (by rw [hℓ]; simp) hg
  refine ⟨fun q => E (q - (s * S, 0)), ?_, Eventually.of_forall fun q hq => ?_⟩
  · refine ContDiffAt.comp (g := E) (s * S, φ) ?_ (by fun_prop)
    simpa using cE
  · dsimp only
    rw [eE _ (by rw [hℓ]; change 0 ≤ -s * (q.1 - s * S); linarith [show -s * (q.1 - s * S) = S - s * q.1 by linear_combination S * ss])]
    change heightJet hS.le U 0 (q - (s * S, 0) + (s * S, 0)) = _
    rw [sub_add_cancel]


end Steklov.Realization.Nonlinear
