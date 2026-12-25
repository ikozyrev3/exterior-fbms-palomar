module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Flux.TotalCurvature
public import SteklovLean.Realization.Nonlinear.ChartEstimate
public import SteklovLean.Realization.Nonlinear.GraphTransfer

@[expose] public section

/-! **One chart at every point is enough** for the properties of a height on a surface: class `C²`, the gradient bound, the Neumann condition and the vanishing mean curvature of its auxiliary graph. -/
noncomputable section
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **The trace of the second form does not depend on the parameters.** -/
theorem secondTrace_comp {Γ : Pl → ExteriorAmbient} {J : Pl → Pl} {y : Pl} {N : ExteriorAmbient} (hΓ : ContDiffAt ℝ 2 Γ (J y)) (hJ : ContDiffAt ℝ 2 J y) (inj : Injective (fderiv ℝ (Γ ∘ J) y)) (inj' : Injective (fderiv ℝ Γ (J y)))
    (o : ∀ v, ⟪N, fderiv ℝ Γ (J y) v⟫ = 0) : secondTrace N (Γ ∘ J) y = secondTrace N Γ (J y) := by
  have c := hΓ.comp y hJ
  have o1 (v : Pl) : ⟪N, fderiv ℝ (Γ ∘ J) y v⟫ = 0 := by
    rw [fderiv_comp y (hΓ.differentiableAt (by norm_num)) (hJ.differentiableAt (by norm_num))]; exact o _
  obtain ⟨a, b, hab, ha, hb⟩ := exists_frame inj
  have t₁ := trace_reparam (P := Γ ∘ J) (q := id) (z := y) (a := a) (b := b) (N := N) (g := 1) c contDiffAt_id one_ne_zero (gram_ne_zero inj) hab ha hb o1
  have t₂ := trace_reparam (P := Γ) (q := J) (z := y) (a := a) (b := b) (N := N) (g := 1) hΓ hJ one_ne_zero (gram_ne_zero inj') hab ha hb o
  rw [one_mul] at t₁ t₂
  exact t₁.symm.trans t₂

/-- The unit normal after a change of parameters. -/
theorem unitCross_comp (A : Pl →L[ℝ] ExteriorAmbient) (T : Pl →L[ℝ] Pl) : unitCross (A.comp T) = (|planeDet T|⁻¹ * planeDet T) • unitCross A := by
  simp only [unitCross]
  rw [crossOf_comp_linear, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]
  congr 1
  ring

/-- **The local properties of a height `w` at the point `X`** of the surface, in one chart. -/
def IsHeightAt (M : Set ExteriorAmbient) (r : ExteriorAmbient → ℝ) (μ : ℝ) (ν : ExteriorAmbient → ExteriorAmbient) (β : Phase × ℝ → Phase) (w : ExteriorAmbient → ℝ) (X : ExteriorAmbient) : Prop :=
  ∃ (E : Pl → ExteriorAmbient) (D : Set Pl) (x : Pl), surfaceChart M E D x ∧ E x = X ∧ ContDiffWithinAt ℝ 2 (w ∘ E) D x ∧ (∀ v, |fderivWithin ℝ (w ∘ E) D x v| ≤ μ / r X * ‖fderiv ℝ E x v‖) ∧
    ((x ∈ interior D ∧ ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x ∧ ∀ s : ℝ, |s| = 1 → ν X = s • unitCross (fderiv ℝ E x) → secondTrace (s • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)) (graphOver β ν w ∘ E) x = 0) ∨
      ‖X‖ = 1 ∧ ∃ v, fderiv ℝ E x v = -X ∧ fderivWithin ℝ (w ∘ E) D x v = 0)

variable {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {μ : ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ}

/-- An inner point of a chart of an exterior surface is not on the sphere, if the surface is transversal to the sphere there. -/
theorem interior_off_sphere (ext : ∀ X ∈ M, 1 ≤ ‖X‖) {Φ : Pl → ExteriorAmbient} {D : Set Pl} {y : Pl} (h : surfaceChart M Φ D y) (hy : y ∈ interior D) (n : ‖Φ y‖ = 1) (v : Pl) : ⟪Φ y, fderiv ℝ Φ y v⟫ = 0 := by
  have d := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have m : IsLocalMin (fun z => ‖Φ z‖ ^ 2) y := by
    have t : Tendsto Φ (𝓝 y) (𝓝[M] (Φ y)) := by
      rw [← h.nhds, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hy)]; exact tendsto_map
    filter_upwards [t.eventually self_mem_nhdsWithin] with z hz
    have := ext _ hz
    rw [n]; nlinarith
  have k := m.hasFDerivAt_eq_zero (HasFDerivAt.norm_sq d)
  have k2 := congrArg (fun L : Pl →L[ℝ] ℝ => L v) k
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.zero_apply] at k2
  simpa using k2

/-- The height in another chart. -/
theorem chart_height {Φ E : Pl → ExteriorAmbient} {D D' : Set Pl} {x y : Pl} (h : surfaceChart M Φ D y) (h' : surfaceChart M E D' x) (e : Φ y = E x) (cw : ContDiffWithinAt ℝ 2 (w ∘ E) D' x) :
    ContDiffWithinAt ℝ 2 (w ∘ Φ) D y ∧ ∃ T : Pl →L[ℝ] Pl, fderiv ℝ Φ y = (fderiv ℝ E x).comp T ∧ fderivWithin ℝ (w ∘ Φ) D y = (fderivWithin ℝ (w ∘ E) D' x).comp T := by
  obtain ⟨J, cJ, J0, tJ, eq, dJ⟩ := chart_change h h' e
  have ev : ∀ᶠ z in 𝓝[D] y, J z ∈ D' := tJ.eventually self_mem_nhdsWithin
  have eqw : w ∘ Φ =ᶠ[𝓝[D] y] (w ∘ E) ∘ J := eq.mono fun z hz => congrArg w hz
  have e0 := eqw.self_of_nhdsWithin h.mem
  have uD := uniqueDiffOn_convex h.convex h.fat y h.mem
  let D₁ := {z | J z ∈ D'} ∩ D
  have n1 : 𝓝[D₁] y = 𝓝[D] y := nhdsWithin_inter_of_mem ev
  have mt : MapsTo J D₁ D' := fun z hz => hz.1
  have cw' : ContDiffWithinAt ℝ 2 (w ∘ E) D' (J y) := by rw [J0]; exact cw
  have c1 : ContDiffWithinAt ℝ 2 ((w ∘ E) ∘ J) D y := (cw'.comp y cJ.contDiffWithinAt mt).mono_of_mem_nhdsWithin (by rw [← n1]; exact self_mem_nhdsWithin)
  refine ⟨c1.congr_of_eventuallyEq eqw e0, fderiv ℝ J y, dJ, ?_⟩
  have d1 : HasFDerivWithinAt ((w ∘ E) ∘ J) ((fderivWithin ℝ (w ∘ E) D' (J y)).comp (fderiv ℝ J y)) D₁ y := (cw'.differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp y (cJ.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt mt
  have d2 : HasFDerivWithinAt ((w ∘ E) ∘ J) ((fderivWithin ℝ (w ∘ E) D' (J y)).comp (fderiv ℝ J y)) D y := d1.mono_of_mem_nhdsWithin (by rw [← n1]; exact self_mem_nhdsWithin)
  rw [J0] at d2
  exact (d2.congr_of_eventuallyEq eqw e0).fderivWithin uD

/-- **Local heights are global heights.** -/
theorem heightOn_of_local (b : ∀ X ∈ M, |w X| ≤ μ) (h : ∀ X ∈ M, IsHeightAt M r μ ν β w X) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) : heightOn M r μ w ∧ sourceEq M β ν r w fun _ => 0 := by
  have mem {Φ : Pl → ExteriorAmbient} {D : Set Pl} {y : Pl} (c : surfaceChart M Φ D y) : Φ y ∈ M := chart_point c
  refine ⟨⟨fun Φ D y c _ => ?_, b, fun Φ D y c _ v => ?_, fun Φ D y c _ n v hv => ?_⟩, fun Φ D y c _ hy s hs hν => ?_⟩
  · obtain ⟨E, D', x, c', e, cw, -⟩ := h _ (mem c)
    exact (chart_height c c' e.symm cw).1
  · obtain ⟨E, D', x, c', e, cw, g, -⟩ := h _ (mem c)
    obtain ⟨-, T, t1, t2⟩ := chart_height c c' e.symm cw
    rw [t1, t2]
    exact g _
  · obtain ⟨E, D', x, c', e, cw, -, l⟩ := h _ (mem c)
    obtain ⟨-, T, t1, t2⟩ := chart_height c c' e.symm cw
    rw [t1] at hv
    rw [t2]
    change fderivWithin ℝ (w ∘ E) D' x (T v) = 0
    change fderiv ℝ E x (T v) = _ at hv
    rcases l with ⟨i, -⟩ | ⟨-, v', h1, h2⟩
    · exfalso
      have k := interior_off_sphere ext c' i (by rw [e]; exact n) (T v)
      rw [hv, e, inner_neg_right, real_inner_self_eq_norm_sq, n] at k
      norm_num at k
    · rw [c'.inj (hv.trans h1.symm)]; exact h2
  · obtain ⟨E, D', x, c', e, cw, -, l⟩ := h _ (mem c)
    refine (?_ : _ * _ = (0 : ℝ))
    obtain ⟨J, cJ, J0, tJ, eq, dJ⟩ := chart_change c c' e.symm
    have nh : 𝓝[D] y = 𝓝 y := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hy)
    rw [nh] at eq
    have iJ : Injective (fderiv ℝ J y) := by
      have k := c.inj
      rw [dJ] at k
      exact Injective.of_comp (f := fderiv ℝ E x) k
    rcases l with ⟨i, cG, z⟩ | ⟨n, v', h1, -⟩
    · have eG : graphOver β ν w ∘ Φ =ᶠ[𝓝 y] (graphOver β ν w ∘ E) ∘ J := eq.mono fun q hq => congrArg (graphOver β ν w) hq
      have cG' : ContDiffAt ℝ 2 (graphOver β ν w ∘ E) (J y) := by rw [J0]; exact cG
      have dG : fderiv ℝ (graphOver β ν w ∘ Φ) y = (fderiv ℝ (graphOver β ν w ∘ E) x).comp (fderiv ℝ J y) := by
        rw [Filter.EventuallyEq.fderiv_eq eG, fderiv_comp y (cG'.differentiableAt (by norm_num)) (cJ.differentiableAt (by norm_num)), J0]
      by_cases inj : Injective (fderiv ℝ (graphOver β ν w ∘ E) x)
      · have dd : planeDet (fderiv ℝ J y) ≠ 0 := fun d0 => by
          have k := crossOf_ne_zero c.inj
          rw [dJ, crossOf_comp_linear, d0, zero_smul] at k
          exact k rfl
        let t := |planeDet (fderiv ℝ J y)|⁻¹ * planeDet (fderiv ℝ J y)
        have t1 : |t| = 1 := by
          change |_ * _| = _
          rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr dd)]
        have k := z (s * t) (by rw [abs_mul, hs, t1, one_mul]) (by rw [hν, dJ, unitCross_comp, smul_smul])
        have tr : secondTrace (s • unitCross (fderiv ℝ (graphOver β ν w ∘ Φ) y)) (graphOver β ν w ∘ Φ) y = 0 := by
          have nn : s • unitCross (fderiv ℝ (graphOver β ν w ∘ Φ) y) = (s * t) • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x) := by rw [dG, unitCross_comp, smul_smul]
          rw [nn]
          have c0 : secondTrace ((s * t) • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)) (graphOver β ν w ∘ Φ) y = secondTrace ((s * t) • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)) ((graphOver β ν w ∘ E) ∘ J) y := by
            have e1 : fderiv ℝ (graphOver β ν w ∘ Φ) y = fderiv ℝ ((graphOver β ν w ∘ E) ∘ J) y := Filter.EventuallyEq.fderiv_eq eG
            have e2 : fderiv ℝ (fderiv ℝ (graphOver β ν w ∘ Φ)) y = fderiv ℝ (fderiv ℝ ((graphOver β ν w ∘ E) ∘ J)) y := Filter.EventuallyEq.fderiv_eq (Filter.EventuallyEq.fderiv (𝕜 := ℝ) eG)
            simp only [secondTrace, e1, e2]
          have i1 : Injective (fderiv ℝ ((graphOver β ν w ∘ E) ∘ J) y) := by
            rw [← Filter.EventuallyEq.fderiv_eq eG, dG]; exact inj.comp iJ
          have i2 : Injective (fderiv ℝ (graphOver β ν w ∘ E) (J y)) := by rw [J0]; exact inj
          have i3 (v : Pl) : ⟪(s * t) • unitCross (fderiv ℝ (graphOver β ν w ∘ E) x), fderiv ℝ (graphOver β ν w ∘ E) (J y) v⟫ = 0 := by
            have q : ⟪fderiv ℝ (graphOver β ν w ∘ E) x v, unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)⟫ = 0 := unitCross_orthogonal _ v
            rw [J0, real_inner_smul_left, real_inner_comm, q, mul_zero]
          have c1 := secondTrace_comp cG' cJ i1 i2 i3
          exact c0.trans (c1.trans (by rw [J0]; exact k))
        rw [tr, zero_mul]
      · have c0 : crossOf (fderiv ℝ (graphOver β ν w ∘ E) x) = (0 : ExteriorAmbient) := by_contra fun k => inj (injective_of_cross k)
        have z0 : unitCross (fderiv ℝ (graphOver β ν w ∘ Φ) y) = 0 := by
          rw [dG, unitCross, crossOf_comp_linear, c0, smul_zero, smul_zero]
        rw [z0, smul_zero]
        have : secondTrace 0 (graphOver β ν w ∘ Φ) y = 0 := by simp [secondTrace, traceForm]
        rw [this, zero_mul]
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ J y u = v' := (LinearMap.injective_iff_surjective (f := (fderiv ℝ J y : Pl →ₗ[ℝ] Pl))).mp iJ v'
      have k := interior_off_sphere ext c hy n u
      rw [dJ] at k
      change ⟪_, fderiv ℝ E x (fderiv ℝ J y u)⟫ = 0 at k
      rw [hu, h1, inner_neg_right, real_inner_self_eq_norm_sq, n] at k
      norm_num at k


end Steklov.Realization.Nonlinear
