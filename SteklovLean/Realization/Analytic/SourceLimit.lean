module

public import SteklovLean.Realization.Analytic.HeightSource

@[expose] public section

/-! **The source of a height is determined by its values near a point**: if it vanishes at points of the surface arbitrarily near `X`, it vanishes at `X` (`source_limit`). This gives `q = 0` on the cut circles, where no chart of the broken space is an inner chart, and on the free boundary. -/
noncomputable section
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The trace of the second form with the unit normal of the chart is continuous at an immersed point of class `C²`. -/
theorem trace_continuousAt {Γ : Pl → ExteriorAmbient} {x : Pl} (hΓ : ContDiffAt ℝ 2 Γ x) (inj : Injective (fderiv ℝ Γ x)) : ContinuousAt (fun z => secondTrace (unitCross (fderiv ℝ Γ z)) Γ z) x := by
  have d1 : ContDiffAt ℝ 1 (fderiv ℝ Γ) x := hΓ.fderiv_right (by norm_num)
  have c1 : ContinuousAt (fderiv ℝ Γ) x := d1.continuousAt
  have c2 : ContinuousAt (fderiv ℝ (fderiv ℝ Γ)) x := (d1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have cx : ContinuousAt (fun z => crossOf (fderiv ℝ Γ z)) x := crossOf_contDiff.continuous.continuousAt.comp c1
  have cn : ContinuousAt (fun z => unitCross (fderiv ℝ Γ z)) x := (cx.norm.inv₀ (norm_ne_zero_iff.mpr (crossOf_ne_zero inj))).smul cx
  have a1 (v : Pl) : ContinuousAt (fun z => fderiv ℝ Γ z v) x := c1.clm_apply continuousAt_const
  have a2 (v v' : Pl) : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ Γ) z v v') x := (c2.clm_apply continuousAt_const).clm_apply continuousAt_const
  unfold secondTrace traceForm
  refine ContinuousAt.div ?_ ?_ (gram_ne_zero inj)
  · exact ((((a1 _).inner (a1 _)).mul (cn.inner (a2 _ _))).add (((a1 _).inner (a1 _)).mul (cn.inner (a2 _ _)))).sub ((continuousAt_const.mul ((a1 _).inner (a1 _))).mul (cn.inner (a2 _ _)))
  · exact (((a1 _).inner (a1 _)).mul ((a1 _).inner (a1 _))).sub (((a1 _).inner (a1 _)).pow 2)

variable {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ}

/-- **The source at a limit point.** `q` is the source of `exists_source`. If `q` vanishes at points of `M` arbitrarily near `X`, then `q X = 0`. -/
theorem source_limit (hν : unitNormalOn M ν) (hG : ∀ E D x, surfaceChart M E D x → x ∈ interior D → ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x) (hr : ∀ X ∈ M, 0 < r X) {q : ExteriorAmbient → ℝ}
    (hq : ∀ X E x s, IsSignedChart M ν X E x s → q X = graphTrace β ν w E x s * (Ω X * r X ^ 2)) (h0 : ∀ X, (¬∃ E x s, IsSignedChart M ν X E x s) → q X = 0) {X : ExteriorAmbient} (h : ∃ᶠ Y in 𝓝[M] X, q Y = 0) : q X = 0 := by
  by_cases ch : ∃ E x s, IsSignedChart M ν X E x s
  swap
  · exact h0 X ch
  obtain ⟨E, x, s, sc⟩ := ch
  obtain ⟨⟨D, c, hx⟩, rfl, hs, hνx⟩ := id sc
  have nh : 𝓝[D] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨s', hs', near⟩ := sign_near hν c
  have near1 := c.nearby
  have mp := c.nhds
  rw [nh] at near near1 mp
  rw [← mp, frequently_map] at h
  have cG := hG E D x c hx
  have fr : ∃ᶠ z in 𝓝 x, secondTrace (unitCross (fderiv ℝ (graphOver β ν w ∘ E) z)) (graphOver β ν w ∘ E) z = 0 := by
    refine (h.and_eventually ((near.and near1).and (isOpen_interior.mem_nhds hx))).mono fun z hz => ?_
    obtain ⟨z0, ⟨z1, z2⟩, z3⟩ := hz
    have k := hq (E z) E z s' ⟨⟨D, z2, z3⟩, rfl, hs', z1⟩
    rw [z0, graphTrace, trace_smul] at k
    have w0 : Ω (E z) * r (E z) ^ 2 ≠ 0 := (mul_pos (Real.exp_pos _) (pow_pos (hr _ (chart_point z2)) 2)).ne'
    have s0 : s' ≠ 0 := fun e => by rw [e, abs_zero] at hs'; exact zero_ne_one hs'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_right w0)).resolve_left s0
  have z : secondTrace (unitCross (fderiv ℝ (graphOver β ν w ∘ E) x)) (graphOver β ν w ∘ E) x = 0 := by
    by_cases inj : Injective (fderiv ℝ (graphOver β ν w ∘ E) x)
    · by_contra ne
      exact fr (((trace_continuousAt cG inj).eventually_ne ne).mono fun z hz => hz)
    · have c0 : unitCross (fderiv ℝ (graphOver β ν w ∘ E) x) = 0 := by
        by_contra ne
        refine inj (injective_of_cross fun z => ne ?_)
        rw [unitCross, z, smul_zero]
      rw [c0, ← zero_smul ℝ (0 : ExteriorAmbient), trace_smul, zero_mul]
  rw [hq _ E x s sc, graphTrace, trace_smul, z, mul_zero, zero_mul]


end Steklov.Realization.Analytic
