module

public import SteklovLean.Realization.Nonlinear.CornerExtension
public import SteklovLean.Realization.Nonlinear.CutMatching

@[expose] public section

/-! **The end points of a half cut.** A function which is `C²` at the interior points of the cut near an end point, and is `C²` up to the cut on both sides at the end point, is `C²` in the strip at the end point. -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

/-- Two functions which agree on one side of the line `{x₁ = 0}` have the same derivative at its points. -/
theorem fderiv_eq_of_side {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f h : Pl → W} {k : ℝ} (hk : k ≠ 0) {p : Pl} (p0 : p.1 = 0) (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p)
    (e : ∀ᶠ x in 𝓝 p, 0 ≤ k * x.1 → f x = h x) : fderiv ℝ f p = fderiv ℝ h p := by
  let A : Set Pl := {x | 0 ≤ k * x.1}
  have cv : Convex ℝ A := by
    intro x hx y hy a b ha hb _
    change 0 ≤ k * (a * x.1 + b * y.1)
    have : k * (a * x.1 + b * y.1) = a * (k * x.1) + b * (k * y.1) := by ring
    rw [this]; exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have ne : (interior A).Nonempty := by
    refine ⟨(k, 0), mem_interior.mpr ⟨{x | 0 < k * x.1}, fun x hx => show (0 : ℝ) ≤ k * x.1 from le_of_lt hx, isOpen_lt continuous_const (by fun_prop), ?_⟩⟩
    exact mul_self_pos.mpr hk
  have pA : p ∈ A := by change 0 ≤ k * p.1; rw [p0, mul_zero]
  have uq : UniqueDiffWithinAt ℝ A p := uniqueDiffWithinAt_convex cv ne (subset_closure pA)
  have ev : f =ᶠ[𝓝[A] p] h := by filter_upwards [nhdsWithin_le_nhds e, self_mem_nhdsWithin] with x a b using a b
  exact uq.eq hf.hasFDerivAt.hasFDerivWithinAt ((hh.hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq ev (ev.self_of_nhdsWithin pA))

/-- The same for two derivatives. -/
theorem jets_eq_of_side {f h : Pl → ℝ} {k : ℝ} (hk : k ≠ 0) {p : Pl} (p0 : p.1 = 0) (hf : ContDiffAt ℝ 2 f p) (hh : ContDiffAt ℝ 2 h p) (e : ∀ᶠ x in 𝓝 p, 0 ≤ k * x.1 → f x = h x) :
    f p = h p ∧ fderiv ℝ f p = fderiv ℝ h p ∧ fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ h) p := by
  have d {u : Pl → ℝ} (hu : ContDiffAt ℝ 2 u p) : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ u x := (hu.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have d2 {u : Pl → ℝ} (hu : ContDiffAt ℝ 2 u p) : DifferentiableAt ℝ (fderiv ℝ u) p := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e1 : ∀ᶠ x in 𝓝 p, 0 ≤ k * x.1 → fderiv ℝ f x = fderiv ℝ h x := by
    filter_upwards [eventually_eventually_nhds.mpr e, d hf, d hh] with x h1 h2 h3 h4
    rcases h4.lt_or_eq with q | q
    · refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [h1, (by fun_prop : ContinuousAt (fun y : Pl => k * y.1) x).eventually (lt_mem_nhds q)] with y a b using a (le_of_lt b)
    · exact fderiv_eq_of_side hk ((mul_eq_zero.mp q.symm).resolve_left hk) h2 h3 h1
  have z : 0 ≤ k * p.1 := by rw [p0, mul_zero]
  exact ⟨e.self_of_nhds z, e1.self_of_nhds z, fderiv_eq_of_side hk p0 (d2 hf) (d2 hh) e1⟩

/-- **The end points of a cut.** -/
theorem contDiffWithinAt_cut_end {w F G : Pl → ℝ} {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (hF : ContDiffAt ℝ 2 F (0, φ)) (hG : ContDiffAt ℝ 2 G (0, φ)) (wF : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| ≤ Real.pi / 2 → x.1 ≤ 0 → w x = F x)
    (wG : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| ≤ Real.pi / 2 → 0 ≤ x.1 → w x = G x) (inner : ∀ ψ : ℝ, |ψ| < Real.pi / 2 → ContDiffAt ℝ 2 w (0, ψ)) : ContDiffWithinAt ℝ 2 w {x | |x.2| ≤ Real.pi / 2} (0, φ) := by
  have hp := Real.pi_pos
  let E : Set Pl := {x | |x.2| < Real.pi / 2}
  have oE : IsOpen E := isOpen_lt (by fun_prop) continuous_const
  have jets : ∀ᶠ x in 𝓝 ((0, φ) : Pl), x ∈ E → x.1 = 0 → F x = G x ∧ fderiv ℝ F x = fderiv ℝ G x ∧ fderiv ℝ (fderiv ℝ F) x = fderiv ℝ (fderiv ℝ G) x := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp), eventually_eventually_nhds.mpr wF, eventually_eventually_nhds.mpr wG] with x h1 h2 h3 h4 xE x0
    have cw : ContDiffAt ℝ 2 w x := by have := inner x.2 xE; rwa [show ((0 : ℝ), x.2) = x from Prod.ext x0.symm rfl] at this
    have nE := oE.mem_nhds xE
    obtain ⟨a0, a1, a2⟩ := jets_eq_of_side (k := -1) (by norm_num) x0 cw h1 (by filter_upwards [h3, nE] with y a b c using a (le_of_lt b) (by linarith))
    obtain ⟨b0, b1, b2⟩ := jets_eq_of_side (k := 1) (by norm_num) x0 cw h2 (by filter_upwards [h4, nE] with y a b c using a (le_of_lt b) (by linarith))
    exact ⟨a0.symm.trans b0, a1.symm.trans b1, a2.symm.trans b2⟩
  refine contDiffWithinAt_across_cut oE hφ hF hG (Eventually.of_forall fun x xD x0 => ?_) wF wG (jets.mono fun x h a b => (h a b).1) (jets.mono fun x h a b => by rw [(h a b).2.1]) (jets.mono fun x h a b _ _ _ _ => by rw [(h a b).2.2])
  -- the interior points are dense in the cut
  have c : ContinuousWithinAt (fun t : ℝ => ((0, t * x.2) : Pl)) (Iio 1) 1 := by fun_prop
  have xe : ((0 : ℝ), (1 : ℝ) * x.2) = x := Prod.ext x0.symm (one_mul _)
  have m : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact ⟨zero_le_one, le_rfl⟩
  have k := (c.mono Ioo_subset_Iio_self).mem_closure m (t := E ∩ {y | y.1 = 0}) fun t ht => ⟨by
    change |t * x.2| < _
    rw [abs_mul, abs_of_pos ht.1]
    have xD' : |x.2| ≤ Real.pi / 2 := xD
    nlinarith [ht.1, ht.2, abs_nonneg x.2], rfl⟩
  rwa [xe] at k

/-- Extension of a function which is `C²` on the half strip on the side `ρ ≤ 0`. -/
theorem strip_extension_left {f : Pl → ℝ} {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (hf : ContDiffWithinAt ℝ 2 f {x | |x.2| ≤ Real.pi / 2} (0, φ)) :
    ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x : Pl, |x.2| ≤ Real.pi / 2 → x.1 ≤ 0 → E x = f x := by
  have r : ContDiff ℝ 2 (fun x : Pl => ((-x.1, x.2) : Pl)) := by fun_prop
  have h : ContDiffWithinAt ℝ 2 (fun x : Pl => f (-x.1, x.2)) cutStrip (0, φ) :=
    ContDiffWithinAt.comp (g := f) (0, φ) (by simpa using hf) r.contDiffAt.contDiffWithinAt fun x hx => hx.2
  obtain ⟨E, cE, eE⟩ := strip_extension hφ h
  refine ⟨fun x => E (-x.1, x.2), ContDiffAt.comp (g := E) (0, φ) (by simpa using cE) r.contDiffAt, fun x h1 h2 => ?_⟩
  have := eE (-x.1, x.2) ⟨show (0 : ℝ) ≤ -x.1 by linarith, h1⟩
  simpa using this


end Steklov.Realization.Nonlinear
