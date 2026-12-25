module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SteklovLean.Realization.Nonlinear.HalfSpaceExtension

@[expose] public section

/-! **thm:actualinverse, second assertion, one point of a cut.** In coordinates `(ρ, φ)` with the cut `ρ = 0`, a function which is `C²` up to the cut on both sides is `C²` across the cut, if the values and the
derivatives in the direction `ρ` agree and the equation determines the second derivative in the direction `ρ` from the other derivatives. The two sides are given by `C²` functions `F`, `G` near the point (`half_space_extension`). -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Steklov.Realization.Nonlinear
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

/-- A differentiable map which vanishes on the cut near `x` has vanishing derivative along the cut. -/
theorem cut_tangent_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : Pl → W} {U : Set Pl} (hU : IsOpen U) (z : ∀ x ∈ U, x.1 = 0 → H x = 0) {x : Pl} (hx : x ∈ U) (h0 : x.1 = 0)
    (d : DifferentiableAt ℝ H x) : fderiv ℝ H x (0, 1) = 0 := by
  have hc : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) x.2 := (hasDerivAt_const x.2 (0 : ℝ)).prodMk (hasDerivAt_id x.2)
  have ex : ((0 : ℝ), x.2) = x := Prod.ext h0.symm rfl
  have h1 : HasDerivAt (fun s : ℝ => H (0, s)) (fderiv ℝ H x (0, 1)) x.2 := HasFDerivAt.comp_hasDerivAt x.2 (l := H) (by rw [ex]; exact d.hasFDerivAt) hc
  have h2 : (fun s : ℝ => H (0, s)) =ᶠ[𝓝 x.2] fun _ => 0 := by
    have : ∀ᶠ s in 𝓝 x.2, ((0 : ℝ), s) ∈ U := hc.continuousAt.eventually (by change ∀ᶠ y in 𝓝 ((0 : ℝ), x.2), y ∈ U; rw [ex]; exact hU.mem_nhds hx)
    exact this.mono fun s hs => z _ hs rfl
  exact h1.unique ((hasDerivAt_const x.2 (0 : W)).congr_of_eventuallyEq h2)

theorem plane_clm_ext {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {A B : Pl →L[ℝ] W} (h1 : A (1, 0) = B (1, 0)) (h2 : A (0, 1) = B (0, 1)) : A = B := by
  ext <;> simpa

/-- **Two functions with the same value and normal derivative on the cut, which satisfy the same equation, have the same jet of order two.** -/
theorem cut_jets {F G : Pl → ℝ} {U : Set Pl} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hG : ContDiffOn ℝ 2 G U) (val : ∀ x ∈ U, x.1 = 0 → F x = G x)
    (nor : ∀ x ∈ U, x.1 = 0 → fderiv ℝ F x (1, 0) = fderiv ℝ G x (1, 0))
    (eq : ∀ x ∈ U, x.1 = 0 → F x = G x → fderiv ℝ F x = fderiv ℝ G x → (∀ v, fderiv ℝ (fderiv ℝ F) x (0, 1) v = fderiv ℝ (fderiv ℝ G) x (0, 1) v) →
      (∀ v, fderiv ℝ (fderiv ℝ F) x v (0, 1) = fderiv ℝ (fderiv ℝ G) x v (0, 1)) → fderiv ℝ (fderiv ℝ F) x (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ G) x (1, 0) (1, 0)) :
    ∀ x ∈ U, x.1 = 0 → F x = G x ∧ fderiv ℝ F x = fderiv ℝ G x ∧ fderiv ℝ (fderiv ℝ F) x = fderiv ℝ (fderiv ℝ G) x := by
  have cF (x) (hx : x ∈ U) : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
  have cG (x) (hx : x ∈ U) : ContDiffAt ℝ 2 G x := hG.contDiffAt (hU.mem_nhds hx)
  have dF (x) (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ F) x := ((cF x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dG (x) (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ G) x := ((cG x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have first (x) (hx : x ∈ U) (h0 : x.1 = 0) : fderiv ℝ F x = fderiv ℝ G x := by
    refine plane_clm_ext (nor x hx h0) ?_
    have a := (cF x hx).differentiableAt (by norm_num)
    have b := (cG x hx).differentiableAt (by norm_num)
    have := cut_tangent_zero (H := fun y => F y - G y) hU (fun y hy h => sub_eq_zero.mpr (val y hy h)) hx h0 (a.sub b)
    rw [fderiv_fun_sub a b] at this
    exact sub_eq_zero.mp this
  intro x hx h0
  have tan : fderiv ℝ (fderiv ℝ F) x (0, 1) = fderiv ℝ (fderiv ℝ G) x (0, 1) := by
    have := cut_tangent_zero (H := fun y => fderiv ℝ F y - fderiv ℝ G y) hU (fun y hy h => sub_eq_zero.mpr (first y hy h)) hx h0 ((dF x hx).sub (dG x hx))
    rw [fderiv_fun_sub (dF x hx) (dG x hx)] at this
    exact sub_eq_zero.mp this
  have sF := (cF x hx).isSymmSndFDerivAt (by simp)
  have sG := (cG x hx).isSymmSndFDerivAt (by simp)
  have tan' (v : Pl) : fderiv ℝ (fderiv ℝ F) x v (0, 1) = fderiv ℝ (fderiv ℝ G) x v (0, 1) := by rw [sF v (0, 1), sG v (0, 1), tan]
  exact ⟨val x hx h0, first x hx h0, plane_clm_ext (plane_clm_ext (eq x hx h0 (val x hx h0) (first x hx h0) (fun v => by rw [tan]) tan') (tan' _)) tan⟩

/-- **A function is `C²` across the cut.** -/
theorem contDiffAt_across_cut {F G w : Pl → ℝ} {p : Pl} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (wF : ∀ᶠ x in 𝓝 p, x.1 ≤ 0 → w x = F x) (wG : ∀ᶠ x in 𝓝 p, 0 ≤ x.1 → w x = G x)
    (nor : ∀ᶠ x in 𝓝 p, x.1 = 0 → fderiv ℝ F x (1, 0) = fderiv ℝ G x (1, 0))
    (eq : ∀ᶠ x in 𝓝 p, x.1 = 0 → F x = G x → fderiv ℝ F x = fderiv ℝ G x → (∀ v, fderiv ℝ (fderiv ℝ F) x (0, 1) v = fderiv ℝ (fderiv ℝ G) x (0, 1) v) →
      (∀ v, fderiv ℝ (fderiv ℝ F) x v (0, 1) = fderiv ℝ (fderiv ℝ G) x v (0, 1)) → fderiv ℝ (fderiv ℝ F) x (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ G) x (1, 0) (1, 0)) :
    ContDiffAt ℝ 2 w p := by
  classical
  obtain ⟨U, sU, oU, pU⟩ := _root_.eventually_nhds_iff.mp ((hF.eventually (by simp)).and ((hG.eventually (by simp)).and (wF.and (wG.and (nor.and eq)))))
  have cF : ContDiffOn ℝ 2 F U := fun x hx => (sU x hx).1.contDiffWithinAt
  have cG : ContDiffOn ℝ 2 G U := fun x hx => (sU x hx).2.1.contDiffWithinAt
  have J := cut_jets oU cF cG (fun x hx h => ((sU x hx).2.2.1 h.le).symm.trans ((sU x hx).2.2.2.1 h.ge)) (fun x hx => (sU x hx).2.2.2.2.1) fun x hx => (sU x hx).2.2.2.2.2
  have cA : IsClosed {x : Pl | x.1 ≤ 0} := isClosed_le continuous_fst continuous_const
  have cB : IsClosed {x : Pl | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
  have tF := (cF.ftaylorSeriesWithin oU.uniqueDiffOn).mono (inter_subset_right (s := {x : Pl | x.1 ≤ 0}))
  have tG := (cG.ftaylorSeriesWithin oU.uniqueDiffOn).mono (inter_subset_right (s := {x : Pl | 0 ≤ x.1}))
  have T := glue_taylor (n := 2) cA cB (fun x _ => le_total x.1 0) tF tG fun x hx m hm => by
    have xU := hx.2
    obtain ⟨j0, j1, j2⟩ := J x xU (le_antisymm hx.1.1 hx.1.2)
    change iteratedFDerivWithin ℝ m F U x = iteratedFDerivWithin ℝ m G U x
    rw [iteratedFDerivWithin_of_isOpen m oU xU, iteratedFDerivWithin_of_isOpen m oU xU]
    ext v
    interval_cases m
    · simpa using j0
    · simp [iteratedFDeriv_one_apply, j1]
    · simp [iteratedFDeriv_two_apply, j2]
  refine ((contDiffOn_of_taylor T).contDiffAt (oU.mem_nhds pU)).congr_of_eventuallyEq ?_
  filter_upwards [oU.mem_nhds pU] with x hx
  by_cases h : x.1 ≤ 0
  · simpa [h] using (sU x hx).2.2.1 h
  · simpa [h] using (sU x hx).2.2.2.1 (not_le.mp h).le

/-- **A function is `C²` across the cut up to the boundary of the domain `D`.** The conditions are needed only on an open set `E` whose points on the cut are dense in the points of `D` on the cut; so they are not needed at the end points
of the cut on the free boundary. -/
theorem contDiffWithinAt_across_cut {F G w : Pl → ℝ} {p : Pl} {D E : Set Pl} (hE : IsOpen E) (pD : p ∈ D) (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (dense : ∀ᶠ x in 𝓝 p, x ∈ D → x.1 = 0 → x ∈ closure (E ∩ {y | y.1 = 0})) (wF : ∀ᶠ x in 𝓝 p, x ∈ D → x.1 ≤ 0 → w x = F x) (wG : ∀ᶠ x in 𝓝 p, x ∈ D → 0 ≤ x.1 → w x = G x)
    (val : ∀ᶠ x in 𝓝 p, x ∈ E → x.1 = 0 → F x = G x) (nor : ∀ᶠ x in 𝓝 p, x ∈ E → x.1 = 0 → fderiv ℝ F x (1, 0) = fderiv ℝ G x (1, 0))
    (eq : ∀ᶠ x in 𝓝 p, x ∈ E → x.1 = 0 → F x = G x → fderiv ℝ F x = fderiv ℝ G x → (∀ v, fderiv ℝ (fderiv ℝ F) x (0, 1) v = fderiv ℝ (fderiv ℝ G) x (0, 1) v) →
      (∀ v, fderiv ℝ (fderiv ℝ F) x v (0, 1) = fderiv ℝ (fderiv ℝ G) x v (0, 1)) → fderiv ℝ (fderiv ℝ F) x (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ G) x (1, 0) (1, 0)) :
    ContDiffWithinAt ℝ 2 w D p := by
  classical
  obtain ⟨U, sU, oU, pU⟩ := _root_.eventually_nhds_iff.mp ((hF.eventually (by simp)).and ((hG.eventually (by simp)).and (dense.and (wF.and (wG.and (val.and (nor.and eq)))))))
  have cF : ContDiffOn ℝ 2 F U := fun x hx => (sU x hx).1.contDiffWithinAt
  have cG : ContDiffOn ℝ 2 G U := fun x hx => (sU x hx).2.1.contDiffWithinAt
  have J := cut_jets (hE.inter oU) (cF.mono inter_subset_right) (cG.mono inter_subset_right) (fun x hx => (sU x hx.2).2.2.2.2.2.1 hx.1) (fun x hx => (sU x hx.2).2.2.2.2.2.2.1 hx.1)
    fun x hx => (sU x hx.2).2.2.2.2.2.2.2 hx.1
  have J' (x) (hx : x ∈ D ∩ U) (h0 : x.1 = 0) : F x = G x ∧ fderiv ℝ F x = fderiv ℝ G x ∧ fderiv ℝ (fderiv ℝ F) x = fderiv ℝ (fderiv ℝ G) x := by
    have cl := (sU x hx.2).2.2.1 hx.1 h0
    haveI : (𝓝[E ∩ {y | y.1 = 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
    have ev : ∀ᶠ y in 𝓝[E ∩ {y | y.1 = 0}] x, F y = G y ∧ fderiv ℝ F y = fderiv ℝ G y ∧ fderiv ℝ (fderiv ℝ F) y = fderiv ℝ (fderiv ℝ G) y := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (oU.mem_nhds hx.2)] with y h1 h2 using J y ⟨h1.1, h2⟩ h1.2
    have lim {W : Type} [NormedAddCommGroup W] {f g : Pl → W} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝[E ∩ {y | y.1 = 0}] x, f y = g y) : f x = g x :=
      tendsto_nhds_unique ((hf.mono_left nhdsWithin_le_nhds).congr' h) (hg.mono_left nhdsWithin_le_nhds)
    have a := (sU x hx.2).1
    have b := (sU x hx.2).2.1
    have a1 := a.fderiv_right (m := 1) (by norm_num)
    have b1 := b.fderiv_right (m := 1) (by norm_num)
    exact ⟨lim a.continuousAt b.continuousAt (ev.mono fun _ h => h.1), lim a1.continuousAt b1.continuousAt (ev.mono fun _ h => h.2.1),
      lim (a1.fderiv_right (m := 0) (by norm_num)).continuousAt (b1.fderiv_right (m := 0) (by norm_num)).continuousAt (ev.mono fun _ h => h.2.2)⟩
  have cA : IsClosed {x : Pl | x.1 ≤ 0} := isClosed_le continuous_fst continuous_const
  have cB : IsClosed {x : Pl | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
  have tF := (cF.ftaylorSeriesWithin oU.uniqueDiffOn).mono (show {x : Pl | x.1 ≤ 0} ∩ (D ∩ U) ⊆ U from fun x hx => hx.2.2)
  have tG := (cG.ftaylorSeriesWithin oU.uniqueDiffOn).mono (show {x : Pl | 0 ≤ x.1} ∩ (D ∩ U) ⊆ U from fun x hx => hx.2.2)
  have T := glue_taylor (n := 2) cA cB (fun x _ => le_total x.1 0) tF tG fun x hx m hm => by
    have xU := hx.2.2
    obtain ⟨j0, j1, j2⟩ := J' x hx.2 (le_antisymm hx.1.1 hx.1.2)
    change iteratedFDerivWithin ℝ m F U x = iteratedFDerivWithin ℝ m G U x
    rw [iteratedFDerivWithin_of_isOpen m oU xU, iteratedFDerivWithin_of_isOpen m oU xU]
    ext v
    interval_cases m
    · simpa using j0
    · simp [iteratedFDeriv_one_apply, j1]
    · simp [iteratedFDeriv_two_apply, j2]
  have e : EqOn w (fun x => if x ∈ {x : Pl | x.1 ≤ 0} then F x else G x) (D ∩ U) := fun x hx => by
    by_cases h : x.1 ≤ 0
    · simpa [h] using (sU x hx.2).2.2.2.1 hx.1 h
    · simpa [h] using (sU x hx.2).2.2.2.2.1 hx.1 (not_le.mp h).le
  exact (((contDiffOn_of_taylor T).congr e) p ⟨pD, pU⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (oU.mem_nhds pU)))


end Steklov.Realization.Nonlinear
