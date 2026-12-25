module

public import SteklovLean.Realization.Flux.CoreAssembly
public import SteklovLean.Realization.Nonlinear.CutGlue
public import SteklovLean.Realization.Nonlinear.CutMatching
public import SteklovLean.Realization.Nonlinear.CutOperator
public import SteklovLean.Realization.Nonlinear.CutSides
public import SteklovLean.Realization.Nonlinear.GraphTransverse
public import SteklovLean.Realization.Nonlinear.StraightRegion

@[expose] public section

/-! **The glued height of a minimal graph is `C²` across the cut.** The heights on the two sides have the same value and the same conormal derivative on the cut, and their auxiliary graphs have mean curvature zero next to the cut. Then the glued height is
of class `C²`. This replaces the iteration in the closed space of global heights in the proof of prop:projected: the fixed point itself satisfies the equation on both sides. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "⟪" x ", " y "⟫" => inner ℝ x y
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem continuousAt_mean {Y : Pl → ExteriorAmbient} {p : Pl} (hY : ContDiffAt ℝ 2 Y p) (hg : 0 < gdet (surfaceEntries Y p)) : ContinuousAt (fun x => mean (surfaceEntries Y x)) p := by
  have cl (k : Fin 3) (j : Fin 5) : ContinuousAt (fun x => surfaceEntries Y x (.inl (k, j))) p := by
    have e : (fun x => surfaceEntries Y x (.inl (k, j))) = fun x => vjet Y x j.succ k := funext fun x => jetOf_eq_vjet Y k j.succ x
    rw [e]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).comp (continuousAt_vjet hY j.succ)
  have cd (i j : Fin 5) : ContinuousAt (fun x => Jets.dot (surfaceEntries Y x) i j) p := (((cl _ _).mul (cl _ _)).add ((cl _ _).mul (cl _ _))).add ((cl _ _).mul (cl _ _))
  have cg : ContinuousAt (fun x => gdet (surfaceEntries Y x)) p := ((cd _ _).mul (cd _ _)).sub ((cd _ _).mul (cd _ _))
  have ci := cg.inv₀ hg.ne'
  have ct (i : Fin 5) : ContinuousAt (fun x => trip (surfaceEntries Y x) i) p :=
    (((cl _ _).mul (((cl _ _).mul (cl _ _)).sub ((cl _ _).mul (cl _ _)))).add ((cl _ _).mul (((cl _ _).mul (cl _ _)).sub ((cl _ _).mul (cl _ _))))).add ((cl _ _).mul (((cl _ _).mul (cl _ _)).sub ((cl _ _).mul (cl _ _))))
  have cs (i : Fin 5) : ContinuousAt (fun x => sff (surfaceEntries Y x) i) p := (ct i).mul (cg.sqrt.inv₀ (Real.sqrt_pos.mpr hg).ne')
  exact ((((cd _ _).mul ci).mul (cs _)).add (continuousAt_const.mul ((((cd _ _).mul ci).neg).mul (cs _)))).add (((cd _ _).mul ci).mul (cs _))

/-- The unit normal in new coordinates, for both orientations. -/
theorem chartNormal_comp_sign {X : Pl → ExteriorAmbient} {ψ : Pl → Pl} {v : Pl} {s : ℝ} (hs : |s| = 1) (hX : DifferentiableAt ℝ X (ψ v)) (hψ : DifferentiableAt ℝ ψ v) (hJ : 0 < s * planeJac ψ v) :
    chartNormal (fun v => X (ψ v)) v = s • chartNormal X (ψ v) := by
  have a : |planeJac ψ v| = s * planeJac ψ v := by rw [← abs_of_pos hJ, abs_mul, hs, one_mul]
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have j0 : planeJac ψ v ≠ 0 := fun z => by rw [z, mul_zero] at hJ; exact lt_irrefl _ hJ
  have s0 : s ≠ 0 := fun z => by rw [z, zero_mul] at hJ; exact lt_irrefl _ hJ
  rw [chartNormal, chartNormal, unitCross, unitCross, crossOf_comp hX hψ, norm_smul, Real.norm_eq_abs, a, smul_smul, smul_smul]
  congr 1
  rw [mul_inv, mul_inv, show s⁻¹ = s from inv_eq_of_mul_eq_one_left ss]
  field_simp

/-- **The auxiliary graph in new coordinates**, for both orientations; the height changes its sign with the normal. -/
theorem graph_comp_sign {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {x n : ExteriorAmbient} (h1 : 1 ≤ ‖x‖) (hn : ‖n‖ = 1) {s t : ℝ} (hs : |s| = 1)
    (ht : |t| < η) : (β ((x, (Ω x)⁻¹ • s • n), s * t)).1 = (β ((x, (Ω x)⁻¹ • n), t)).1 ∧ (β ((x, (Ω x)⁻¹ • s • n), s * t)).2 = s • (β ((x, (Ω x)⁻¹ • n), t)).2 := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · simp only [one_smul, one_mul, and_self]
  · have e : ((x, (Ω x)⁻¹ • (-1 : ℝ) • n) : Phase) = rev (x, (Ω x)⁻¹ • n) := by rw [rev_apply, neg_one_smul, smul_neg]
    rw [e, neg_one_mul, flow_reverse fl (hV _ _ h1 hn) (by rw [← e]; exact hV _ _ h1 (by rw [neg_one_smul, norm_neg, hn])) (by rwa [abs_neg]), neg_neg, neg_one_smul]
    exact ⟨rfl, rfl⟩

/-- Heights with the same jet of order one have graphs with the same first derivative. -/
theorem graph_first {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {X : Pl → ExteriorAmbient} {x : Pl} (hX : ContDiffAt ℝ 3 X x) (inj : Injective (fderiv ℝ X x))
    (hV : (X x, (Ω (X x))⁻¹ • chartNormal X x) ∈ V) {F G : Pl → ℝ} (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) (hη : |F x| < η) (v0 : F x = G x) (v1 : fderiv ℝ F x = fderiv ℝ G x) :
    fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) F) x = fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) G) x := by
  have hP : DifferentiableAt ℝ (fun q => ((X q, (Ω (X q))⁻¹ • chartNormal X q) : Phase)) x :=
    (hX.differentiableAt (by norm_num)).prodMk (((inverse_multiplier_smooth.differentiable (by simp)).differentiableAt.comp x (hX.differentiableAt (by norm_num))).smul ((chartNormal_contDiffAt hX inj).differentiableAt (by norm_num)))
  have dβ := ((hβ.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds (show ((X x, (Ω (X x))⁻¹ • chartNormal X x), F x) ∈ V ×ˢ ball (0 : ℝ) η from ⟨hV, by simpa using hη⟩))).differentiableAt (by simp)).hasFDerivAt
  have a := (ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient).hasFDerivAt.comp x (HasFDerivAt.comp x (g := β) dβ (hP.hasFDerivAt.prodMk (hF.differentiableAt (by norm_num)).hasFDerivAt))
  have b := (ContinuousLinearMap.fst ℝ ExteriorAmbient ExteriorAmbient).hasFDerivAt.comp x (HasFDerivAt.comp x (g := β) (by rw [← v0]; exact dβ) (hP.hasFDerivAt.prodMk (hG.differentiableAt (by norm_num)).hasFDerivAt))
  rw [← v1] at b
  exact a.fderiv.trans b.fderiv.symm

/-- **The glued height is `C²` across the cut** if both graphs have mean curvature zero next to the cut. -/
theorem curvature_glue {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {N Zc : Pl → ExteriorAmbient} {g : Pl → Pl} {s S : ℝ} {p : Pl} (p0 : p.1 = 0) (hs : |s| = 1) (C : CutCoordinates g s S p) (eqv : ∀ᶠ x in 𝓝 p, N (g x) = Zc x) (hN : ContDiffAt ℝ 3 N (g p)) (inj : Injective (fderiv ℝ N (g p)))
    (h1 : ∀ᶠ x in 𝓝 p, 1 ≤ ‖Zc x‖) {U E v G w : Pl → ℝ} (hE : ContDiffAt ℝ 2 E (g p)) (EU : ∀ᶠ y in 𝓝 (g p), s * y.1 ≤ S → E y = U y) (hG : ContDiffAt ℝ 2 G p) (Gv : ∀ᶠ x in 𝓝 p, 0 ≤ x.1 → G x = v x)
    (con : ∀ᶠ x in 𝓝 p, x.1 = 0 → conormal (surfaceEntries N (g x)) (vjet E (g x)) = conormal (surfaceEntries Zc x) (vjet G x))
    (small : |E (g p)| < η) (i1' : Injective (fderiv ℝ (auxiliaryChartGraph β Zc (chartNormal Zc) fun x => s * E (g x)) p))
    (i2' : ∀ v, fderiv ℝ (auxiliaryChartGraph β Zc (chartNormal Zc) fun x => s * E (g x)) p v ≠ (β ((Zc p, (Ω (Zc p))⁻¹ • chartNormal Zc p), s * E (g p))).2)
    (eN : ∀ᶠ x in 𝓝 p, x.1 < 0 → mean (surfaceEntries (auxiliaryChartGraph β N (chartNormal N) U) (g x)) = 0) (eZ : ∀ᶠ x in 𝓝 p, 0 < x.1 → |v x| < η → Injective (fderiv ℝ (auxiliaryChartGraph β Zc (chartNormal Zc) v) x) → mean (surfaceEntries (auxiliaryChartGraph β Zc (chartNormal Zc) v) x) = 0)
    (wN : ∀ᶠ x in 𝓝 p, x.1 ≤ 0 → w x = s * U (g x)) (wZ : ∀ᶠ x in 𝓝 p, 0 ≤ x.1 → w x = v x) : ContDiffAt ℝ 2 w p := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have cg : ContinuousAt g p := C.smooth.continuousAt
  have sg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 3 g x := C.smooth.eventually (by simp)
  have sN : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 3 N (g x) := cg.eventually (hN.eventually (by simp))
  have sE : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 E (g x) := cg.eventually (hE.eventually (by simp))
  have cr (Y : Pl → ExteriorAmbient) {q : Pl} (hY : ContDiffAt ℝ 2 Y q) : ContinuousAt (fun y => crossOf (fderiv ℝ Y y)) q :=
    crossOf_contDiff.continuous.continuousAt.comp (hY.fderiv_right (m := 1) (by norm_num)).continuousAt
  have iN : ∀ᶠ x in 𝓝 p, Injective (fderiv ℝ N (g x)) := cg.eventually (((cr N (hN.of_le (by norm_num))).eventually_ne (crossOf_ne_zero inj)).mono fun y hy => injective_of_cross hy)
  have eq' := eventually_eventually_nhds.mpr eqv
  have ent : ∀ᶠ x in 𝓝 p, surfaceEntries (fun x => N (g x)) x = surfaceEntries Zc x := eq'.mono fun x hx => surfaceEntries_congr hx
  have cho : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 3 Zc x := by
    filter_upwards [eq', sN, sg] with x h1 h2 h3 using (ContDiffAt.comp x h2 h3).congr_of_eventuallyEq (h1.mono fun _ h => h.symm)
  have iZ : ∀ᶠ x in 𝓝 p, Injective (fderiv ℝ Zc x) := by
    filter_upwards [eq', sN, sg, iN, C.jacobian] with x h1 h2 h3 h4 h5
    refine injective_of_cross ?_
    have e : fderiv ℝ Zc x = fderiv ℝ (fun x => N (g x)) x := (Filter.EventuallyEq.fderiv_eq h1).symm
    rw [e, crossOf_comp (h2.differentiableAt (by norm_num)) (h3.differentiableAt (by norm_num))]
    exact smul_ne_zero h5 (crossOf_ne_zero h4)
  have inside : ∀ᶠ x in 𝓝 p, x.1 ≤ 0 → s * (g x).1 ≤ S := by
    filter_upwards [C.inner, C.cut] with x h1 h2 h3
    rcases h3.lt_or_eq with h | h
    · exact (h1 h).le
    · rw [h2 h, ← mul_assoc, ss, one_mul]
  -- the orientation
  have sJ : ∀ᶠ x in 𝓝 p, 0 < s * planeJac g x := by
    have c := (C.smooth.fderiv_right (m := 2) (by norm_num)).continuousAt
    have c1 (w : Pl) : ContinuousAt (fun q => fderiv ℝ g q w) p := c.clm_apply continuousAt_const
    have cJ : ContinuousAt (fun x => s * planeJac g x) p := continuousAt_const.mul (((c1 _).fst.mul (c1 _).snd).sub ((c1 _).snd.mul (c1 _).fst))
    refine cJ.eventually (lt_mem_nhds ?_)
    have a := C.along.self_of_nhds p0
    have b := C.across.self_of_nhds
    simpa [planeJac, a] using b
  let F : Pl → ℝ := fun x => s * E (g x)
  have sF : ContDiffAt ℝ 2 F p := contDiffAt_const.mul (ContDiffAt.comp (g := E) p hE (C.smooth.of_le (by norm_num)))
  have jF (x : Pl) : vjet F x = s • vjet (fun x => E (g x)) x := vjet_smul_real s (fun x => E (g x)) x
  have cF2 := sF.eventually (by simp)
  have cG2 := hG.eventually (by simp)
  have wF : ∀ᶠ x in 𝓝 p, x.1 ≤ 0 → w x = F x := by
    filter_upwards [wN, inside, cg.eventually EU] with x h1 h2 h3 h4
    rw [h1 h4, ← h3 (h2 h4)]
  have wG : ∀ᶠ x in 𝓝 p, 0 ≤ x.1 → w x = G x := by
    filter_upwards [wZ, Gv] with x h1 h2 h3
    rw [h1 h3, h2 h3]
  have val : ∀ᶠ x in 𝓝 p, x.1 = 0 → F x = G x := by
    filter_upwards [wF, wG] with x h1 h2 h0 using (h1 h0.le).symm.trans (h2 h0.ge)
  have nor : ∀ᶠ x in 𝓝 p, x.1 = 0 → fderiv ℝ F x = fderiv ℝ G x := by
    filter_upwards [eventually_eventually_nhds.mpr val, cF2, cG2, con, ent, sN, sg, sE, iN, C.along, C.across, iZ] with x v0 f2 g2 h2 h3 h4 h5 h6 h7 h8 h9 h10 x0
    obtain ⟨O, sO, oO, xO⟩ := _root_.eventually_nhds_iff.mp v0
    have dF := f2.differentiableAt (by norm_num)
    have dG := g2.differentiableAt (by norm_num)
    have := cut_tangent_zero (H := fun y => F y - G y) oO (fun y hy h => sub_eq_zero.mpr (sO y hy h)) xO x0 (dF.sub dG)
    rw [fderiv_fun_sub dF dG] at this
    have t : fderiv ℝ F x (0, 1) = fderiv ℝ G x (0, 1) := sub_eq_zero.mp this
    have k := conormal_comp (X := N) (ψ := g) (u := E) (h4.differentiableAt (by norm_num)) (h5.differentiableAt (by norm_num)) (h6.differentiableAt (by norm_num)) (by rw [h8 x0]) (fun z => by rw [z, mul_zero] at h9; exact lt_irrefl _ h9)
      (by rw [h8 x0]; exact one_ne_zero) (gdet_chart_pos h7)
    have sg : (fderiv ℝ g x (1, 0)).1 / |(fderiv ℝ g x (1, 0)).1| = s := by
      have a1 : |(fderiv ℝ g x (1, 0)).1| = s * (fderiv ℝ g x (1, 0)).1 := by rw [← abs_of_pos h9, abs_mul, hs, one_mul]
      have a2 : (fderiv ℝ g x (1, 0)).1 ≠ 0 := fun z => by rw [z, mul_zero] at h9; exact lt_irrefl _ h9
      have a3 : s ≠ 0 := fun z => by rw [z, zero_mul] at ss; exact zero_ne_one ss
      rw [a1, div_eq_iff (mul_ne_zero a3 a2), ← mul_assoc, ss, one_mul]
    have c : conormal (surfaceEntries Zc x) (vjet F x) = conormal (surfaceEntries Zc x) (vjet G x) := by
      rw [← h2 x0, jF, conormal_smul, ← h3, k, sg, ← mul_assoc, ss, one_mul]
    change con1 (surfaceEntries Zc x) * fderiv ℝ F x (1, 0) + con2 (surfaceEntries Zc x) * fderiv ℝ F x (0, 1) = con1 (surfaceEntries Zc x) * fderiv ℝ G x (1, 0) + con2 (surfaceEntries Zc x) * fderiv ℝ G x (0, 1) at c
    rw [t] at c
    exact plane_clm_ext (mul_left_cancel₀ (Real.sqrt_pos.mpr (Analytic.Jets.i11_pos (gdet_chart_pos h10))).ne' (add_right_cancel c)) t
  have valp : F p = G p := by
    have a := wN.self_of_nhds p0.le
    have b := wZ.self_of_nhds p0.ge
    change s * E (g p) = G p
    rw [EU.self_of_nhds (inside.self_of_nhds p0.le), Gv.self_of_nhds p0.ge, ← a, b]
  let ΓN := auxiliaryChartGraph β N (chartNormal N) E
  let ΓF := auxiliaryChartGraph β Zc (chartNormal Zc) F
  let ΓG := auxiliaryChartGraph β Zc (chartNormal Zc) G
  have nN (q : Pl) (h : Injective (fderiv ℝ N q)) : ‖chartNormal N q‖ = 1 := unitCross_norm h
  have nZ (q : Pl) (h : Injective (fderiv ℝ Zc q)) : ‖chartNormal Zc q‖ = 1 := unitCross_norm h
  have smN : ∀ᶠ y in 𝓝 (g p), |E y| < η := hE.continuousAt.abs.eventually (gt_mem_nhds small)
  have smF : ∀ᶠ x in 𝓝 p, |F x| < η := (cg.eventually smN).mono fun x hx => by rwa [show |F x| = |E (g x)| by rw [abs_mul, hs, one_mul]]
  let bF : Pl → ExteriorAmbient := fun x => (β ((Zc x, (Ω (Zc x))⁻¹ • chartNormal Zc x), F x)).2
  have same : ∀ᶠ x in 𝓝 p, ΓF x = ΓN (g x) := by
    filter_upwards [eq', sN, sg, iN, sJ, h1, cg.eventually smN] with x h1 h2 h3 h4 h5 h6 h7
    have a : chartNormal Zc x = s • chartNormal N (g x) := by
      rw [← chartNormal_comp_sign hs (h2.differentiableAt (by norm_num)) (h3.differentiableAt (by norm_num)) h5, chartNormal, chartNormal, Filter.EventuallyEq.fderiv_eq h1]
    change (β ((Zc x, (Ω (Zc x))⁻¹ • chartNormal Zc x), s * E (g x))).1 = (β ((N (g x), (Ω (N (g x)))⁻¹ • chartNormal N (g x)), E (g x))).1
    rw [a, ← h1.self_of_nhds]
    exact (graph_comp_sign fl hV (by rw [h1.self_of_nhds]; exact h6) (nN _ h4) hs h7).1
  have cΓN : ContDiffAt ℝ 2 ΓN (g p) := by
    have k := SteklovLean.Realization.Flux.graph_regular fl hβ (s := 1) (W := univ) hN inj hE.contDiffWithinAt (by rw [one_smul]; exact hV _ _ (by rw [eqv.self_of_nhds]; exact h1.self_of_nhds) (nN _ inj)) small
    simp only [one_smul] at k
    exact contDiffWithinAt_univ.mp k
  have cΓ {H : Pl → ℝ} (hH : ContDiffAt ℝ 2 H p) (h : |H p| < η) : ContDiffAt ℝ 2 (auxiliaryChartGraph β Zc (chartNormal Zc) H) p := by
    have k := SteklovLean.Realization.Flux.graph_regular fl hβ (s := 1) (W := univ) cho.self_of_nhds iZ.self_of_nhds hH.contDiffWithinAt (by rw [one_smul]; exact hV _ _ h1.self_of_nhds (nZ _ iZ.self_of_nhds)) h
    simp only [one_smul] at k
    exact contDiffWithinAt_univ.mp k
  have cF := cΓ sF smF.self_of_nhds
  have cG := cΓ hG (by rw [← valp]; exact smF.self_of_nhds)
  -- the graph is immersed and transversal
  have same1 : ∀ᶠ x in 𝓝 p, ∀ᶠ y in 𝓝 x, ΓF y = ΓN (g y) := eventually_eventually_nhds.mpr same
  have iFp : Injective (fderiv ℝ ΓF p) := i1'
  have i1 : Injective (fderiv ℝ ΓN (g p)) := by
    refine injective_of_cross fun z => crossOf_ne_zero iFp ?_
    have e : fderiv ℝ ΓF p = fderiv ℝ (fun x => ΓN (g x)) p := Filter.EventuallyEq.fderiv_eq same1.self_of_nhds
    rw [e, crossOf_comp (cΓN.differentiableAt (by norm_num)) (C.smooth.differentiableAt (by norm_num)), z, smul_zero]
  have dN : ∀ᶠ x in 𝓝 p, Injective (fderiv ℝ ΓN (g x)) :=
    cg.eventually (((cr ΓN cΓN).eventually_ne (crossOf_ne_zero i1)).mono fun y hy => injective_of_cross hy)
  have sΓN : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 ΓN (g x) := cg.eventually (cΓN.eventually (by simp))
  have iF : ∀ᶠ x in 𝓝 p, Injective (fderiv ℝ ΓF x) := by
    filter_upwards [same1, sΓN, sg, dN, C.jacobian] with x h1 h2 h3 h4 h5
    refine injective_of_cross ?_
    have e : fderiv ℝ ΓF x = fderiv ℝ (fun x => ΓN (g x)) x := Filter.EventuallyEq.fderiv_eq h1
    rw [e, crossOf_comp (h2.differentiableAt (by norm_num)) (h3.differentiableAt (by norm_num))]
    exact smul_ne_zero h5 (crossOf_ne_zero h4)
  have cb : ContinuousAt bF p := by
    have cn := (chartNormal_contDiffAt cho.self_of_nhds iZ.self_of_nhds).continuousAt
    have cz := cho.self_of_nhds.continuousAt
    have cP : ContinuousAt (fun x => (((Zc x, (Ω (Zc x))⁻¹ • chartNormal Zc x) : Phase), F x)) p :=
      (cz.prodMk ((inverse_multiplier_smooth.continuous.continuousAt.comp cz).smul cn)).prodMk sF.continuousAt
    have mem : (((Zc p, (Ω (Zc p))⁻¹ • chartNormal Zc p) : Phase), F p) ∈ V ×ˢ ball (0 : ℝ) η := ⟨hV _ _ h1.self_of_nhds (nZ _ iZ.self_of_nhds), by simpa using smF.self_of_nhds⟩
    exact (ContinuousAt.comp_of_eq (hβ.continuousOn.continuousAt ((fl.2.1.prod isOpen_ball).mem_nhds mem)) cP rfl).snd
  have d0 : ⟪bF p, crossOf (fderiv ℝ ΓF p)⟫ ≠ 0 := fun z => by
    obtain ⟨v, hv⟩ := tangent_of_orthogonal iFp (unitCross_norm iFp) (fun v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v) (w := bF p) (by rw [real_inner_comm, unitCross, real_inner_smul_right, z, mul_zero])
    exact i2' v hv
  have dn : ∀ᶠ x in 𝓝 p, ⟪bF x, crossOf (fderiv ℝ ΓF x)⟫ ≠ 0 := (cb.inner (cr ΓF cF)).eventually_ne d0
  -- the equation on the two sides
  have meanF : ∀ᶠ x in 𝓝 p, x.1 < 0 → mean (surfaceEntries ΓF x) = 0 := by
    filter_upwards [same1, sΓN, sg, dN, C.jacobian, eN, C.inner, cg.eventually (eventually_eventually_nhds.mpr EU)] with x h1 h2 h3 h4 h5 h6 h7 h8 x0
    rw [surfaceEntries_congr h1]
    refine mean_zero_comp h2 (h3.of_le (by norm_num)) h5 h4 ?_
    have o : ∀ᶠ y : Pl in 𝓝 (g x), s * y.1 < S := (by fun_prop : ContinuousAt (fun y : Pl => s * y.1) (g x)).eventually (gt_mem_nhds (h7 x0))
    have k : ΓN =ᶠ[𝓝 (g x)] auxiliaryChartGraph β N (chartNormal N) U := by
      filter_upwards [h8, o] with y a b
      simp only [ΓN, auxiliaryChartGraph, a b.le]
    rw [surfaceEntries_congr k]
    exact h6 x0
  have iG : ∀ᶠ x in 𝓝 p, Injective (fderiv ℝ ΓG x) := by
    have e : fderiv ℝ ΓF p = fderiv ℝ ΓG p := graph_first fl hβ cho.self_of_nhds iZ.self_of_nhds (hV _ _ h1.self_of_nhds (nZ _ iZ.self_of_nhds)) sF hG smF.self_of_nhds valp (nor.self_of_nhds p0)
    exact ((cr ΓG cG).eventually_ne (crossOf_ne_zero (e ▸ iFp))).mono fun y hy => injective_of_cross hy
  have smG : ∀ᶠ x in 𝓝 p, |G x| < η := hG.continuousAt.abs.eventually (gt_mem_nhds (by have := smF.self_of_nhds; rwa [valp] at this))
  have meanG : ∀ᶠ x in 𝓝 p, 0 < x.1 → mean (surfaceEntries ΓG x) = 0 := by
    filter_upwards [eZ, eventually_eventually_nhds.mpr Gv, iG, smG] with x h1 h2 h3 h4 x0
    have k : ΓG =ᶠ[𝓝 x] auxiliaryChartGraph β Zc (chartNormal Zc) v := by
      filter_upwards [h2, (continuous_fst.continuousAt (x := x)).eventually (lt_mem_nhds x0)] with y a b
      simp only [ΓG, auxiliaryChartGraph, a (le_of_lt b)]
    rw [surfaceEntries_congr k]
    exact h1 x0 (by rwa [← h2.self_of_nhds x0.le]) (by rw [← k.fderiv_eq]; exact h3)
  refine contDiffAt_across_cut sF hG wF wG ?_ ?_
  · exact nor.mono fun x h x0 => congrArg (fun L : Pl →L[ℝ] ℝ => L (1, 0)) (h x0)
  · have sGF := cF.eventually (by simp)
    have sGG := cG.eventually (by simp)
    filter_upwards [eventually_eventually_nhds.mpr meanF, eventually_eventually_nhds.mpr meanG, cF2, cG2, sGF, sGG, iF, dn, cho, iZ, h1, smF] with x mF mG f2 g2 a1 a2 a3 a4 a5 a6 a7 a8 x0 v0 v1 v2 v2'
    obtain ⟨n1, n2⟩ := side_neBot x0
    -- the graphs have the same first derivative
    have gF : 0 < gdet (surfaceEntries ΓF x) := gdet_chart_pos a3
    have tr (v : Pl) : fderiv ℝ ΓF x v ≠ bF x := fun h => a4 (by rw [← h, crossOf_orthogonal])
    have phase := hV _ _ a7 (nZ _ a6)
    have gG : 0 < gdet (surfaceEntries ΓG x) := by
      have e : fderiv ℝ ΓF x = fderiv ℝ ΓG x := graph_first fl hβ a5 a6 phase f2 g2 a8 v0 v1
      exact gdet_chart_pos (e ▸ a3)
    have k1 : mean (surfaceEntries ΓF x) = 0 := equation_on_cut (S := {y | y.1 < 0}) (continuousAt_mean a1 gF) (q := fun _ => 0) continuousAt_const mF
    have k2 : mean (surfaceEntries ΓG x) = 0 := equation_on_cut (S := {y | 0 < y.1}) (continuousAt_mean a2 gG) (q := fun _ => 0) continuousAt_const mG
    exact graph_second fl hβ a5 a6 phase f2 g2 a8 v0 v1 v2 a3 tr (k1.trans k2.symm)


end Steklov.Realization.Nonlinear
