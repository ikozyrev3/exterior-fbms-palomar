module

public import SteklovLean.Realization.Finite.DoublingAngle
public import SteklovLean.Realization.Nonlinear.NormalJet

@[expose] public section

/-! **lem:nonlinear, the first assertion: transfer to arbitrary charts.** `auxiliaryGraphs M τ c` (lem:auxgraph(2)) gives at every point of `M` one chart in which the auxiliary graphs are immersed, exterior and orthogonal to the
sphere. `auxiliaryGraphs.transfer`: the same holds in every immersed chart `E` on a convex domain which runs in `M`. -/
noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The determinant of an endomorphism of the plane. -/
def planeDet (T : Plane →L[ℝ] Plane) : ℝ := (T (1, 0)).1 * (T (0, 1)).2 - (T (1, 0)).2 * (T (0, 1)).1

theorem crossOf_comp_linear (A : Plane →L[ℝ] ExteriorAmbient) (T : Plane →L[ℝ] Plane) : crossOf (A.comp T) = planeDet T • crossOf A := by
  have k (v : Plane) : A v = v.1 • A (1, 0) + v.2 • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  refine ext_inner_left ℝ fun x => ?_
  rw [inner_smul_right, crossOf_sp, crossOf_sp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, k (T (1, 0)), k (T (0, 1))]
  simp only [tp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDet]
  ring

theorem unitCross_comp_linear (A : Plane →L[ℝ] ExteriorAmbient) {T : Plane →L[ℝ] Plane} {ε : ℝ} (hε : |ε| = 1) (h : 0 < ε * planeDet T) : unitCross (A.comp T) = ε • unitCross A := by
  have e : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have a : |planeDet T| = ε * planeDet T := by rw [← abs_of_pos h, abs_mul, hε, one_mul]
  have n : ε * planeDet T ≠ 0 := h.ne'
  have d : planeDet T = ε * (ε * planeDet T) := by rw [← mul_assoc, e, one_mul]
  rw [unitCross, crossOf_comp_linear, norm_smul, Real.norm_eq_abs, a, unitCross, smul_smul, smul_smul, mul_inv]
  congr 1
  calc (ε * planeDet T)⁻¹ * ‖crossOf A‖⁻¹ * planeDet T = (ε * planeDet T)⁻¹ * ‖crossOf A‖⁻¹ * (ε * (ε * planeDet T)) := by rw [← d]
    _ = ((ε * planeDet T)⁻¹ * (ε * planeDet T)) * (ε * ‖crossOf A‖⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ n, one_mul]

/-- **The transition map** from a chart `E` running in `M` to a chart `Φ` of `M`. -/
theorem exists_transition {M : Set ExteriorAmbient} {Φ E : Plane → ExteriorAmbient} {D D' : Set Plane} {y p : Plane} (ch : surfaceChart M Φ D y) (hE : ContDiffAt ℝ 2 E p) (e : Φ y = E p) (mem : p ∈ D')
    (into : ∀ᶠ q in 𝓝[D'] p, E q ∈ M) : ∃ T : Plane → Plane, ContDiffAt ℝ 2 T p ∧ T p = y ∧ (∀ᶠ q in 𝓝[D'] p, E q = Φ (T q)) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ Φ y).toLinearMap (LinearMap.ker_eq_bot.mpr ch.inj)
  let L' : ExteriorAmbient →L[ℝ] Plane := LinearMap.toContinuousLinearMap L
  have hL' (v : Plane) : L' (fderiv ℝ Φ y v) = v := LinearMap.congr_fun hL v
  have sm : ContDiffAt ℝ 2 (fun z => L' (Φ z)) y := L'.contDiff.contDiffAt.comp y ch.smooth
  have dv : HasFDerivAt (fun z => L' (Φ z)) ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) y := by
    have := L'.hasFDerivAt.comp y (ch.smooth.differentiableAt (by norm_num)).hasFDerivAt
    exact this.congr_fderiv (ContinuousLinearMap.ext hL')
  let g := sm.localInverse dv (by norm_num)
  have g1 : ∀ᶠ z in 𝓝 y, g (L' (Φ z)) = z := (sm.hasStrictFDerivAt' dv (by norm_num)).eventually_left_inverse
  have g2 : ContDiffAt ℝ 2 g (L' (Φ y)) := sm.to_localInverse dv (by norm_num)
  obtain ⟨U, hU1, hU2, hU3⟩ := _root_.mem_nhds_iff.mp g1
  have img : Φ '' (D ∩ U) ∈ 𝓝[M] (Φ y) := by
    rw [← ch.nhds]
    exact image_mem_map (inter_mem_nhdsWithin D (hU2.mem_nhds hU3))
  refine ⟨fun q => g (L' (E q)), ?_, ?_, ?_⟩
  · refine ContDiffAt.comp p (by rw [← e]; exact g2) (L'.contDiff.contDiffAt.comp p hE)
  · change g (L' (E p)) = y
    rw [← e]
    exact g1.self_of_nhds
  · have t : Tendsto E (𝓝[D'] p) (𝓝[M] (Φ y)) := tendsto_nhdsWithin_iff.mpr ⟨by rw [e]; exact hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, into⟩
    filter_upwards [t.eventually img] with q hq'
    obtain ⟨z, hz', hq⟩ := hq'
    have hz := hz'.2
    rw [← hq, show g (L' (Φ z)) = z from hU1 hz]

/-- **The auxiliary graphs in an arbitrary chart.** `E` is immersed at `p` and maps the convex set `D'` near `p` into `M`. Then the auxiliary graph of `u` with `|u| ≤ cτ`, `|du| ≤ c` is immersed at `p`, exterior over exterior points, stays on the
sphere over its points, and there it is orthogonal to the sphere if `du(ν) = 0` for `dE(ν) = -E`. -/
theorem _root_.SteklovLean.Realization.Finite.StackOuter.auxiliaryGraphs.transfer {M : Set ExteriorAmbient} {τ c : ℝ} (aux : auxiliaryGraphs M τ c) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β)
    (smooth : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {E : Plane → ExteriorAmbient} {D' : Set Plane} {p : Plane} (hE : ContDiffAt ℝ 2 E p) (inj : Injective (fderiv ℝ E p)) (cv : Convex ℝ D') (fat : (interior D').Nonempty) (mem : p ∈ D')
    (into : ∀ᶠ q in 𝓝[D'] p, E q ∈ M) {s : ℝ} (hs : |s| = 1) {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ} (du : HasFDerivWithinAt u u' D' p) (ph : (E p, (Ω (E p))⁻¹ • s • unitCross (fderiv ℝ E p)) ∈ V)
    (sl : ∀ v, |u' v| ≤ c * ‖fderiv ℝ E p v‖) (h1 : |u p| < η) (h2 : |u p| ≤ c * τ) :
    let Γ := auxiliaryChartGraph β E (fun z => s • unitCross (fderiv ℝ E z)) u
    ∃ G' : Plane →L[ℝ] ExteriorAmbient, HasFDerivWithinAt Γ G' D' p ∧ Injective G' ∧ (1 < ‖E p‖ → 1 < ‖Γ p‖) ∧
      (‖E p‖ = 1 → ‖Γ p‖ = 1 ∧ ∃ ν : Plane, fderiv ℝ E p ν = -E p ∧ (u' ν = 0 → ∃ l : ℝ, |l| ≤ 1 / 2 ∧ G' ν = (1 - l) • -Γ p)) := by
  intro Γ
  obtain ⟨Φ, D, y, ch, e, main⟩ := aux fl smooth (E p) (into.self_of_nhdsWithin mem)
  obtain ⟨T, hT, Ty, hET⟩ := exists_transition ch hE e mem into
  have ud := uniqueDiffOn_convex cv fat
  have sT : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 T q := hT.eventually (by simp)
  have sE : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 E q := hE.eventually (by simp)
  have sΦ : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 Φ (T q) := hT.continuousAt.tendsto.eventually (by rw [Ty]; exact ch.smooth.eventually (by simp))
  -- the derivatives of the charts
  have dd : ∀ᶠ q in 𝓝[D'] p, fderiv ℝ E q = (fderiv ℝ Φ (T q)).comp (fderiv ℝ T q) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr hET, self_mem_nhdsWithin, nhdsWithin_le_nhds sT, nhdsWithin_le_nhds sE, nhdsWithin_le_nhds sΦ] with q a1 a2 a3 a4 a5
    have b1 : HasFDerivWithinAt E (fderiv ℝ E q) D' q := (a4.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    have b2 : HasFDerivAt (fun q => Φ (T q)) ((fderiv ℝ Φ (T q)).comp (fderiv ℝ T q)) q := (a5.differentiableAt (by norm_num)).hasFDerivAt.comp q (a3.differentiableAt (by norm_num)).hasFDerivAt
    exact (ud q a2).eq b1 (b2.hasFDerivWithinAt.congr_of_eventuallyEq a1 (a1.self_of_nhdsWithin a2))
  have d0 : fderiv ℝ E p = (fderiv ℝ Φ y).comp (fderiv ℝ T p) := by
    have := dd.self_of_nhdsWithin mem
    rwa [Ty] at this
  have iT : Injective (fderiv ℝ T p) := fun v w h => inj (by rw [d0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h])
  let A : Plane ≃L[ℝ] Plane := (LinearEquiv.ofInjectiveEndo (fderiv ℝ T p).toLinearMap iT).toContinuousLinearEquiv
  have hA (v : Plane) : A v = fderiv ℝ T p v := rfl
  -- the sign of the normal
  have det0 : planeDet (fderiv ℝ T p) ≠ 0 := by
    intro h
    have := crossOf_ne_zero inj
    rw [d0, crossOf_comp_linear, h, zero_smul] at this
    exact this rfl
  obtain ⟨ε, hε, pos⟩ : ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * planeDet (fderiv ℝ T p) := by
    rcases lt_or_gt_of_ne det0 with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have cT : ContinuousAt (fderiv ℝ T) p := (hT.fderiv_right (m := 1) (by norm_num)).continuousAt
  have cd : ContinuousAt (fun q => ε * planeDet (fderiv ℝ T q)) p := by
    have k (v : Plane) : ContinuousAt (fun q => fderiv ℝ T q v) p := cT.clm_apply continuousAt_const
    unfold planeDet
    exact continuousAt_const.mul (((k _).fst.mul (k _).snd).sub ((k _).snd.mul (k _).fst))
  have nn : ∀ᶠ q in 𝓝[D'] p, unitCross (fderiv ℝ E q) = ε • unitCross (fderiv ℝ Φ (T q)) := by
    filter_upwards [dd, nhdsWithin_le_nhds (cd.eventually (lt_mem_nhds pos))] with q a1 a2
    rw [a1, unitCross_comp_linear _ hε a2]
  -- the graph as a function of the parameter and of the height
  have hsε : |s * ε| = 1 := by rw [abs_mul, hs, hε, one_mul]
  obtain ⟨n1, -, -⟩ := chart_normal ch.smooth ch.inj
  let H : Plane × ℝ → ExteriorAmbient := fun z => (β ((Φ z.1, (Ω (Φ z.1))⁻¹ • (s * ε) • unitCross (fderiv ℝ Φ z.1)), z.2)).1
  have ph' : (E p, (Ω (E p))⁻¹ • (s * ε) • unitCross (fderiv ℝ Φ y)) ∈ V := by
    have := nn.self_of_nhdsWithin mem
    rw [Ty] at this
    rwa [this, smul_smul s ε] at ph
  have dH : DifferentiableAt ℝ H (y, u p) := by
    have a1 : DifferentiableAt ℝ (fun z : Plane × ℝ => Φ z.1) (y, u p) := (ch.smooth.differentiableAt (by norm_num)).comp (y, u p) differentiableAt_fst
    have a2 : DifferentiableAt ℝ (fun z : Plane × ℝ => unitCross (fderiv ℝ Φ z.1)) (y, u p) :=
      DifferentiableAt.comp (g := fun z => unitCross (fderiv ℝ Φ z)) (f := Prod.fst) (y, u p) (n1.differentiableAt one_ne_zero) differentiableAt_fst
    have a3 : DifferentiableAt ℝ (fun z : Plane × ℝ => (Ω (Φ z.1))⁻¹) (y, u p) := DifferentiableAt.comp (g := fun x : ExteriorAmbient => (Ω x)⁻¹) (f := fun z : Plane × ℝ => Φ z.1) (y, u p) ((inverse_multiplier_smooth.differentiable (by simp)) (Φ y)) a1
    have tm : u p ∈ ball (0 : ℝ) η := by rwa [mem_ball, Real.dist_eq, sub_zero]
    have a4 : DifferentiableAt ℝ β ((Φ y, (Ω (Φ y))⁻¹ • (s * ε) • unitCross (fderiv ℝ Φ y)), u p) :=
      (smooth.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨by rw [e]; exact ph', tm⟩)).differentiableAt (by simp)
    exact differentiableAt_fst.comp (y, u p) (DifferentiableAt.comp (y, u p) a4 ((a1.prodMk (a3.smul (a2.const_smul (s * ε)))).prodMk differentiableAt_snd))
  -- the affine height with the same 1-jet in the chart `Φ`
  let w : Plane → ℝ := fun z => u p + u' (A.symm (z - y))
  have dw : HasFDerivAt w (u'.comp (A.symm : Plane →L[ℝ] Plane)) y := by
    have := HasFDerivAt.comp (g := u'.comp (A.symm : Plane →L[ℝ] Plane)) (f := fun z => z - y) y (u'.comp (A.symm : Plane →L[ℝ] Plane)).hasFDerivAt ((hasFDerivAt_id y).sub_const y)
    exact (this.const_add (u p)).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have wy : w y = u p := by simp [w]
  obtain ⟨G, g1, g2, -, g4, g5⟩ := main (s := s * ε) hsε dw.hasFDerivWithinAt ph' (fun v => by
    have := sl (A.symm v)
    rwa [d0, ContinuousLinearMap.comp_apply, ← hA, A.apply_symm_apply] at this) (by rwa [wy]) (by rwa [wy])
  have G1 : G = (fderiv ℝ H (y, u p)).comp ((ContinuousLinearMap.id ℝ Plane).prod (u'.comp (A.symm : Plane →L[ℝ] Plane))) := by
    have dH' : HasFDerivAt H (fderiv ℝ H (y, u p)) (y, w y) := by rw [wy]; exact dH.hasFDerivAt
    have k := HasFDerivAt.comp (g := H) (f := fun z => (z, w z)) y dH' ((hasFDerivAt_id y).prodMk dw)
    exact ((uniqueDiffOn_convex ch.convex ch.fat) y ch.mem).eq g1 k.hasFDerivWithinAt
  have Γe : ∀ᶠ q in 𝓝[D'] p, Γ q = H (T q, u q) := by
    filter_upwards [hET, nn] with q a1 a2
    change (β ((E q, (Ω (E q))⁻¹ • s • unitCross (fderiv ℝ E q)), u q)).1 = _
    rw [a2, a1, smul_smul s ε]
  have Γp : Γ p = auxiliaryChartGraph β Φ (fun z => (s * ε) • unitCross (fderiv ℝ Φ z)) w y := by
    rw [Γe.self_of_nhdsWithin mem, Ty]
    change _ = (β ((Φ y, (Ω (Φ y))⁻¹ • (s * ε) • unitCross (fderiv ℝ Φ y)), w y)).1
    rw [wy]
  refine ⟨G.comp (A : Plane →L[ℝ] Plane), ?_, g2.comp A.injective, fun h => by rw [Γp]; exact g4 h, fun h => ?_⟩
  · have dH' : HasFDerivAt H (fderiv ℝ H (y, u p)) (T p, u p) := by rw [Ty]; exact dH.hasFDerivAt
    have := dH'.comp_hasFDerivWithinAt p ((hT.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.prodMk du)
    refine (this.congr_of_eventuallyEq Γe (Γe.self_of_nhdsWithin mem)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    rw [G1]
    change fderiv ℝ H (y, u p) (fderiv ℝ T p v, u' v) = fderiv ℝ H (y, u p) (A v, u' (A.symm (A v)))
    rw [A.symm_apply_apply, hA]
  · obtain ⟨k1, ν, k2, k3⟩ := g5 h
    refine ⟨by rw [Γp]; exact k1, A.symm ν, ?_, fun h0 => ?_⟩
    · rw [d0, ContinuousLinearMap.comp_apply, ← hA, A.apply_symm_apply, k2]
    · obtain ⟨l, l1, l2⟩ := k3 h0
      refine ⟨l, l1, ?_⟩
      rw [Γp, ← l2]
      exact congrArg G (A.apply_symm_apply ν)


end Steklov.Realization.Nonlinear
