module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import SteklovLean.Realization.Analytic.PatchActualJet
public import SteklovLean.Realization.Analytic.SheetCutoffGreen

@[expose] public section

/-! **Regularity up to the edge under a change of variables.** `RegularAt` asks for continuous partial derivatives up to the edge `t = a`. If it holds at all points near `p`, then `u` has a derivative in the
closed half-plane, and `u ∘ Φ` is again regular for a `C²` map `Φ` of the half-plane. If `Φ` keeps the edge and its normal direction, the Neumann condition is kept. -/
noncomputable section
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric
set_option autoImplicit false

section
variable {a : ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- The partial derivatives at an interior point. -/
theorem partials_interior (hp : a < p.1) (h : DifferentiableAt ℝ u p) : HasFDerivAt u (realCoordinateDifferential (radialD a u p) (angularD u p)) p := by
  have h1 := hasFDerivAt_partials h
  have l1 : HasDerivAt (fun t => u (t, p.2)) (partialD (1, 0) u p) p.1 := by
    have := (show HasFDerivAt u _ (p.1, p.2) from h1).comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact this.congr_deriv (by simp [realCoordinateDifferential])
  have l2 : HasDerivAt (fun θ => u (p.1, θ)) (partialD (0, 1) u p) p.2 := by
    have := (show HasFDerivAt u _ (p.1, p.2) from h1).comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact this.congr_deriv (by simp [realCoordinateDifferential])
  have e1 : radialD a u p = partialD (1, 0) u p := l1.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici a) p.1 hp.le)
  have e2 : angularD u p = partialD (0, 1) u p := l2.deriv
  rw [e1, e2]; exact h1

/-- **The derivative in the closed half-plane.** -/
theorem hasFDerivWithinAt_of_regular (hp : a ≤ p.1) (h : ∀ᶠ q in 𝓝 p, a ≤ q.1 → RegularAt a u q) :
    HasFDerivWithinAt u (realCoordinateDifferential (radialD a u p) (angularD u p)) {q | a ≤ q.1} p := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  let O : Set (ℝ × ℝ) := (Ioi a ×ˢ univ) ∩ ball p r
  have hO : IsOpen O := (isOpen_Ioi.prod isOpen_univ).inter isOpen_ball
  have cO : Convex ℝ O := ((convex_Ioi a).prod convex_univ).inter (convex_ball p r)
  have dense : {q : ℝ × ℝ | a ≤ q.1} ⊆ closure (Ioi a ×ˢ (univ : Set ℝ)) := by
    rw [closure_prod_eq, closure_Ioi, closure_univ]
    exact fun q hq => ⟨hq, mem_univ _⟩
  have sub : {q : ℝ × ℝ | a ≤ q.1} ∩ ball p r ⊆ closure O := by
    rintro q ⟨hq, hqb⟩
    change q ∈ closure ((Ioi a ×ˢ univ) ∩ ball p r)
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hqb, dense hq⟩
  have hreg := hb p (mem_ball_self hr) hp
  have dO (x) (hx : x ∈ O) : HasFDerivAt u (realCoordinateDifferential (radialD a u x) (angularD u x)) x :=
    partials_interior hx.1.1 (((hb x hx.2 (show a < x.1 from hx.1.1).le).interior hx.1.1).differentiableAt (by norm_num))
  -- a smaller ball, so that the closure stays in the region where `u` is regular
  let O' : Set (ℝ × ℝ) := (Ioi a ×ˢ univ) ∩ ball p (r / 2)
  have hO' : IsOpen O' := (isOpen_Ioi.prod isOpen_univ).inter isOpen_ball
  have cO' : Convex ℝ O' := ((convex_Ioi a).prod convex_univ).inter (convex_ball p (r / 2))
  have sO : O' ⊆ O := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have cl {y : ℝ × ℝ} (hy : y ∈ closure O') : a ≤ y.1 ∧ y ∈ ball p r := by
    refine ⟨closure_minimal (t := {q : ℝ × ℝ | a ≤ q.1}) (fun q hq => (show a < q.1 from hq.1.1).le) (isClosed_le continuous_const continuous_fst) hy, ?_⟩
    have : y ∈ closedBall p (r / 2) := closure_minimal (fun q hq => ball_subset_closedBall hq.2) isClosed_closedBall hy
    exact closedBall_subset_ball (by linarith) this
  have key := hasFDerivWithinAt_closure_of_tendsto_fderiv (f := u) (s := O') (x := p) (f' := realCoordinateDifferential (radialD a u p) (angularD u p))
    (fun x hx => (dO x (sO hx)).differentiableAt.differentiableWithinAt) cO' hO' (fun y hy => (hb y (cl hy).2 (cl hy).1).value.mono fun q hq => (show a < q.1 from hq.1.1).le) (by
      have c : Continuous fun x : ℝ × ℝ => realCoordinateDifferential x.1 x.2 := by unfold realCoordinateDifferential; fun_prop
      have t := (c.tendsto (radialD a u p, angularD u p)).comp (hreg.radial.tendsto.prodMk_nhds hreg.angular.tendsto)
      refine (t.mono_left (nhdsWithin_mono p fun q hq => (show a < q.1 from hq.1.1).le)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (dO x (sO hx)).fderiv.symm)
  have sub' : {q : ℝ × ℝ | a ≤ q.1} ∩ ball p (r / 2) ⊆ closure O' := by
    rintro q ⟨hq, hqb⟩
    change q ∈ closure ((Ioi a ×ˢ univ) ∩ ball p (r / 2))
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hqb, dense hq⟩
  exact (key.mono sub').mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds p (by linarith))))

/-- The partial derivatives of a function with a derivative in the half-plane. -/
theorem partials_of_hasFDerivWithinAt {x y : ℝ} (hp : a ≤ p.1) (h : HasFDerivWithinAt u (realCoordinateDifferential x y) {q | a ≤ q.1} p) :
    HasDerivWithinAt (fun t => u (t, p.2)) x (Ici a) p.1 ∧ HasDerivAt (fun θ => u (p.1, θ)) y p.2 ∧ radialD a u p = x ∧ angularD u p = y := by
  have l1 : HasDerivWithinAt (fun t => u (t, p.2)) x (Ici a) p.1 := by
    have := (show HasFDerivWithinAt u _ _ (p.1, p.2) from h).comp_hasDerivWithinAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt (s := Ici a) fun t ht => ht
    simpa [realCoordinateDifferential, Function.comp_def] using this
  have l2 : HasDerivAt (fun θ => u (p.1, θ)) y p.2 := by
    have := (show HasFDerivWithinAt u _ _ (p.1, p.2) from h).comp_hasDerivWithinAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt (s := univ) fun t _ => hp
    rw [hasDerivWithinAt_univ] at this
    simpa [realCoordinateDifferential, Function.comp_def] using this
  exact ⟨l1, l2, l1.derivWithin ((uniqueDiffOn_Ici a) p.1 hp), l2.deriv⟩

variable {Φ : ℝ × ℝ → ℝ × ℝ}

/-- **The chain rule in the half-plane.** -/
theorem chain_half_plane (sΦ : ContDiff ℝ 2 Φ) (hΦ : ∀ q : ℝ × ℝ, a ≤ q.1 → a ≤ (Φ q).1) (hp : a ≤ p.1) (h : ∀ᶠ q in 𝓝 (Φ p), a ≤ q.1 → RegularAt a u q) :
    HasFDerivWithinAt (fun q => u (Φ q)) (realCoordinateDifferential (radialD a u (Φ p) * (fderiv ℝ Φ p (1, 0)).1 + angularD u (Φ p) * (fderiv ℝ Φ p (1, 0)).2)
      (radialD a u (Φ p) * (fderiv ℝ Φ p (0, 1)).1 + angularD u (Φ p) * (fderiv ℝ Φ p (0, 1)).2)) {q | a ≤ q.1} p := by
  have h1 := (hasFDerivWithinAt_of_regular (hΦ p hp) h).comp p ((sΦ.differentiable (by norm_num)) p).hasFDerivAt.hasFDerivWithinAt fun q hq => hΦ q hq
  refine h1.congr_fderiv ?_
  ext <;> simp [realCoordinateDifferential]

/-- **`RegularAt` under a change of variables.** -/
theorem RegularAt.comp_half_plane (sΦ : ContDiff ℝ 2 Φ) (hΦ : ∀ q : ℝ × ℝ, a ≤ q.1 → a ≤ (Φ q).1) (hl : ∀ q : ℝ × ℝ, a < q.1 → a < (Φ q).1) (hp : a ≤ p.1) (h : ∀ᶠ q in 𝓝 (Φ p), a ≤ q.1 → RegularAt a u q) :
    RegularAt a (fun q => u (Φ q)) p := by
  have cΦ := sΦ.continuous
  have ev : ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 (Φ q), a ≤ y.1 → RegularAt a u y := cΦ.continuousAt.eventually h.eventually_nhds
  have reg := h.self_of_nhds (hΦ p hp)
  have m : Tendsto Φ (𝓝[{q | a ≤ q.1}] p) (𝓝[{q | a ≤ q.1}] (Φ p)) := cΦ.continuousWithinAt.tendsto_nhdsWithin fun q hq => hΦ q hq
  have c1 : Tendsto (fun q => radialD a u (Φ q)) (𝓝[{q | a ≤ q.1}] p) (𝓝 (radialD a u (Φ p))) := reg.radial.tendsto.comp m
  have c2 : Tendsto (fun q => angularD u (Φ q)) (𝓝[{q | a ≤ q.1}] p) (𝓝 (angularD u (Φ p))) := reg.angular.tendsto.comp m
  have cd (w : ℝ × ℝ) : Continuous fun q => fderiv ℝ Φ q w := (sΦ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have d1 (w : ℝ × ℝ) : Tendsto (fun q => (fderiv ℝ Φ q w).1) (𝓝[{q | a ≤ q.1}] p) (𝓝 (fderiv ℝ Φ p w).1) := ((cd w).fst.tendsto p).mono_left nhdsWithin_le_nhds
  have d2 (w : ℝ × ℝ) : Tendsto (fun q => (fderiv ℝ Φ q w).2) (𝓝[{q | a ≤ q.1}] p) (𝓝 (fderiv ℝ Φ p w).2) := ((cd w).snd.tendsto p).mono_left nhdsWithin_le_nhds
  let X (w : ℝ × ℝ) (q : ℝ × ℝ) : ℝ := radialD a u (Φ q) * (fderiv ℝ Φ q w).1 + angularD u (Φ q) * (fderiv ℝ Φ q w).2
  have key : ∀ᶠ q in 𝓝[{q | a ≤ q.1}] p, HasDerivWithinAt (fun t => u (Φ (t, q.2))) (X (1, 0) q) (Ici a) q.1 ∧ HasDerivAt (fun θ => u (Φ (q.1, θ))) (X (0, 1) q) q.2 ∧
      radialD a (fun q => u (Φ q)) q = X (1, 0) q ∧ angularD (fun q => u (Φ q)) q = X (0, 1) q := by
    filter_upwards [nhdsWithin_le_nhds ev, self_mem_nhdsWithin] with q hq hqa
    exact partials_of_hasFDerivWithinAt hqa (chain_half_plane sΦ hΦ hqa hq)
  have at0 := partials_of_hasFDerivWithinAt hp (chain_half_plane sΦ hΦ hp h)
  refine ⟨reg.value.comp cΦ.continuousWithinAt fun q hq => hΦ q hq, ?_, ?_, fun hlt => ?_, key.mono fun q hq => ⟨hq.1.differentiableWithinAt, hq.2.1.differentiableAt⟩⟩
  · change Tendsto _ _ (𝓝 (radialD a (fun q => u (Φ q)) p))
    rw [at0.2.2.1]
    exact ((c1.mul (d1 _)).add (c2.mul (d2 _))).congr' (key.mono fun q hq => hq.2.2.1.symm)
  · change Tendsto _ _ (𝓝 (angularD (fun q => u (Φ q)) p))
    rw [at0.2.2.2]
    exact ((c1.mul (d1 _)).add (c2.mul (d2 _))).congr' (key.mono fun q hq => hq.2.2.2.symm)
  · exact (reg.interior (hl p hlt)).comp p sΦ.contDiffAt

/-- `Φ` keeps the edge `t = a` and its normal direction. -/
structure KeepsNormal (a : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  edge : ∀ θ, (Φ (a, θ)).1 = a
  normal : ∀ θ, HasDerivAt (fun t => (Φ (t, θ)).2) 0 a

theorem line_fderiv (sΦ : ContDiff ℝ 2 Φ) (θ : ℝ) : HasDerivAt (fun t => Φ (t, θ)) (fderiv ℝ Φ (a, θ) (1, 0)) a :=
  ((sΦ.differentiable (by norm_num)) (a, θ)).hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a θ))

theorem line_snd (sΦ : ContDiff ℝ 2 Φ) (θ : ℝ) : HasDerivAt (fun t => (Φ (t, θ)).2) (fderiv ℝ Φ (a, θ) (1, 0)).2 a :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a (line_fderiv sΦ θ)

/-- **The Neumann condition is kept.** -/
theorem KeepsNormal.neumann (hn : KeepsNormal a Φ) (sΦ : ContDiff ℝ 2 Φ) (hΦ : ∀ q : ℝ × ℝ, a ≤ q.1 → a ≤ (Φ q).1) {θ : ℝ} (h : ∀ᶠ q in 𝓝 (Φ (a, θ)), a ≤ q.1 → RegularAt a u q)
    (h0 : radialD a u (Φ (a, θ)) = 0) : radialD a (fun q => u (Φ q)) (a, θ) = 0 := by
  rw [(partials_of_hasFDerivWithinAt (p := (a, θ)) le_rfl (chain_half_plane sΦ hΦ le_rfl h)).2.2.1, h0, (line_snd sΦ θ).unique (hn.normal θ)]
  ring

/-- **The inverse map keeps the edge and the normal direction.** -/
theorem KeepsNormal.inverse {Ψ : ℝ × ℝ → ℝ × ℝ} (hn : KeepsNormal a Φ) (sΦ : ContDiff ℝ 2 Φ) (sΨ : ContDiff ℝ 2 Ψ) (hΨ : ∀ θ, (Ψ (a, θ)).1 = a) (e : ∀ p, Φ (Ψ p) = p) : KeepsNormal a Ψ := by
  refine ⟨hΨ, fun θ => ?_⟩
  let q := Ψ (a, θ)
  have hq : q = (a, q.2) := Prod.ext (hΨ θ) rfl
  let L := fderiv ℝ Φ q
  let N := fderiv ℝ Ψ (a, θ)
  have hL : HasFDerivAt Φ L q := ((sΦ.differentiable (by norm_num)) q).hasFDerivAt
  have hN : HasFDerivAt Ψ N (a, θ) := ((sΨ.differentiable (by norm_num)) (a, θ)).hasFDerivAt
  have LN (w : ℝ × ℝ) : L (N w) = w := by
    have h1 : HasFDerivAt (fun p => Φ (Ψ p)) (L.comp N) (a, θ) := hL.comp (a, θ) hN
    have h2 : HasFDerivAt (fun p => Φ (Ψ p)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (a, θ) := by
      rw [show (fun p => Φ (Ψ p)) = fun p => p from funext e]; exact hasFDerivAt_id _
    exact congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => T w) (h1.unique h2)
  have L1 : (L (1, 0)).2 = 0 := by
    have := (line_snd (a := a) sΦ q.2).unique (hn.normal q.2)
    rwa [← hq] at this
  have L2 : (L (0, 1)).1 = 0 := by
    have h1 : HasDerivAt (fun s => Φ (a, s)) (L (0, 1)) q.2 :=
      (show HasFDerivAt Φ L (a, q.2) by rw [← hq]; exact hL).comp_hasDerivAt q.2 ((hasDerivAt_const q.2 a).prodMk (hasDerivAt_id q.2))
    have h2 : HasDerivAt (fun s => (Φ (a, s)).1) 0 q.2 := by
      rw [show (fun s => (Φ (a, s)).1) = fun _ => a from funext hn.edge]; exact hasDerivAt_const _ _
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := Φ (a, q.2))).comp_hasDerivAt q.2 h1).unique h2
  have split (w : ℝ × ℝ) : (L w).2 = w.2 * (L (0, 1)).2 := by
    have : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    change w.1 * (L (1, 0)).2 + w.2 * (L (0, 1)).2 = _
    rw [L1]; ring
  have h1 : (N (0, 1)).2 * (L (0, 1)).2 = 1 := by rw [← split, LN]
  have h2 : (N (1, 0)).2 * (L (0, 1)).2 = 0 := by rw [← split, LN]
  have h3 : (N (1, 0)).2 = 0 := (mul_eq_zero.mp h2).resolve_right (right_ne_zero_of_mul_eq_one h1)
  have := line_snd (a := a) sΨ θ
  rwa [show (fderiv ℝ Ψ (a, θ) (1, 0)).2 = 0 from h3] at this
end


end Steklov.Realization.Analytic
