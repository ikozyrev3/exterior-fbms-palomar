module

public import SteklovLean.Realization.Assembly.StackingCollarForce

@[expose] public section

/-! # The graph of a graph is locally one function of continuous data

`graph_local`: let `𝒯 (p, ·)` be close to the identity, let `h x` be `1`-Lipschitz functions, locally one function of `L x` and the point, and
let `𝒯 (L x, (y, h x y)) = (w, a)`. Then `a` is locally one function of `L x` and `w`. For the stackings `h` is the height of an outer sheet over
the auxiliary normals at a mark, and `(w, a)` runs over its graph in the recentred chart of the mark. No compactness is used: the base point `y`
is found by a contraction estimate. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
set_option autoImplicit false
set_option maxHeartbeats 1000000

local notation "V" => ℂ × ℝ

/-- The derivative of a function that is `1`-Lipschitz on the part of the closed half plane near `y₀` has norm at most one, also at the edge. -/
theorem deriv_le_of_side {η : ℂ → ℝ} {y₀ : ℂ} (d : DifferentiableAt ℝ η y₀) (h0 : y₀ ∈ side true)
    (lip : ∀ᶠ y in 𝓝[side true] y₀, |η y - η y₀| ≤ ‖y - y₀‖) (v : ℂ) : |fderiv ℝ η y₀ v| ≤ ‖v‖ := by
  have key (v : ℂ) (hv : 0 ≤ v.re) : |fderiv ℝ η y₀ v| ≤ ‖v‖ := by
    have l : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have d' : HasFDerivAt η (fderiv ℝ η y₀) (y₀ + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact d.hasFDerivAt
    have c := (d'.comp_hasDerivAt (0 : ℝ) l).hasDerivWithinAt (s := Ioi 0)
    have t := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi (a := (0 : ℝ)))).mp c
    refine le_of_tendsto t.norm ?_
    have m : Tendsto (fun t : ℝ => y₀ + t • v) (𝓝[>] 0) (𝓝[side true] y₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => ?_⟩
      · have := l.continuousAt.tendsto
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · change 0 ≤ (y₀ + t • v).re
        rw [Complex.add_re, Complex.smul_re, smul_eq_mul]
        exact add_nonneg h0 (mul_nonneg (le_of_lt ht) hv)
    filter_upwards [m.eventually lip, self_mem_nhdsWithin] with t h ht
    have ht : 0 < t := ht
    rw [slope_def_field, sub_zero, norm_div, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
    change |η (y₀ + t • v) - η (y₀ + (0 : ℝ) • v)| ≤ _
    rw [zero_smul, add_zero]
    refine h.trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_comm]
  rcases le_total 0 v.re with h | h
  · exact key v h
  · have := key (-v) (by rw [Complex.neg_re]; linarith)
    rwa [map_neg, abs_neg, norm_neg] at this

/-- **The graph of a graph is locally one function.** Nothing is assumed on the points near `w₀`. -/
theorem graph_local {X P : Type} [TopologicalSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {s : Set X} {L : X → P} {x₀ : X} {𝒯 : P × V → V} {r : ℝ}
    {h : X → ℂ → ℝ} {D : Set ℂ} {w₀ : ℂ} {a₀ : ℝ} (hx₀ : x₀ ∈ s) (cL : ContinuousWithinAt L s x₀)
    (cT : ∀ v : V, ‖v‖ < r → ContDiffAt ℝ 6 𝒯 (L x₀, v) ∧ ‖fderiv ℝ (fun v => 𝒯 (L x₀, v)) v - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2)
    (near : ∀ᶠ x in 𝓝[s] x₀, ∀ v w : V, ‖v‖ < r → ‖w‖ < r → ‖𝒯 (L x, v) - 𝒯 (L x, w) - (v - w)‖ ≤ 1 / 2 * ‖v - w‖)
    (hD : ∀ y ∈ D, y ∈ side true ∧ ∀ᶠ y' in 𝓝[side true] y, y' ∈ D) (small : ∀ x ∈ s, ∀ y ∈ D, ‖((y, h x y) : V)‖ < r)
    (lip : ∀ x ∈ s, ∀ y ∈ D, ∀ y' ∈ D, |h x y - h x y'| ≤ ‖y - y'‖) (loc : ∀ y ∈ D, LocalProfile s L h x₀ y)
    (base : ∃ y₀ ∈ D, 𝒯 (L x₀, (y₀, h x₀ y₀)) = (w₀, a₀)) :
    ∃ T : P × ℂ → ℝ, ContDiffAt ℝ 6 T (L x₀, w₀) ∧ ∀ᶠ z : X × ℂ in 𝓝[s ×ˢ side true] (x₀, w₀), ∀ y ∈ D, ∀ a : ℝ, 𝒯 (L z.1, (y, h z.1 y)) = (z.2, a) → a = T (L z.1, z.2) := by
  obtain ⟨y₀, m₀, e₀⟩ := base
  obtain ⟨s₀, nD⟩ := hD y₀ m₀
  obtain ⟨η, cη, ev⟩ := loc y₀ m₀
  have ev' := eventually_nhdsWithin_iff.mp ev
  rw [nhds_prod_eq] at ev'
  obtain ⟨pa, ha, pb, hb, evp⟩ := Filter.eventually_prod_iff.mp ev'
  have val (x : X) (hx : pa x) (xs : x ∈ s) (y : ℂ) (hy : pb y) (ys : y ∈ side true) : h x y = η (L x, y) := evp hx hy ⟨xs, ys⟩
  have pa₀ := ha.self_of_nhds
  have pb₀ := hb.self_of_nhds
  have h₀ : h x₀ y₀ = η (L x₀, y₀) := val x₀ pa₀ hx₀ y₀ pb₀ s₀
  have cη₀ : ContDiffAt ℝ 6 (fun y => η (L x₀, y)) y₀ := ContDiffAt.comp y₀ (g := η) (f := fun y => (L x₀, y)) cη (contDiffAt_const.prodMk contDiffAt_id)
  let A := fderiv ℝ (fun y => η (L x₀, y)) y₀
  have dη : HasFDerivAt (fun y => η (L x₀, y)) A y₀ := (cη₀.differentiableAt (by norm_num)).hasFDerivAt
  have hA (v : ℂ) : |A v| ≤ ‖v‖ := by
    refine deriv_le_of_side (cη₀.differentiableAt (by norm_num)) s₀ ?_ v
    filter_upwards [nD, hb.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y h1 h2 h3
    rw [← val x₀ pa₀ hx₀ y h2 h3, ← h₀]
    exact lip x₀ hx₀ y h1 y₀ m₀
  have sm₀ := small x₀ hx₀ y₀ m₀
  obtain ⟨cT₀, dT⟩ := cT _ sm₀
  rw [h₀] at cT₀ dT e₀
  let U : P × ℂ → V := fun z => 𝒯 (z.1, (z.2, η z))
  have cU : ContDiffAt ℝ 6 U (L x₀, y₀) := ContDiffAt.comp (L x₀, y₀) (g := 𝒯) (f := fun z : P × ℂ => (z.1, (z.2, η z))) cT₀ (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk cη))
  let DT := fderiv ℝ (fun v => 𝒯 (L x₀, v)) (y₀, η (L x₀, y₀))
  have hT : HasFDerivAt (fun v => 𝒯 (L x₀, v)) DT (y₀, η (L x₀, y₀)) :=
    (DifferentiableAt.comp _ (g := 𝒯) (f := fun v => (L x₀, v)) (cT₀.differentiableAt (by norm_num)) (by fun_prop)).hasFDerivAt
  let B : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (DT.comp ((ContinuousLinearMap.id ℝ ℂ).prod A))
  have hB : HasFDerivAt (fun y => (U (L x₀, y)).1) B y₀ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp y₀ (HasFDerivAt.comp y₀ (g := fun v => 𝒯 (L x₀, v)) (f := fun y => (y, η (L x₀, y))) hT ((hasFDerivAt_id y₀).prodMk dη))
  obtain ⟨e, he⟩ := equiv_of_injective (D := B) ((injective_iff_map_eq_zero _).mpr fun v hv => by
    have h1 := ContinuousLinearMap.le_of_opNorm_le _ dT ((v, A v) : V)
    have h2 : ‖((v, A v) : V)‖ ≤ ‖v‖ := max_le le_rfl (hA v)
    have h3 := norm_fst_le ((DT - ContinuousLinearMap.id ℝ V) (v, A v))
    have h4 : ((DT - ContinuousLinearMap.id ℝ V) (v, A v)).1 = B v - v := rfl
    rw [h4, hv, zero_sub, norm_neg] at h3
    have h5 : ‖(DT - ContinuousLinearMap.id ℝ V) (v, A v)‖ ≤ 1 / 2 * ‖((v, A v) : V)‖ := h1
    exact norm_eq_zero.mp (by linarith [norm_nonneg v]))
  rw [← he] at hB
  obtain ⟨G, cG, G₀, nG⟩ := exists_local_solution (H := fun z => (U z).1) (n := 6) (by norm_num) cU.fst hB
  have eU : (U (L x₀, y₀)).1 = w₀ := congrArg Prod.fst e₀
  rw [eU] at cG G₀
  have cG' : ContDiffAt ℝ 6 (fun z : P × ℂ => (z.1, G z)) (L x₀, w₀) := contDiffAt_fst.prodMk cG
  refine ⟨fun z => (U (z.1, G z)).2, (ContDiffAt.comp (L x₀, w₀) (g := U) (f := fun z : P × ℂ => (z.1, G z)) (by rw [G₀]; exact cU) cG').snd, ?_⟩
  -- the base points are near `y₀`
  rw [nhds_prod_eq] at nG
  obtain ⟨qa, hqa, qb, hqb, nG⟩ := Filter.eventually_prod_iff.mp nG
  obtain ⟨ε, hε, nb⟩ := Metric.eventually_nhds_iff.mp (hqb.and hb)
  have t1 : Tendsto (fun z : X × ℂ => z.1) (𝓝[s ×ˢ side true] (x₀, w₀)) (𝓝[s] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
  have t2 : Tendsto (fun z : X × ℂ => L z.1) (𝓝[s ×ˢ side true] (x₀, w₀)) (𝓝 (L x₀)) := cL.tendsto.comp t1
  have t3 : Tendsto (fun z : X × ℂ => 2 * ‖z.2 - (U (L z.1, y₀)).1‖) (𝓝[s ×ˢ side true] (x₀, w₀)) (𝓝 0) := by
    have c : Tendsto (fun z : X × ℂ => (U (L z.1, y₀)).1) (𝓝[s ×ˢ side true] (x₀, w₀)) (𝓝 w₀) := by
      have := (cU.continuousAt.fst.tendsto).comp (t2.prodMk_nhds (tendsto_const_nhds (x := y₀)))
      rwa [eU] at this
    have c2 : Tendsto (fun z : X × ℂ => z.2) (𝓝[s ×ˢ side true] (x₀, w₀)) (𝓝 w₀) := continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
    have := ((c2.sub c).norm).const_mul 2
    rwa [sub_self, norm_zero, mul_zero] at this
  filter_upwards [t1.eventually near, t1.eventually (ha.filter_mono nhdsWithin_le_nhds), t2.eventually hqa, t3.eventually (gt_mem_nhds hε), eventually_mem_nhdsWithin] with z h2 h3 h4 h5 hz y my a ey
  have l := lip z.1 hz.1 y my y₀ m₀
  have n1 := h2 _ _ (small z.1 hz.1 y my) (small z.1 hz.1 y₀ m₀)
  have n2 : ‖((y, h z.1 y) : V) - (y₀, h z.1 y₀)‖ ≤ ‖y - y₀‖ := max_le le_rfl l
  have e2 : (𝒯 (L z.1, (y₀, h z.1 y₀))).1 = (U (L z.1, y₀)).1 := by rw [val z.1 h3 hz.1 y₀ pb₀ s₀]
  have n3 := (norm_fst_le _).trans n1
  rw [ey] at n3
  change ‖z.2 - (𝒯 (L z.1, (y₀, h z.1 y₀))).1 - (y - y₀)‖ ≤ _ at n3
  rw [e2] at n3
  have n4 := norm_sub_norm_le (y - y₀) (z.2 - (U (L z.1, y₀)).1)
  rw [norm_sub_rev (y - y₀)] at n4
  obtain ⟨b1, b2⟩ := nb (y := y) (by rw [dist_eq_norm]; linarith)
  have v := val z.1 h3 hz.1 y b2 (hD y my).1
  rw [v] at ey
  have g1 : G (L z.1, (U (L z.1, y)).1) = y := nG h4 b1
  have g2 : (U (L z.1, y)).1 = z.2 := congrArg Prod.fst ey
  rw [g2] at g1
  change a = (U (L z.1, G (L z.1, z.2))).2
  rw [g1]
  exact (congrArg Prod.snd ey).symm


end SteklovLean.Realization.Assembly
