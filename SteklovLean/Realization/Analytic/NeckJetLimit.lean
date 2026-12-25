module

public import SteklovLean.Realization.Analytic.EndFluxLimit
public import SteklovLean.Realization.Analytic.GraphJetLimit
public import SteklovLean.Realization.Analytic.NeckCurvatureLimit

@[expose] public section

/-! **The first jets of the corrected necks are continuous in the force.** The necks of the surfaces have different lengths; their heights are moved to a neck of fixed length `S₀` by `neckStretch`, where they converge in the norm of the space (`heightJet_moving_tendsto`).
At a fixed point `(s, φ)` of the necks the first jets of the graphs then converge (`IsLocalChart.neck_jet_limit`), also for `φ` tending to the edge of a half neck. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_a36a8bde_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jets of the heights converge, also at moving points. -/
theorem heightJet_moving_tendsto {J : Type*} {l : Filter J} {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} {U : J → NeckC2HolderJet hS α} {U₀ : NeckC2HolderJet hS α} (h : Tendsto U l (𝓝 U₀)) (m : Fin 6) {q : J → Pl} {q₀ : Pl} (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun j => heightJet hS (U j) m (q j)) l (𝓝 (heightJet hS U₀ m q₀)) := by
  have a : Tendsto (fun j => heightJet hS (U j - U₀) m (q j)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun j => (heightJet_HB hS (U j - U₀) m univ).1 (q j) trivial) ?_
    have := (h.sub_const U₀).norm
    simpa using this
  have b : Tendsto (fun j => heightJet hS U₀ m (q j)) l (𝓝 (heightJet hS U₀ m q₀)) := ((heightJet_continuous hS U₀ m).tendsto q₀).comp hq
  have e (j) : heightJet hS (U j) m (q j) = heightJet hS (U j - U₀) m (q j) + heightJet hS U₀ m (q j) := by
    have := congrFun (congrFun (heightJet_add hS (U j - U₀) U₀) m) (q j)
    rwa [sub_add_cancel] at this
  simp only [e]
  simpa using a.add b

/-- A linear function of the plane from its two partial derivatives. -/
def planeForm (a c : ℝ) : Pl →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem eq_planeForm (L : Pl →L[ℝ] ℝ) : L = planeForm (L (1, 0)) (L (0, 1)) := by
  ext <;> simp [planeForm]

theorem planeForm_continuous : Continuous fun x : Pl => planeForm x.1 x.2 := (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- The first derivatives of the heights converge. -/
theorem heightJet_fderiv_tendsto {J : Type*} {l : Filter J} {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} {U : J → NeckC2HolderJet hS α} {U₀ : NeckC2HolderJet hS α} (h : Tendsto U l (𝓝 U₀)) {q : J → Pl} {q₀ : Pl} (hq : Tendsto q l (𝓝 q₀)) (hs : ∀ᶠ j in l, |(q j).1| < S) :
    ∃ D : Pl →L[ℝ] ℝ, Tendsto (fun j => fderiv ℝ (heightJet hS (U j) 0) (q j)) l (𝓝 D) := by
  have t := (heightJet_moving_tendsto hS h 1 hq).prodMk_nhds (heightJet_moving_tendsto hS h 2 hq)
  refine ⟨_, ((planeForm_continuous.tendsto _).comp t).congr' ?_⟩
  filter_upwards [hs] with j hj
  have e1 : fderiv ℝ (heightJet hS (U j) 0) (q j) (1, 0) = heightJet hS (U j) 1 (q j) := (heightJet_vjet hS (U j)).2 (q j) hj 1
  have e2 : fderiv ℝ (heightJet hS (U j) 0) (q j) (0, 1) = heightJet hS (U j) 2 (q j) := (heightJet_vjet hS (U j)).2 (q j) hj 2
  rw [eq_planeForm (fderiv ℝ (heightJet hS (U j) 0) (q j)), e1, e2]
  rfl

/-- The derivative of a map `(σ, φ) ↦ (k σ, φ)`. -/
def stretchForm (c : ℝ) : Pl →L[ℝ] Pl := (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem stretchForm_eq (c : ℝ) : stretchForm c = c • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  ext <;> simp [stretchForm]

theorem stretchForm_continuous : Continuous stretchForm := by
  simp only [funext stretchForm_eq]
  exact (continuous_id.smul continuous_const).add continuous_const

theorem hasFDerivAt_stretchForm {k : ℝ → ℝ} {c : ℝ} {v : Pl} (h : HasDerivAt k c v.1) : HasFDerivAt (fun q : Pl => (k q.1, q.2)) (stretchForm c) v := by
  have a : HasFDerivAt (fun q : Pl => k q.1) (c • ContinuousLinearMap.fst ℝ ℝ ℝ) v := h.comp_hasFDerivAt v hasFDerivAt_fst
  exact a.prodMk hasFDerivAt_snd

/-- **The inverse of the stretch depends continuously on the length**, with its derivative, at a fixed point `s`. -/
theorem stretch_inverse_tendsto {P : Type*} {l : Filter P} {S₀ : ℝ} {len : P → ℝ} {F₀ : P} (hlen : Tendsto len l (𝓝 (len F₀))) {k : P → ℝ → ℝ} (L : ∀ F, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F))
    (str : ∀ F, ∀ x y : ℝ, |neckStretch S₀ (len F) x - neckStretch S₀ (len F) y - (x - y)| ≤ 1 / 2 * |x - y|) (s : ℝ) :
    Tendsto (fun F => k F s) l (𝓝 (k F₀ s)) ∧ ∃ c : P → ℝ → ℝ, (∀ F x, HasDerivAt (k F) (c F x) x ∧ 0 < c F x) ∧ Tendsto (fun F => c F s) l (𝓝 (c F₀ s)) := by
  let g : ℝ × ℝ → ℝ := fun x => neckStretch S₀ x.1 x.2
  have cg : ContDiff ℝ ∞ g := neckStretch_contDiff S₀
  let g' : ℝ × ℝ → ℝ := fun x => fderiv ℝ g x (0, 1)
  have cg' : Continuous g' := (cg.continuous_fderiv (by simp)).clm_apply continuous_const
  have dg (S x : ℝ) : HasDerivAt (neckStretch S₀ S) (g' (S, x)) x :=
    HasFDerivAt.comp_hasDerivAt x (l := g) (f := fun x : ℝ => (S, x)) (cg.differentiable (by simp) (S, x)).hasFDerivAt ((hasDerivAt_const x S).prodMk (hasDerivAt_id x))
  have p1 : Tendsto (fun F => k F s) l (𝓝 (k F₀ s)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (g := fun F => 2 * |s - neckStretch S₀ (len F) (k F₀ s)|) (fun F => ?_) ?_)
    · have := str F (k F s) (k F₀ s)
      rw [(L F).right s] at this
      rw [Real.dist_eq]
      have a : |k F s - k F₀ s| ≤ |s - neckStretch S₀ (len F) (k F₀ s)| + |s - neckStretch S₀ (len F) (k F₀ s) - (k F s - k F₀ s)| := by
        have := abs_sub (s - neckStretch S₀ (len F) (k F₀ s)) (s - neckStretch S₀ (len F) (k F₀ s) - (k F s - k F₀ s))
        rwa [sub_sub_cancel] at this
      linarith
    · have t : Tendsto (fun F => neckStretch S₀ (len F) (k F₀ s)) l (𝓝 (neckStretch S₀ (len F₀) (k F₀ s))) := (cg.continuous.tendsto (len F₀, k F₀ s)).comp (hlen.prodMk_nhds tendsto_const_nhds)
      rw [(L F₀).right s] at t
      have := ((t.const_sub s).abs).const_mul 2
      simpa using this
  have inv (F : P) (x : ℝ) : HasDerivAt (k F) (g' (len F, k F x))⁻¹ x ∧ 0 < (g' (len F, k F x))⁻¹ := by
    obtain ⟨k1, k2, h⟩ := (L F).back
    have a : HasDerivAt (fun x => neckStretch S₀ (len F) (k F x)) (g' (len F, k F x) * k1 x) x := (dg (len F) (k F x)).comp x (h.deriv1 x)
    have b : HasDerivAt (fun x => neckStretch S₀ (len F) (k F x)) 1 x := by
      simp only [(L F).right]
      exact hasDerivAt_id x
    have e := a.unique b
    have mono : Monotone (neckStretch S₀ (len F)) := fun u v huv => by
      have := (abs_le.mp (str F v u)).1
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at this
      linarith
    have g0 : 0 ≤ g' (len F, k F x) := (dg (len F) (k F x)).deriv ▸ mono.deriv_nonneg
    have n0 : g' (len F, k F x) ≠ 0 := left_ne_zero_of_mul (e ▸ one_ne_zero)
    have : k1 x = (g' (len F, k F x))⁻¹ := eq_inv_of_mul_eq_one_right e
    exact ⟨this ▸ h.deriv1 x, inv_pos.mpr (lt_of_le_of_ne g0 n0.symm)⟩
  refine ⟨p1, fun F x => (g' (len F, k F x))⁻¹, inv, ?_⟩
  exact Tendsto.inv₀ ((cg'.tendsto (len F₀, k F₀ s)).comp (hlen.prodMk_nhds p1)) (fun h0 => (inv F₀ s).2.ne' (by rw [h0, inv_zero]))

/-- **The first jets of the graphs over the necks have limits**, at the points `(s, φ)` with `φ → φ₀` in the open set `A`. `X F` are the charts of the necks, `u F` the heights, `U F` the same heights on the neck of the length `S₀`. -/
theorem IsLocalChart.neck_jet_limit {P : Type*} [TopologicalSpace P] {L : P → V} {F₀ : P} {Sg : Set Pl} {X : P → Pl → ExteriorAmbient} {S₀ : ℝ} {len : P → ℝ} {k : P → ℝ → ℝ} {s φ₀ : ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart (𝓝 F₀) L F₀ Sg (fun F q => X F (neckStretch S₀ (len F) q.1, q.2)) (k F₀ s, φ₀) 𝒳) {A : Set ℝ} (hA : IsOpen A) (sub : univ ×ˢ A ⊆ Sg) (hL : Tendsto L (𝓝 F₀) (𝓝 (L F₀))) (hlen : Tendsto len (𝓝 F₀) (𝓝 (len F₀)))
    (lk : ∀ F, NeckLink S₀ (len F) (neckStretch S₀ (len F)) (k F)) (str : ∀ F, ∀ x y : ℝ, |neckStretch S₀ (len F) x - neckStretch S₀ (len F) y - (x - y)| ≤ 1 / 2 * |x - y|)
    {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η W β) (hβ : ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η)) (hW : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ W) (ext : 1 ≤ ‖𝒳 (L F₀, (k F₀ s, φ₀))‖)
    (hS : 0 ≤ S₀) {α : ℝ≥0} {U : P → NeckC2HolderJet hS α} (hU : Tendsto U (𝓝 F₀) (𝓝 (U F₀))) (small : |heightJet hS (U F₀) 0 (k F₀ s, φ₀)| < η) (hk : |k F₀ s| < S₀) {u : P → Pl → ℝ} (hu : ∀ F, ∀ q : Pl, |q.1| < S₀ → q.2 ∈ A → u F (neckStretch S₀ (len F) q.1, q.2) = heightJet hS (U F) 0 q) :
    HasJetLimit (fun F => auxiliaryChartGraph β (X F) (chartNormal (X F)) (u F)) s A F₀ φ₀ := by
  obtain ⟨tk, c, dc, tc⟩ := stretch_inverse_tendsto hlen lk str s
  let l : Filter (P × ℝ) := 𝓝 F₀ ×ˢ 𝓝[A] φ₀
  have f1 : Tendsto (fun j : P × ℝ => j.1) l (𝓝 F₀) := tendsto_fst
  have f2 : Tendsto (fun j : P × ℝ => j.2) l (𝓝[A] φ₀) := tendsto_snd
  have f3 : ∀ᶠ j : P × ℝ in l, j.2 ∈ A := f2.eventually self_mem_nhdsWithin
  have h' := h.comp_param (g := Prod.fst) (l' := l) (p₀ := (F₀, φ₀)) f1
  let q : P × ℝ → Pl := fun j => (k j.1 s, j.2)
  have hq : Tendsto q l (𝓝 (k F₀ s, φ₀)) := (tk.comp f1).prodMk_nhds (f2.mono_right nhdsWithin_le_nhds)
  have q1 : ∀ᶠ j in l, |(q j).1| < S₀ := ((continuous_abs.tendsto _).comp (tk.comp f1)).eventually (gt_mem_nhds hk)
  have qS : ∀ᶠ j in l, Sg ∈ 𝓝 (q j) := f3.mono fun j hj => mem_of_superset ((isOpen_univ.prod hA).mem_nhds ⟨trivial, hj⟩) sub
  have UU : Tendsto (fun j : P × ℝ => U j.1) l (𝓝 (U F₀)) := hU.comp f1
  obtain ⟨D₁, tD⟩ := heightJet_fderiv_tendsto hS UU hq q1
  have t0 := heightJet_moving_tendsto hS UU 0 hq
  have dm : ∀ᶠ j in l, DifferentiableAt ℝ (heightJet hS (U j.1) 0) (q j) := q1.mono fun j hj =>
    ((heightJet_vjet hS (U j.1)).1.contDiffAt ((isOpen_lt (f := fun q : Pl => |q.1|) (by fun_prop) continuous_const).mem_nhds hj)).differentiableAt (by norm_num)
  obtain ⟨G, D, g0, g1, g2⟩ := h'.graph_jet_tendsto (j₀ := (F₀, φ₀)) (hL.comp f1) fl hβ hW ext hq qS dm t0 tD small
  -- the charts in the moved variables are differentiable
  have dY : ∀ᶠ j in l, ∀ᶠ v in 𝓝 (q j), DifferentiableAt ℝ (fun v : Pl => X j.1 (neckStretch S₀ (len j.1) v.1, v.2)) v := by
    obtain ⟨h3, -, -, loc⟩ := h'
    have hd : ∀ᶠ y in 𝓝 (L F₀, (k F₀ s, φ₀)), DifferentiableAt ℝ 𝒳 y := (h3.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
    have tq : Tendsto (fun j => (L j.1, q j)) l (𝓝 (L F₀, (k F₀ s, φ₀))) := (hL.comp f1).prodMk_nhds hq
    obtain ⟨pa, ha, pb, hb, H⟩ := eventually_prod_iff.mp loc
    obtain ⟨O, oO, qO, hO⟩ := mem_nhdsWithin.mp hb
    filter_upwards [ha, hq (oO.mem_nhds qO), qS, tq.eventually hd.eventually_nhds] with j j1 j2 j3 j4
    have e : ∀ᶠ v in 𝓝 (q j), X j.1 (neckStretch S₀ (len j.1) v.1, v.2) = 𝒳 (L j.1, v) := mem_of_superset (inter_mem (oO.mem_nhds j2) j3) fun v hv => H j1 (hO hv)
    have e2 : ∀ᶠ v in 𝓝 (q j), DifferentiableAt ℝ 𝒳 (L j.1, v) := ((Continuous.prodMk_right (L j.1)).tendsto (q j)).eventually j4
    filter_upwards [e.eventually_nhds, e2] with v v1 v2
    have := DifferentiableAt.comp v (g := 𝒳) (f := fun q : Pl => (L j.1, q)) v2 (by fun_prop)
    exact this.congr_of_eventuallyEq v1
  let κ : P → Pl → Pl := fun F v => (k F v.1, v.2)
  have dκ (F : P) (v : Pl) : HasFDerivAt (κ F) (stretchForm (c F v.1)) v := hasFDerivAt_stretchForm (dc F v.1).1
  have jκ (F : P) (v : Pl) : 0 < planeJac (κ F) v := by
    unfold planeJac
    rw [(dκ F v).fderiv]
    simpa [stretchForm] using (dc F v.1).2
  have back (F : P) (v : Pl) : (neckStretch S₀ (len F) (κ F v).1, (κ F v).2) = v := Prod.ext ((lk F).right v.1) rfl
  -- the graph is the moved graph
  have ev : ∀ᶠ j in l, auxiliaryChartGraph β (X j.1) (chartNormal (X j.1)) (u j.1) =ᶠ[𝓝 (s, j.2)] fun v => auxiliaryChartGraph β (fun v : Pl => X j.1 (neckStretch S₀ (len j.1) v.1, v.2)) (chartNormal fun v : Pl => X j.1 (neckStretch S₀ (len j.1) v.1, v.2)) (heightJet hS (U j.1) 0) (κ j.1 v) := by
    filter_upwards [dY, q1, f3] with j j1 j2 j3
    have ck : Tendsto (κ j.1) (𝓝 (s, j.2)) (𝓝 (q j)) := (dκ j.1 (s, j.2)).continuousAt
    have o1 : ∀ᶠ v in 𝓝 (q j), |v.1| < S₀ ∧ v.2 ∈ A := inter_mem ((isOpen_lt (f := fun q : Pl => |q.1|) (by fun_prop) continuous_const).mem_nhds j2) ((hA.preimage continuous_snd).mem_nhds j3)
    filter_upwards [ck.eventually j1, ck.eventually o1] with v v1 v2
    have n := chartNormal_comp (X := fun v : Pl => X j.1 (neckStretch S₀ (len j.1) v.1, v.2)) v1 (dκ j.1 v).differentiableAt (jκ j.1 v)
    have e : (fun v : Pl => X j.1 (neckStretch S₀ (len j.1) (κ j.1 v).1, (κ j.1 v).2)) = X j.1 := funext fun v => congrArg (X j.1) (back j.1 v)
    rw [e] at n
    have w := hu j.1 (κ j.1 v) v2.1 v2.2
    rw [back] at w
    simp only [auxiliaryChartGraph]
    rw [← n, ← w, back]
  refine ⟨G, D.comp (stretchForm (c F₀ s)), g0.congr' (ev.mono fun j hj => hj.self_of_nhds.symm), ?_⟩
  have t1 : Tendsto (fun j : P × ℝ => stretchForm (c j.1 s)) l (𝓝 (stretchForm (c F₀ s))) := (stretchForm_continuous.tendsto _).comp (tc.comp f1)
  have bc : Continuous fun p : (Pl →L[ℝ] ExteriorAmbient) × (Pl →L[ℝ] Pl) => p.1.comp p.2 := isBoundedBilinearMap_comp.continuous
  refine ((bc.tendsto (D, stretchForm (c F₀ s))).comp (g1.prodMk_nhds t1)).congr' ?_
  filter_upwards [ev, g2] with j j1 j2
  rw [j1.fderiv_eq]
  exact (HasFDerivAt.comp (s, j.2) (f := κ j.1) j2.hasFDerivAt (dκ j.1 (s, j.2))).fderiv.symm


end Steklov.Realization.Analytic
