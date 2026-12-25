module

public import SteklovLean.Realization.Analytic.CurvatureContinuity
public import SteklovLean.Realization.Nonlinear.GraphSecond

@[expose] public section

/-! **prop:projected, continuity in the force: the curvature at the moved point, for heights that converge with two derivatives.** The surface of the force `p` is read in its own coordinates, `ψ p` is the change of coordinates from
fixed ones. If the heights `u p ∘ ψ p` converge at the point together with their derivatives of order at most two, the normalized curvatures of their graphs at the moved point converge to the curvature of the limit graph. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open Nonlinear Jets Holder
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first and the second derivatives of the slices of a function of class `C²` are continuous in the parameter and the point. -/
theorem slice_derivs_continuousAt {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {K : V × E → G} {v₀ : V} {y₀ : E} (h : ContDiffAt ℝ 2 K (v₀, y₀)) :
    ContinuousAt (fun x : V × E => fderiv ℝ (fun y => K (x.1, y)) x.2) (v₀, y₀) ∧ ContinuousAt (fun x : V × E => fderiv ℝ (fderiv ℝ fun y => K (x.1, y)) x.2) (v₀, y₀) := by
  let R := ContinuousLinearMap.inr ℝ V E
  have e1 {x : V × E} (hx : DifferentiableAt ℝ K x) : fderiv ℝ (fun y => K (x.1, y)) x.2 = (fderiv ℝ K x).comp R :=
    (HasFDerivAt.comp x.2 (g := K) (f := fun q => (x.1, q)) hx.hasFDerivAt (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
  have near : ∀ᶠ x in 𝓝 (v₀, y₀), ContDiffAt ℝ 2 K x := h.eventually (by simp)
  have c1 : ContDiffAt ℝ 1 (fun x => (fderiv ℝ K x).comp R) (v₀, y₀) := (h.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const
  refine ⟨c1.continuousAt.congr (near.mono fun x hx => (e1 (hx.differentiableAt (by norm_num))).symm), ?_⟩
  have c2 : ContinuousAt (fun x => (fderiv ℝ (fun x => (fderiv ℝ K x).comp R) x).comp R) (v₀, y₀) := (c1.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_comp continuousAt_const
  refine c2.congr (near.mono fun x hx => ?_)
  have cx : ContinuousAt (fun q : E => (x.1, q)) x.2 := by fun_prop
  have ev : fderiv ℝ (fun y => K (x.1, y)) =ᶠ[𝓝 x.2] fun y => (fderiv ℝ K (x.1, y)).comp R :=
    (cx.eventually (hx.eventually (by simp))).mono fun y hy => e1 (x := (x.1, y)) (hy.differentiableAt (by norm_num))
  refine Eq.trans ?_ ev.fderiv_eq.symm
  have d : DifferentiableAt ℝ (fun x => (fderiv ℝ K x).comp R) x := ((hx.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const).differentiableAt (by norm_num)
  exact (HasFDerivAt.comp x.2 (g := fun x => (fderiv ℝ K x).comp R) (f := fun q => (x.1, q)) d.hasFDerivAt (hasFDerivAt_prodMk_right x.1 x.2)).fderiv.symm

theorem tendsto_apply {P E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter P} {T : P → E →L[ℝ] G} {T₀ : E →L[ℝ] G} {y : P → E} {y₀ : E} (hT : Tendsto T l (𝓝 T₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun p => T p (y p)) l (𝓝 (T₀ y₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (T₀, y₀)).comp (hT.prodMk_nhds hy)

/-- **The entries of the graphs converge** if the parameters and the derivatives of order at most two of the heights at the point converge. -/
theorem graph_entries_tendsto {P : Type*} {l : Filter P} {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η U β) (hβ : ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η)) {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {v₀ : V} {q₀ : ℝ × ℝ}
    (h : ContDiffAt ℝ 3 𝒳 (v₀, q₀)) (inj : Injective (fderiv ℝ (fun q => 𝒳 (v₀, q)) q₀)) (ph : (𝒳 (v₀, q₀), (Ω (𝒳 (v₀, q₀)))⁻¹ • chartNormal (fun q => 𝒳 (v₀, q)) q₀) ∈ U) {L : P → V} (hL : Tendsto L l (𝓝 v₀))
    {u : P → ℝ × ℝ → ℝ} {u₀ : ℝ × ℝ → ℝ} (hu : ∀ᶠ p in l, ContDiffAt ℝ 2 (u p) q₀) (hu₀ : ContDiffAt ℝ 2 u₀ q₀) (ju : ∀ m, Tendsto (fun p => vjet (u p) q₀ m) l (𝓝 (vjet u₀ q₀ m))) (hs : u₀ q₀ ∈ ball (0 : ℝ) η) (i : Fin 3 × Fin 5) :
    Tendsto (fun p => surfaceEntries (auxiliaryChartGraph β (fun q => 𝒳 (L p, q)) (chartNormal fun q => 𝒳 (L p, q)) (u p)) q₀ (.inl i)) l
      (𝓝 (surfaceEntries (auxiliaryChartGraph β (fun q => 𝒳 (v₀, q)) (chartNormal fun q => 𝒳 (v₀, q)) u₀) q₀ (.inl i))) := by
  let D : V × ℝ × ℝ → ℝ × ℝ →L[ℝ] ExteriorAmbient := fun y => (fderiv ℝ 𝒳 y).comp (ContinuousLinearMap.inr ℝ V (ℝ × ℝ))
  let n : V × ℝ × ℝ → ExteriorAmbient := fun y => unitCross (D y)
  let K : V × (ℝ × ℝ) × ℝ → ExteriorAmbient := fun y => (β ((𝒳 (y.1, y.2.1), (Ω (𝒳 (y.1, y.2.1)))⁻¹ • n (y.1, y.2.1)), y.2.2)).1
  have hd : ∀ᶠ y in 𝓝 (v₀, q₀), DifferentiableAt ℝ 𝒳 y := (h.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have e₀ : fderiv ℝ (fun q => 𝒳 (v₀, q)) q₀ = D (v₀, q₀) := slice_fderiv hd.self_of_nhds
  have cD : ContDiffAt ℝ 2 D (v₀, q₀) := (h.fderiv_right (by norm_num)).clm_comp contDiffAt_const
  have cr : ContDiffAt ℝ 2 (fun y => crossOf (D y)) (v₀, q₀) := (crossOf_contDiff.contDiffAt.of_le (by simp)).comp _ cD
  have ne : crossOf (D (v₀, q₀)) ≠ 0 := crossOf_ne_zero (e₀ ▸ inj)
  have cn : ContDiffAt ℝ 2 n (v₀, q₀) := ((cr.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul cr
  have cX : ContDiffAt ℝ 2 𝒳 (v₀, q₀) := h.of_le (by norm_num)
  have ci : ContDiffAt ℝ 2 (fun y => (Ω (𝒳 y))⁻¹) (v₀, q₀) := (inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp _ cX
  have ph' : (𝒳 (v₀, q₀), (Ω (𝒳 (v₀, q₀)))⁻¹ • n (v₀, q₀)) ∈ U := by
    have : chartNormal (fun q => 𝒳 (v₀, q)) q₀ = n (v₀, q₀) := congrArg unitCross e₀
    rwa [this] at ph
  have cβ : ContDiffAt ℝ 2 β ((𝒳 (v₀, q₀), (Ω (𝒳 (v₀, q₀)))⁻¹ • n (v₀, q₀)), u₀ q₀) := (hβ.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨ph', hs⟩)).of_le (by simp)
  have cF : ContDiffAt ℝ 2 (fun y => (𝒳 y, (Ω (𝒳 y))⁻¹ • n y)) (v₀, q₀) := cX.prodMk (ci.smul cn)
  have cπ : ContDiffAt ℝ 2 (fun y : V × (ℝ × ℝ) × ℝ => (y.1, y.2.1)) (v₀, (q₀, u₀ q₀)) := by fun_prop
  have cs : ContDiffAt ℝ 2 (fun y : V × (ℝ × ℝ) × ℝ => y.2.2) (v₀, (q₀, u₀ q₀)) := by fun_prop
  have cF' : ContDiffAt ℝ 2 (fun y : V × (ℝ × ℝ) × ℝ => (𝒳 (y.1, y.2.1), (Ω (𝒳 (y.1, y.2.1)))⁻¹ • n (y.1, y.2.1))) (v₀, (q₀, u₀ q₀)) := ContDiffAt.comp (v₀, (q₀, u₀ q₀)) (g := fun y => (𝒳 y, (Ω (𝒳 y))⁻¹ • n y)) cF cπ
  have cK : ContDiffAt ℝ 2 K (v₀, (q₀, u₀ q₀)) := contDiffAt_fst.comp _ (ContDiffAt.comp (v₀, (q₀, u₀ q₀)) (g := β) cβ (cF'.prodMk cs))
  -- the graphs in terms of `K`
  have ev : ∀ᶠ v in 𝓝 v₀, ∀ w : ℝ × ℝ → ℝ, auxiliaryChartGraph β (fun q => 𝒳 (v, q)) (chartNormal fun q => 𝒳 (v, q)) w =ᶠ[𝓝 q₀] fun q => K (v, (q, w q)) := by
    have := hd
    rw [nhds_prod_eq] at this
    refine this.curry.mono fun v hv w => hv.mono fun q hq => ?_
    have e : chartNormal (fun q => 𝒳 (v, q)) q = n (v, q) := congrArg unitCross (slice_fderiv (y := (v, q)) hq)
    simp only [auxiliaryChartGraph, e]
    rfl
  have t0 : Tendsto (fun p => u p q₀) l (𝓝 (u₀ q₀)) := ju 0
  have tx : Tendsto (fun p => (L p, (q₀, u p q₀))) l (𝓝 (v₀, (q₀, u₀ q₀))) := hL.prodMk_nhds (tendsto_const_nhds.prodMk_nhds t0)
  obtain ⟨d1, d2⟩ := slice_derivs_continuousAt cK
  have T1 : Tendsto (fun p => fderiv ℝ (fun y => K (L p, y)) (q₀, u p q₀)) l (𝓝 (fderiv ℝ (fun y => K (v₀, y)) (q₀, u₀ q₀))) := d1.tendsto.comp tx
  have T2 : Tendsto (fun p => fderiv ℝ (fderiv ℝ fun y => K (L p, y)) (q₀, u p q₀)) l (𝓝 (fderiv ℝ (fderiv ℝ fun y => K (v₀, y)) (q₀, u₀ q₀))) := d2.tendsto.comp tx
  have sliceC {v : V} {y : (ℝ × ℝ) × ℝ} (hh : ContDiffAt ℝ 2 K (v, y)) : ContDiffAt ℝ 2 (fun y => K (v, y)) y := ContDiffAt.comp y (g := K) hh (contDiffAt_const.prodMk contDiffAt_id)
  -- the derivatives of a graph
  let J1 : V → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → ExteriorAmbient := fun v w a s => fderiv ℝ (fun y => K (v, y)) (q₀, w q₀) (a, s)
  let J2 : V → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → ExteriorAmbient := fun v w a s b s' r =>
    fderiv ℝ (fderiv ℝ fun y => K (v, y)) (q₀, w q₀) (a, s) (b, s') + r • fderiv ℝ (fun y => K (v, y)) (q₀, w q₀) (0, 1)
  let Z : V → (ℝ × ℝ → ℝ) → Fin 5 → ExteriorAmbient := fun v w => ![J1 v w (1, 0) (vjet w q₀ 1), J1 v w (0, 1) (vjet w q₀ 2), J2 v w (1, 0) (vjet w q₀ 1) (1, 0) (vjet w q₀ 1) (vjet w q₀ 3),
    J2 v w (0, 1) (vjet w q₀ 2) (1, 0) (vjet w q₀ 1) (vjet w q₀ 4), J2 v w (0, 1) (vjet w q₀ 2) (0, 1) (vjet w q₀ 2) (vjet w q₀ 5)]
  have key {v : V} {w : ℝ × ℝ → ℝ} (h1 : auxiliaryChartGraph β (fun q => 𝒳 (v, q)) (chartNormal fun q => 𝒳 (v, q)) w =ᶠ[𝓝 q₀] fun q => K (v, (q, w q))) (h2 : ContDiffAt ℝ 2 K (v, (q₀, w q₀))) (h3 : ContDiffAt ℝ 2 w q₀) :
      surfaceEntries (auxiliaryChartGraph β (fun q => 𝒳 (v, q)) (chartNormal fun q => 𝒳 (v, q)) w) q₀ (.inl i) = Z v w i.2 i.1 := by
    obtain ⟨g1, g2⟩ := graph_jets (K := fun y => K (v, y)) (sliceC h2) h3
    rw [surfaceEntries_congr h1]
    refine (jetOf_eq_vjet (fun q => K (v, (q, w q))) i.1 i.2.succ q₀).trans (congrArg (fun x : ExteriorAmbient => x i.1) ?_)
    obtain ⟨i1, i2⟩ := i
    fin_cases i2
    exacts [g1 _, g1 _, g2 _ _, g2 _ _, g2 _ _]
  rw [key (ev.self_of_nhds u₀) cK hu₀]
  have same : ∀ᶠ p in l, Z (L p) (u p) i.2 i.1 = surfaceEntries (auxiliaryChartGraph β (fun q => 𝒳 (L p, q)) (chartNormal fun q => 𝒳 (L p, q)) (u p)) q₀ (.inl i) := by
    filter_upwards [hL.eventually ev, tx.eventually (cK.eventually (by simp)), hu] with p a1 a2 a3
    exact (key (a1 (u p)) a2 a3).symm
  refine Tendsto.congr' same ?_
  refine (EuclideanSpace.proj (𝕜 := ℝ) i.1).continuous.continuousAt.tendsto.comp (g := EuclideanSpace.proj (𝕜 := ℝ) i.1) (y := 𝓝 (Z v₀ u₀ i.2)) ?_
  have j1 (a : ℝ × ℝ) (m : Fin 6) : Tendsto (fun p => J1 (L p) (u p) a (vjet (u p) q₀ m)) l (𝓝 (J1 v₀ u₀ a (vjet u₀ q₀ m))) := tendsto_apply T1 (tendsto_const_nhds.prodMk_nhds (ju m))
  have j2 (a b : ℝ × ℝ) (m m' k : Fin 6) : Tendsto (fun p => J2 (L p) (u p) a (vjet (u p) q₀ m) b (vjet (u p) q₀ m') (vjet (u p) q₀ k)) l (𝓝 (J2 v₀ u₀ a (vjet u₀ q₀ m) b (vjet u₀ q₀ m') (vjet u₀ q₀ k))) :=
    (tendsto_apply (tendsto_apply T2 (tendsto_const_nhds.prodMk_nhds (ju m))) (tendsto_const_nhds.prodMk_nhds (ju m'))).add ((ju k).smul (tendsto_apply T1 tendsto_const_nhds))
  obtain ⟨i1, i2⟩ := i
  fin_cases i2
  exacts [j1 _ _, j1 _ _, j2 _ _ _ _ _, j2 _ _ _ _ _, j2 _ _ _ _ _]

theorem gdet_tendsto {P : Type*} {l : Filter P} {a : P → Entry → ℝ} {a₀ : Entry → ℝ} (h : ∀ i, Tendsto (fun p => a p (.inl i)) l (𝓝 (a₀ (.inl i)))) : Tendsto (fun p => gdet (a p)) l (𝓝 (gdet a₀)) := by
  have hdot (i j : Fin 5) : Tendsto (fun p => dot (a p) i j) l (𝓝 (dot a₀ i j)) := (((h _).mul (h _)).add ((h _).mul (h _))).add ((h _).mul (h _))
  exact ((hdot 0 0).mul (hdot 1 1)).sub ((hdot 0 1).mul (hdot 0 1))

theorem mean_tendsto {P : Type*} {l : Filter P} {a : P → Entry → ℝ} {a₀ : Entry → ℝ} (h : ∀ i, Tendsto (fun p => a p (.inl i)) l (𝓝 (a₀ (.inl i)))) (hg : 0 < gdet a₀) : Tendsto (fun p => mean (a p)) l (𝓝 (mean a₀)) := by
  have hdot (i j : Fin 5) : Tendsto (fun p => dot (a p) i j) l (𝓝 (dot a₀ i j)) := (((h _).mul (h _)).add ((h _).mul (h _))).add ((h _).mul (h _))
  have htrip (i : Fin 5) : Tendsto (fun p => trip (a p) i) l (𝓝 (trip a₀ i)) :=
    (((h _).mul (((h _).mul (h _)).sub ((h _).mul (h _)))).add ((h _).mul (((h _).mul (h _)).sub ((h _).mul (h _))))).add ((h _).mul (((h _).mul (h _)).sub ((h _).mul (h _))))
  have g := gdet_tendsto h
  have gi := g.inv₀ hg.ne'
  have si := (((Real.continuous_sqrt.tendsto _).comp g).inv₀ (Real.sqrt_pos.mpr hg).ne')
  have sf (i : Fin 5) : Tendsto (fun p => sff (a p) i) l (𝓝 (sff a₀ i)) := (htrip i).mul si
  exact ((((hdot 1 1).mul gi).mul (sf 2)).add (tendsto_const_nhds.mul ((((hdot 0 1).mul gi).neg).mul (sf 3)))).add (((hdot 0 0).mul gi).mul (sf 4))

/-- **The normalized curvature of the graph does not depend on the chart.** The immersion condition is on the graph in the new coordinates. -/
theorem chartCurvature_comp {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η U β) (hβ : ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η)) {X : ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hX : ContDiffAt ℝ 3 X (ψ v)) (inj : Injective (fderiv ℝ X (ψ v))) (hψ : ContDiffAt ℝ 3 ψ v) (hJ : 0 < planeJac ψ v) (hV : (X (ψ v), (Ω (X (ψ v)))⁻¹ • chartNormal X (ψ v)) ∈ U) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u (ψ v)) (hs : u (ψ v) ∈ ball (0 : ℝ) η) (hg : 0 < gdet (surfaceEntries (auxiliaryChartGraph β (fun v => X (ψ v)) (chartNormal fun v => X (ψ v)) fun v => u (ψ v)) v)) (r : ℝ) :
    chartCurvature β (fun v => X (ψ v)) r (fun v => u (ψ v)) v = chartCurvature β X r u (ψ v) := by
  have hψ2 : ContDiffAt ℝ 2 ψ v := hψ.of_le (by norm_num)
  have hX2 : ContDiffAt ℝ 2 X (ψ v) := hX.of_le (by norm_num)
  have cJ : ContinuousAt (planeJac ψ) v := by
    have c := (hψ.fderiv_right (m := 2) (by norm_num)).continuousAt
    have c1 (w : ℝ × ℝ) : ContinuousAt (fun q => fderiv ℝ ψ q w) v := c.clm_apply continuousAt_const
    exact ((c1 _).fst.mul (c1 _).snd).sub ((c1 _).snd.mul (c1 _).fst)
  have g : auxiliaryChartGraph β (fun v => X (ψ v)) (chartNormal fun v => X (ψ v)) (fun v => u (ψ v)) =ᶠ[𝓝 v] fun v => auxiliaryChartGraph β X (chartNormal X) u (ψ v) := by
    filter_upwards [cJ.eventually (lt_mem_nhds hJ), eventually_hasFDerivAt hψ2, hψ.continuousAt.eventually (eventually_hasFDerivAt hX2)] with q q1 q2 q3
    simp only [auxiliaryChartGraph, chartNormal_comp q3.differentiableAt q2.differentiableAt q1]
  have hG : ContDiffAt ℝ 2 (auxiliaryChartGraph β X (chartNormal X) u) (ψ v) := by
    have hN := ((inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp (ψ v) hX2).smul (chartNormal_contDiffAt hX inj)
    have b : ContDiffAt ℝ 2 (fun q => (β q).1) ((X (ψ v), (Ω (X (ψ v)))⁻¹ • chartNormal X (ψ v)), u (ψ v)) :=
      contDiff_fst.contDiffAt.comp _ ((hβ.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds ⟨hV, hs⟩)).of_le (by simp))
    exact ContDiffAt.comp (ψ v) (g := fun q => (β q).1) b ((hX2.prodMk hN).prodMk hu)
  have e := gdet_comp (Y := auxiliaryChartGraph β X (chartNormal X) u) (ψ := ψ) 0 0 (hG.differentiableAt (by norm_num)) (hψ.differentiableAt (by norm_num))
  have hg' : 0 < gdet (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) (ψ v)) := by
    rw [surfaceEntries_congr g] at hg
    exact (pos_iff_pos_of_mul_pos (lt_of_lt_of_eq hg e)).mp (by positivity)
  rw [chartCurvature, chartCurvature, mean_graph_comp fl hβ hX inj hψ hJ hV hu hs hg']

/-- **The normalized curvature at the moved point.** The charts `X p` read in the coordinates `ψ p` are represented by a local chart; the heights `u p` read in these coordinates converge at the point, with their derivatives of
order at most two, to the height `w` of the limit surface. -/
theorem IsLocalChart.moved_curvature_tendsto {P : Type*} {l : Filter P} {L : P → V} {p₀ : P} {S : Set (ℝ × ℝ)} {X : P → ℝ × ℝ → ExteriorAmbient} {ψ : P → ℝ × ℝ → ℝ × ℝ} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart l L p₀ S (fun p q => X p (ψ p q)) q₀ 𝒳) (hS : S ∈ 𝓝 q₀) (hp : pure p₀ ≤ l) {l' : Filter P} (hl : l' ≤ l) (hL : Tendsto L l (𝓝 (L p₀))) {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η U β)
    (hβ : ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η)) (ph : ∀ᶠ p in l, (X p (ψ p q₀), (Ω (X p (ψ p q₀)))⁻¹ • chartNormal (X p) (ψ p q₀)) ∈ U) (hψ : ∀ᶠ p in l, ContDiffAt ℝ 3 (ψ p) q₀ ∧ 0 < planeJac (ψ p) q₀)
    (hX : ∀ᶠ p in l, ContDiffAt ℝ 3 (X p) (ψ p q₀)) {u : P → ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hu : ∀ᶠ p in l', ContDiffAt ℝ 2 (u p) (ψ p q₀)) (hw : ContDiffAt ℝ 2 w (ψ p₀ q₀))
    (ju : ∀ m, Tendsto (fun p => vjet (fun q => u p (ψ p q)) q₀ m) l' (𝓝 (vjet (fun q => w (ψ p₀ q)) q₀ m))) (hs : w (ψ p₀ q₀) ∈ ball (0 : ℝ) η)
    (hg : 0 < gdet (surfaceEntries (auxiliaryChartGraph β (fun q => X p₀ (ψ p₀ q)) (chartNormal fun q => X p₀ (ψ p₀ q)) fun q => w (ψ p₀ q)) q₀)) {r : P → ℝ} {r₀ : ℝ} (hr : Tendsto r l' (𝓝 r₀)) :
    Tendsto (fun p => chartCurvature β (X p) (r p) (u p) (ψ p q₀)) l' (𝓝 (chartCurvature β (X p₀) r₀ w (ψ p₀ q₀))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [nhdsWithin_eq_nhds.mpr hS] at h4
  have ev : ∀ᶠ p in l, (fun q => X p (ψ p q)) =ᶠ[𝓝 q₀] fun q => 𝒳 (L p, q) := h4.curry
  have e₀ := hp ev
  have x₀ : X p₀ (ψ p₀ q₀) = 𝒳 (L p₀, q₀) := e₀.self_of_nhds
  have hψ₀ : ContDiffAt ℝ 3 (ψ p₀) q₀ ∧ 0 < planeJac (ψ p₀) q₀ := hp hψ
  have hX₀ : ContDiffAt ℝ 3 (X p₀) (ψ p₀ q₀) := hp hX
  have hd {p : P} (a : ContDiffAt ℝ 3 (ψ p) q₀) : ContDiffAt ℝ 2 (ψ p) q₀ := a.of_le (by norm_num)
  have ij {p : P} (g : 0 < gdet (surfaceEntries (fun q => 𝒳 (L p, q)) q₀)) (a5 : (fun q => X p (ψ p q)) =ᶠ[𝓝 q₀] fun q => 𝒳 (L p, q)) (a2 : ContDiffAt ℝ 3 (ψ p) q₀ ∧ 0 < planeJac (ψ p) q₀) (a3 : ContDiffAt ℝ 3 (X p) (ψ p q₀)) :
      Injective (fderiv ℝ (X p) (ψ p q₀)) := by
    have d := gdet_comp (Y := X p) (ψ := ψ p) 0 0 (a3.differentiableAt (by norm_num)) (a2.1.differentiableAt (by norm_num))
    rw [← surfaceEntries_congr a5] at g
    have g' : 0 < gdet (surfaceEntries (X p) (ψ p q₀)) := (pos_iff_pos_of_mul_pos (lt_of_lt_of_eq g d)).mp (by have := a2.2; positivity)
    rw [gdet_chart] at g'
    exact injective_of_cross (norm_ne_zero_iff.mp (pow_ne_zero_iff two_ne_zero |>.mp g'.ne'))
  have inj₀ : Injective (fderiv ℝ (fun q => 𝒳 (L p₀, q)) q₀) := by
    have a : gdet (surfaceEntries (fun q => 𝒳 (L p₀, q)) q₀) = gdet (entries (jetOf fun q => 𝒳 (L p₀, q)) 0 q₀) := rfl
    rw [← a, gdet_chart] at h2
    exact injective_of_cross (norm_ne_zero_iff.mp (pow_ne_zero_iff two_ne_zero |>.mp h2.ne'))
  have gr {p : P} (hp : (fun q => X p (ψ p q)) =ᶠ[𝓝 q₀] fun q => 𝒳 (L p, q)) (f : ℝ × ℝ → ℝ) : auxiliaryChartGraph β (fun q => X p (ψ p q)) (chartNormal fun q => X p (ψ p q)) f =ᶠ[𝓝 q₀]
      auxiliaryChartGraph β (fun q => 𝒳 (L p, q)) (chartNormal fun q => 𝒳 (L p, q)) f := by
    filter_upwards [hp, hp.fderiv (𝕜 := ℝ)] with q a b
    simp only [auxiliaryChartGraph, chartNormal, a, b]
  have n₀ : chartNormal (fun q => 𝒳 (L p₀, q)) q₀ = chartNormal (X p₀) (ψ p₀ q₀) := by
    rw [← chartNormal_comp (hX₀.differentiableAt (by norm_num)) (hψ₀.1.differentiableAt (by norm_num)) hψ₀.2]
    simp only [chartNormal, e₀.fderiv_eq]
  have ph₁ : (𝒳 (L p₀, q₀), (Ω (𝒳 (L p₀, q₀)))⁻¹ • chartNormal (fun q => 𝒳 (L p₀, q)) q₀) ∈ U := by
    rw [n₀, ← x₀]
    exact hp ph
  have w₀ : ContDiffAt ℝ 2 (fun q => w (ψ p₀ q)) q₀ := ContDiffAt.comp q₀ (g := w) hw (hd hψ₀.1)
  have cu : ∀ᶠ p in l', ContDiffAt ℝ 2 (fun q => u p (ψ p q)) q₀ := (hu.and (hl hψ)).mono fun p a => ContDiffAt.comp q₀ (g := u p) a.1 (hd a.2.1)
  have T := graph_entries_tendsto fl hβ h1 inj₀ ph₁ (hL.mono_left hl) cu w₀ ju hs
  have hg₁ := hg
  rw [surfaceEntries_congr (gr e₀ _)] at hg₁
  have M := mean_tendsto T hg₁
  have g1 := (gdet_tendsto T).eventually (lt_mem_nhds hg₁)
  have key : ∀ᶠ p in l, 0 < gdet (surfaceEntries (fun q => 𝒳 (L p, q)) q₀) := by
    have c : ContinuousAt (fun v => gdet (surfaceEntries (fun q => 𝒳 (v, q)) q₀)) (L p₀) := gdet_tendsto fun i => ?_
    · exact hL.eventually (c.eventually (lt_mem_nhds h2))
    have e (v : V) : surfaceEntries (fun q => 𝒳 (v, q)) q₀ (.inl i) = vjet (fun q => 𝒳 (v, q)) q₀ i.2.succ i.1 := jetOf_eq_vjet (fun q => 𝒳 (v, q)) i.1 i.2.succ q₀
    simp only [e]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i.1).continuous.continuousAt.comp (vjet_slice_continuousAt (h1.of_le (by norm_num)) i.2.succ)
  have ws : Tendsto (fun p => W (𝒳 (L p, q₀))) l' (𝓝 (W (𝒳 (L p₀, q₀)))) :=
    (h3.continuousAt.comp (f := fun v => 𝒳 (v, q₀)) (ContinuousAt.comp (g := 𝒳) (f := fun v : V => (v, q₀)) h1.continuousAt (by fun_prop))).tendsto.comp (hL.mono_left hl)
  have small := (ju 0).eventually (isOpen_ball.mem_nhds hs)
  have s₀ : W (𝒳 (L p₀, q₀)) * r₀ ^ 2 * mean (surfaceEntries (auxiliaryChartGraph β (fun q => 𝒳 (L p₀, q)) (chartNormal fun q => 𝒳 (L p₀, q)) fun q => w (ψ p₀ q)) q₀) = chartCurvature β (X p₀) r₀ w (ψ p₀ q₀) := by
    rw [← chartCurvature_comp fl hβ hX₀ (ij (hp key) e₀ hψ₀ hX₀) hψ₀.1 hψ₀.2 (hp ph) hw hs hg r₀]
    exact (chartCurvature_congr (β := β) e₀ (EventuallyEq.refl _ _)).symm
  rw [← s₀]
  refine ((ws.mul (hr.pow 2)).mul M).congr' ?_
  filter_upwards [hl ph, hl hψ, hl hX, hu, hl ev, g1, hl key, small] with p a1 a2 a3 a4 a5 a6 a7 a8
  rw [← surfaceEntries_congr (gr a5 _)] at a6
  rw [← chartCurvature_comp fl hβ a3 (ij a7 a5 a2 a3) a2.1 a2.2 a1 a4 a8 a6 (r p)]
  exact (chartCurvature_congr (β := β) a5 (EventuallyEq.refl _ _)).symm


end Steklov.Realization.Analytic
