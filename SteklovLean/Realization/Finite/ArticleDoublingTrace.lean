module

public import SteklovLean.Realization.Finite.ArticleStackingTaylor
public import SteklovLean.Realization.Finite.ArticleStackingVerticalJet

@[expose] public section

/-! Trace cancellation for the actual annulus in the half-centre chart. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open scoped ContDiff

theorem flat_graph_curve_second {G : ℝ × ℝ → ℝ} {H : ℝ → ℝ × ℝ} {K : ℝ → ℝ}
    {t : ℝ} {v : ℝ × ℝ} (hs : ContDiffAt ℝ ∞ G 0) (hg : G 0 = 0)
    (hd : fderiv ℝ G 0 = 0) (hh : ContDiffAt ℝ ∞ H t) (hv : HasDerivAt H v t)
    (h0 : H t = 0) (hk : ContDiffAt ℝ ∞ K t) :
    HasDerivAt (deriv (fun s => G (H s) * K s))
      (fderiv ℝ (fderiv ℝ G) 0 v v * K t) t := by
  have sg : ContDiffAt ℝ ∞ G (H t) := h0.symm ▸ hs
  have eq : deriv (fun s => G (H s) * K s) =ᶠ[𝓝 t]
      fun s => fderiv ℝ G (H s) (deriv H s) * K s + G (H s) * deriv K s := by
    filter_upwards [hh.continuousAt.tendsto.eventually
      ((sg.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)),
      (hh.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num),
      (hk.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)] with s g h k
    exact ((g.differentiableAt_one.hasFDerivAt.comp_hasDerivAt s
      h.differentiableAt_one.hasDerivAt).mul k.differentiableAt_one.hasDerivAt).deriv
  have d := ((sg.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt.comp_hasDerivAt
    t hv).clm_apply (((hh.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasDerivAt).clm_apply (hasDerivAt_const t (1:ℝ)))
  have h := (d.mul (hk.differentiableAt (by simp)).hasDerivAt).add
    (((sg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv).mul
      (((hk.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasDerivAt).clm_apply (hasDerivAt_const t (1:ℝ))))
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  exact h.congr_deriv (by simp [h0,hg,hd,hv.deriv,show fderiv ℝ H t 1 = v from hv.deriv])

theorem flat_sphere_curve_second {G : ℝ × ℝ → ℝ} {H : ℝ → ℝ × ℝ}
    {X V : ℝ → ExteriorAmbient} {R : ExteriorAmbient} {t : ℝ} {v : ℝ × ℝ}
    (hs : ContDiffAt ℝ ∞ G 0) (hg : G 0 = 0) (hd : fderiv ℝ G 0 = 0)
    (hh : ContDiffAt ℝ ∞ H t) (hv : HasDerivAt H v t) (h0 : H t = 0)
    (hx : ContDiffAt ℝ ∞ X t) (hx0 : X t = sphereChartXAxis)
    (dx : ∀ s, HasDerivAt X (V s) s) (dv : HasDerivAt V R t)
    (eq : ∀ᶠ s in 𝓝 t, (sphereChartInverse (X s)).ofLp 2 = G (H s)) :
    fderiv ℝ (fderiv ℝ G) 0 v v = R.ofLp 2 := by
  let K := fun s => ‖X s + sphereChartXAxis‖^2 / 4
  have hk : ContDiffAt ℝ ∞ K t := by
    simp only [K,sphereChart_norm_sq_coords]
    fun_prop
  have k0 : K t = 1 := by
    norm_num [K,hx0,sphereChart_norm_sq_coords,sphereChartXAxis]
  have id : (fun s => G (H s) * K s) =ᶠ[𝓝 t] fun s => (X s).ofLp 2 := by
    have ne : K t ≠ 0 := by rw [k0]; norm_num
    filter_upwards [eq,hk.continuousAt.eventually_ne ne] with s he hn
    have h : ‖X s + sphereChartXAxis‖^2 ≠ 0 :=
      fun e => hn (by simp [K,e])
    rw [← he,sphereChartInverse_second_transverse_coord]
    unfold K
    have hn0 : ‖X s + sphereChartXAxis‖ ≠ 0 := by exact fun e => h (by rw [e]; norm_num)
    field_simp
    ring
  let L : ExteriorAmbient →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have id' : deriv (fun s => G (H s) * K s) =ᶠ[𝓝 t] L ∘ V :=
    id.deriv.trans (Eventually.of_forall fun s =>
      (L.hasFDerivAt.comp_hasDerivAt s (dx s)).deriv)
  have d := flat_graph_curve_second hs hg hd hh hv h0 hk
  rw [k0,mul_one] at d
  exact d.unique ((L.hasFDerivAt.comp_hasDerivAt t dv).congr_of_eventuallyEq id')

theorem annulus_graph_diagonal {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {e : stackBaseChart} {G : ℝ × ℝ → ℝ}
    (he : (Real.artanh c,θ) ∈ e.source)
    (hs : ContDiffAt ℝ ∞ G 0) (hg : G 0 = 0) (hd : fderiv ℝ G 0 = 0)
    (graph : ∀ w ∈ e.target, articleAnnulusVerticalParam c θ (e.symm w) = (w,G w)) :
    let r := (articleAnnulusInverseFrameLinear c θ 0 (AnnulusGraph.radial c (Real.artanh c) θ)).ofLp 2
    c^2 * fderiv ℝ (fderiv ℝ G) 0 (1,0) (1,0) = r ∧
    c^2 * fderiv ℝ (fderiv ℝ G) 0 (0,1) (0,1) = -r := by
  let t := Real.artanh c
  let L := articleAnnulusInverseFrameLinear c θ 0
  let F := articleAnnulusVerticalParam c θ
  let H := fun q => (F q).1
  let P := fun q : ℝ × ℝ => L (annulusPosition c q.1 q.2)
  have hp : ContDiff ℝ ∞ P := by
    apply L.contDiff.comp (f := fun q : ℝ × ℝ => annulusPosition c q.1 q.2)
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;>
      simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop
  have p0 : P (t,θ) = sphereChartXAxis := articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0
  have h0 : H (t,θ) = 0 := by
    simp [H,F,t,articleAnnulusVerticalParam,articleAnnulusVerticalCoordinates,
      articleActualAnnulusChart_center hc hc1]
  have sh : ContDiffAt ℝ ∞ H (t,θ) := (articleAnnulusVerticalParam_contDiffAt hc hc1 θ).fst
  have dh : HasFDerivAt H (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t,θ) :=
    articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ
  have eq : ∀ᶠ q in 𝓝 (t,θ), (sphereChartInverse (P q)).ofLp 2 = G (H q) := by
    filter_upwards [e.open_source.mem_nhds he] with q hq
    have h := graph (e q) (e.map_source hq)
    rw [e.left_inv hq] at h
    change (F q).2 = G (F q).1
    rw [show F q = _ from h]
  have dt : HasDerivAt (fun s : ℝ => (s,θ)) (1,0) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have da : HasDerivAt (fun s : ℝ => (t,s)) (0,1) θ :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have a := flat_sphere_curve_second (H := H ∘ fun s => (s,θ)) (X := P ∘ fun s => (s,θ))
    (V := fun s => L (annulusTimeVector c s θ)) hs hg hd
    (sh.comp (f := fun s : ℝ => (s,θ)) t (by fun_prop)) (dh.comp_hasDerivAt t dt) h0
    (hp.contDiffAt.comp (f := fun s : ℝ => (s,θ)) t (by fun_prop)) p0
    (fun s => L.hasFDerivAt.comp_hasDerivAt s (annulus_time_derivative c s θ))
    (L.hasFDerivAt.comp_hasDerivAt t (AnnulusGraph.time_second c t θ))
    (dt.continuousAt.tendsto.eventually eq)
  have b := flat_sphere_curve_second (H := H ∘ fun s => (t,s)) (X := P ∘ fun s => (t,s))
    (V := fun s => L (annulusAngleVector c t s)) hs hg hd
    (sh.comp (f := fun s : ℝ => (t,s)) θ (by fun_prop)) (dh.comp_hasDerivAt θ da) h0
    (hp.contDiffAt.comp (f := fun s : ℝ => (t,s)) θ (by fun_prop)) p0
    (fun s => L.hasFDerivAt.comp_hasDerivAt s (annulus_angle_derivative c t s))
    (L.hasFDerivAt.comp_hasDerivAt θ (AnnulusGraph.angle_second c t θ))
    (da.continuousAt.tendsto.eventually eq)
  simp only [smul_apply,ContinuousLinearMap.id_apply,map_smul,
    smul_eq_mul,map_neg,PiLp.neg_apply] at a b
  constructor
  · rw [sq,mul_assoc]; exact a
  · rw [sq,mul_assoc]; exact b

theorem annulus_graph_trace_zero {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {e : stackBaseChart} {G : ℝ × ℝ → ℝ}
    (he : (Real.artanh c,θ) ∈ e.source)
    (hs : ContDiffAt ℝ ∞ G 0) (hg : G 0 = 0) (hd : fderiv ℝ G 0 = 0)
    (graph : ∀ w ∈ e.target, articleAnnulusVerticalParam c θ (e.symm w) = (w,G w)) :
    stackTrace G = 0 := by
  obtain ⟨a,b⟩ := annulus_graph_diagonal hc hc1 he hs hg hd graph
  apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
  unfold stackTrace
  dsimp only
  linear_combination a + b

end SteklovLean.Realization.Finite.BridgeScale
