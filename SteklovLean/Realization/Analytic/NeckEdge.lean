module

public import SteklovLean.Realization.Analytic.HalfTraceOperator
public import SteklovLean.Realization.Analytic.NeckActualTrace
public import SteklovLean.Realization.Analytic.NeckCoordinateTensorFields
public import SteklovLean.Realization.Analytic.NeckHalfC1NormalTrace
public import SteklovLean.Realization.Finite.EdgeNeumann

@[expose] public section

/-! **lem:conormal for the ends of an actual half neck.** Near the end the surface is the graph of `G` in the sphere chart, `Z = (r cos φ, r sin φ, G)` with `r = a cosh σ`. The auxiliary
metric in the chart is `|dZ|²/m`, `m = (1+|Z|²/4)² - x²`. At `φ = ±π/2` the Neumann condition of `G` makes `m` and the metric coefficients stationary in `φ`, and `g_{σφ} = 0`. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal RealInnerProductSpace
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.StackOuter Holder Neck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- The radial and the angular derivative of the graph with gradient `(x, y)` at the angle `φ`. -/
def radD (x y φ : ℝ) : ℝ := x * Real.cos φ + y * Real.sin φ
def angD (r x y φ : ℝ) : ℝ := r * (-(x * Real.sin φ) + y * Real.cos φ)
/-- The conformal denominator `(1+|Z|²/4)² - x²`. -/
def confD (r g φ : ℝ) : ℝ := (1 + (r ^ 2 + g ^ 2) / 4) ^ 2 - (r * Real.cos φ) ^ 2
/-- `r √(m g_{φφ}/det g)` and `-g_{σφ}/g_{φφ}` times it; `r' = a sinh σ`. -/
def edgeK1 (r r' x y g φ : ℝ) : ℝ :=
  r * √(confD r g φ * (r ^ 2 + angD r x y φ ^ 2) / (r' ^ 2 * (r ^ 2 * (1 + radD x y φ ^ 2) + angD r x y φ ^ 2)))
def edgeK2 (r r' x y g φ : ℝ) : ℝ := edgeK1 r r' x y g φ * -(r' * radD x y φ * angD r x y φ / (r ^ 2 + angD r x y φ ^ 2))

/-- The coefficients at the edge. -/
theorem edge_calculus {r r' φ d : ℝ} {x y g : ℝ → ℝ} (hr : 0 < r) (hr1 : r < 1) (hr' : r' ≠ 0) (hφ : Real.cos φ = 0) (h0 : x φ = 0) (hx : HasDerivAt x d φ) (hy : HasDerivAt y 0 φ)
    (hg : HasDerivAt g 0 φ) : HasDerivAt (fun s => edgeK1 r r' (x s) (y s) (g s) s) 0 φ ∧ edgeK2 r r' (x φ) (y φ) (g φ) φ = 0 ∧
      ∃ d', HasDerivAt (fun s => edgeK2 r r' (x s) (y s) (g s) s) d' φ := by
  have c := Real.hasDerivAt_cos φ
  have s := Real.hasDerivAt_sin φ
  have a0 : angD r (x φ) (y φ) φ = 0 := by simp [angD, h0, hφ]
  have dr : HasDerivAt (fun s => radD (x s) (y s) s) 0 φ := ((hx.mul c).add (hy.mul s)).congr_deriv (by rw [h0, hφ]; ring)
  obtain ⟨e, da⟩ : ∃ e, HasDerivAt (fun s => angD r (x s) (y s) s) e φ := ⟨_, ((hx.mul s).neg.add (hy.mul c)).const_mul r⟩
  have dN : HasDerivAt (fun s => r ^ 2 + angD r (x s) (y s) s ^ 2) 0 φ := ((da.pow 2).const_add (r ^ 2)).congr_deriv (by rw [a0]; simp)
  have dM : HasDerivAt (fun s => confD r (g s) s) 0 φ :=
    (((((hg.pow 2).const_add (r ^ 2)).div_const 4).const_add 1).pow 2 |>.sub ((c.const_mul r).pow 2)).congr_deriv (by rw [hφ]; simp)
  have dD : HasDerivAt (fun s => r' ^ 2 * (r ^ 2 * (1 + radD (x s) (y s) s ^ 2) + angD r (x s) (y s) s ^ 2)) 0 φ :=
    (((((dr.pow 2).const_add 1).const_mul (r ^ 2)).add (da.pow 2)).const_mul (r' ^ 2)).congr_deriv (by rw [a0]; simp)
  have pN : 0 < r ^ 2 + angD r (x φ) (y φ) φ ^ 2 := by positivity
  have pD : 0 < r' ^ 2 * (r ^ 2 * (1 + radD (x φ) (y φ) φ ^ 2) + angD r (x φ) (y φ) φ ^ 2) := by positivity
  have pM : 0 < confD r (g φ) φ := by
    have : confD r (g φ) φ = (1 + (r ^ 2 + g φ ^ 2) / 4) ^ 2 := by rw [confD, hφ]; ring
    rw [this]
    positivity
  have dq := (dM.mul dN).div dD pD.ne'
  have pq := div_pos (mul_pos pM pN) pD
  have d1 : HasDerivAt (fun s => edgeK1 r r' (x s) (y s) (g s) s) 0 φ := ((dq.sqrt pq.ne').const_mul r).congr_deriv (by simp)
  refine ⟨d1, by rw [edgeK2, a0]; simp, _, d1.mul ((((dr.const_mul r').mul da).div dN pN.ne').neg)⟩

/-- The graph in polar coordinates. -/
def polarGraph (a : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ExteriorAmbient :=
  vec (a * Real.cosh p.1 * Real.cos p.2) (a * Real.cosh p.1 * Real.sin p.2) (G (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2))

theorem polarGraph_deriv {a : ℝ} {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hG : DifferentiableAt ℝ G (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2)) :
    let x := fderiv ℝ G (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2) (1, 0)
    let y := fderiv ℝ G (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2) (0, 1)
    DifferentiableAt ℝ (polarGraph a G) p ∧
    fderiv ℝ (polarGraph a G) p (1, 0) = vec (a * Real.sinh p.1 * Real.cos p.2) (a * Real.sinh p.1 * Real.sin p.2) (a * Real.sinh p.1 * radD x y p.2) ∧
    fderiv ℝ (polarGraph a G) p (0, 1) = vec (-(a * Real.cosh p.1 * Real.sin p.2)) (a * Real.cosh p.1 * Real.cos p.2) (angD (a * Real.cosh p.1) x y p.2) := by
  intro x y
  let q := fun p : ℝ × ℝ => (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2)
  have dq : Differentiable ℝ q := by
    simp only [q]; fun_prop
  have dG : DifferentiableAt ℝ (fun p => G (q p)) p := DifferentiableAt.comp p (show DifferentiableAt ℝ G (q p) from hG) (dq p)
  have dZ : DifferentiableAt ℝ (polarGraph a G) p :=
    (((differentiable_fst.comp dq) p).smul_const _ |>.add (((differentiable_snd.comp dq) p).smul_const _)).add (dG.smul_const _)
  have lin (v : ℝ × ℝ) : fderiv ℝ G (q p) v = v.1 * x + v.2 * y := by
    have : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]; rfl
  have l1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have l2 : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  refine ⟨dZ, ?_, ?_⟩
  · have h1 := HasFDerivAt.comp_hasDerivAt p.1 (show HasFDerivAt (polarGraph a G) _ (p.1, p.2) from dZ.hasFDerivAt) l1
    have c1 : HasDerivAt (fun s => a * Real.cosh s * Real.cos p.2) (a * Real.sinh p.1 * Real.cos p.2) p.1 := ((Real.hasDerivAt_cosh p.1).const_mul a).mul_const _
    have c2 : HasDerivAt (fun s => a * Real.cosh s * Real.sin p.2) (a * Real.sinh p.1 * Real.sin p.2) p.1 := ((Real.hasDerivAt_cosh p.1).const_mul a).mul_const _
    have c3 := HasFDerivAt.comp_hasDerivAt p.1 (show HasFDerivAt G _ (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2) from hG.hasFDerivAt) (c1.prodMk c2)
    refine (h1.unique (vec_deriv c1 c2 c3)).trans ?_
    congr 1
    refine (lin _).trans ?_
    simp only [radD]; ring
  · have h1 := HasFDerivAt.comp_hasDerivAt p.2 (show HasFDerivAt (polarGraph a G) _ (p.1, p.2) from dZ.hasFDerivAt) l2
    have c1 : HasDerivAt (fun s => a * Real.cosh p.1 * Real.cos s) (-(a * Real.cosh p.1 * Real.sin p.2)) p.2 := ((Real.hasDerivAt_cos p.2).const_mul _).congr_deriv (by ring)
    have c2 : HasDerivAt (fun s => a * Real.cosh p.1 * Real.sin s) (a * Real.cosh p.1 * Real.cos p.2) p.2 := (Real.hasDerivAt_sin p.2).const_mul _
    have c3 := HasFDerivAt.comp_hasDerivAt p.2 (show HasFDerivAt G _ (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2) from hG.hasFDerivAt) (c1.prodMk c2)
    refine (h1.unique (vec_deriv c1 c2 c3)).trans ?_
    congr 1
    refine (lin _).trans ?_
    simp only [angD]; ring

/-- **The coefficients of the auxiliary conormal of a graph in the sphere chart**, on the side `x ≥ 0`. -/
theorem side_coefficients {a : ℝ} (ha : 0 < a) {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) (hc : 0 ≤ Real.cos p.2)
    (hG : DifferentiableAt ℝ G (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2)) (hZ : ‖polarGraph a G p‖ < 1 / 4)
    {Y : ℝ × ℝ → ExteriorAmbient} (hY : Y =ᶠ[𝓝 p] fun q => sphereChart (polarGraph a G q)) (w : Fin 6 → ℝ × ℝ → ℝ) :
    let q := (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2)
    let x := fderiv ℝ G q (1, 0)
    let y := fderiv ℝ G q (0, 1)
    a * Real.cosh p.1 * (1 / articleAuxiliaryRadialOmegaAmbient (Y p) * con1 (entries (jetOf Y) w p)) = edgeK1 (a * Real.cosh p.1) (a * Real.sinh p.1) x y (G q) p.2 ∧
      a * Real.cosh p.1 * (1 / articleAuxiliaryRadialOmegaAmbient (Y p) * con2 (entries (jetOf Y) w p)) = edgeK2 (a * Real.cosh p.1) (a * Real.sinh p.1) x y (G q) p.2 := by
  intro q x y
  obtain ⟨dZ, z1, z2⟩ := polarGraph_deriv (a := a) (G := G) (p := p) hG
  set Z := polarGraph a G p with hZd
  have r0 : 0 < a * Real.cosh p.1 := mul_pos ha (Real.cosh_pos _)
  have r1 : a * Real.sinh p.1 ≠ 0 := mul_ne_zero ha.ne' (by rwa [Ne, Real.sinh_eq_zero])
  have hd : 0 < sphereChartDenom Z := sphereChartDenom_pos_of_norm_lt_one Z (by linarith)
  have Zx : Z 0 = a * Real.cosh p.1 * Real.cos p.2 := by simp [hZd, polarGraph, vec]
  have Zn : ‖Z‖ ^ 2 = (a * Real.cosh p.1) ^ 2 + G q ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hZd, polarGraph, vec_inner]
    linear_combination (a * Real.cosh p.1) ^ 2 * Real.sin_sq_add_cos_sq p.2
  have Zx0 : 0 ≤ Z 0 := by rw [Zx]; exact mul_nonneg r0.le hc
  have hdx : 0 < sphereChartDenom Z + 2 * Z 0 := by linarith
  have fY (v : ℝ × ℝ) : fderiv ℝ Y p v = fderiv ℝ sphereChart Z (fderiv ℝ (polarGraph a G) p v) := by
    rw [hY.fderiv_eq]
    have h1 : DifferentiableAt ℝ sphereChart (polarGraph a G p) := (sphereChart_contDiffAt_of_denom_ne Z hd.ne').differentiableAt (by simp)
    rw [fderiv_fun_comp p h1 dZ]
    rfl
  have Yp : Y p = sphereChart Z := hY.self_of_nhds
  -- the metric
  have ent (v v' : ℝ × ℝ) : (fderiv ℝ Y p v) 0 * (fderiv ℝ Y p v') 0 + (fderiv ℝ Y p v) 1 * (fderiv ℝ Y p v') 1 + (fderiv ℝ Y p v) 2 * (fderiv ℝ Y p v') 2 =
      inner ℝ (fderiv ℝ (polarGraph a G) p v) (fderiv ℝ (polarGraph a G) p v') / sphereChartDenom Z ^ 2 := by
    rw [← sphereChart_fderiv_inner Z _ _ hd.ne', ← fY, ← fY, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  set I1 := radD x y p.2 with hI1
  set I2 := angD (a * Real.cosh p.1) x y p.2 with hI2
  set r := a * Real.cosh p.1 with hr
  set r' := a * Real.sinh p.1 with hr'
  set δ := sphereChartDenom Z with hδ
  have sc := Real.sin_sq_add_cos_sq p.2
  have g11 : dot (entries (jetOf Y) w p) 0 0 = r' ^ 2 * (1 + I1 ^ 2) / δ ^ 2 := by
    refine (ent (1, 0) (1, 0)).trans ?_
    rw [z1, vec_inner]; congr 1; linear_combination r' ^ 2 * sc
  have g12 : dot (entries (jetOf Y) w p) 0 1 = r' * I1 * I2 / δ ^ 2 := by
    refine (ent (1, 0) (0, 1)).trans ?_
    rw [z1, z2, vec_inner]; congr 1; ring
  have g22 : dot (entries (jetOf Y) w p) 1 1 = (r ^ 2 + I2 ^ 2) / δ ^ 2 := by
    refine (ent (0, 1) (0, 1)).trans ?_
    rw [z2, vec_inner]; congr 1; linear_combination r ^ 2 * sc
  have pN : 0 < r ^ 2 + I2 ^ 2 := by positivity
  have pD : 0 < r' ^ 2 * (r ^ 2 * (1 + I1 ^ 2) + I2 ^ 2) := by positivity
  have det : gdet (entries (jetOf Y) w p) = r' ^ 2 * (r ^ 2 * (1 + I1 ^ 2) + I2 ^ 2) / δ ^ 4 := by
    rw [gdet, g11, g12, g22]; field_simp; ring
  have i1 : i11 (entries (jetOf Y) w p) = δ ^ 2 * (r ^ 2 + I2 ^ 2) / (r' ^ 2 * (r ^ 2 * (1 + I1 ^ 2) + I2 ^ 2)) := by
    rw [i11, det, g22]; field_simp
  have i2 : i12 (entries (jetOf Y) w p) = i11 (entries (jetOf Y) w p) * -(r' * I1 * I2 / (r ^ 2 + I2 ^ 2)) := by
    rw [i1, i12, det, g12]; field_simp
  have p1 : 0 < i11 (entries (jetOf Y) w p) := by rw [i1]; positivity
  -- the factor
  have nb := sphereChart_norm_bounds Z hZ Zx0
  have om : 1 / articleAuxiliaryRadialOmegaAmbient (Y p) = ‖sphereChart Z‖ := by
    rw [Yp, articleAuxiliaryRadialOmegaAmbient, articleAuxiliaryRadialOmegaProfile_eq_inv (by linarith [nb.1]) nb.2, one_div, inv_inv]
  have nsq : ‖sphereChart Z‖ ^ 2 = (δ + 2 * Z 0) / δ := by rw [sphereChart_norm_sq_eq_reflected_denom_div Z hd.ne', sphereChartPlaneReflection_denom]
  have cf : confD r (G q) p.2 = δ * (δ + 2 * Z 0) := by
    rw [confD, ← Zn, ← Zx, hδ, sphereChartDenom]; ring
  have k1 : r * (1 / articleAuxiliaryRadialOmegaAmbient (Y p) * con1 (entries (jetOf Y) w p)) = edgeK1 r r' x y (G q) p.2 := by
    rw [om, con1, edgeK1, ← hI1, ← hI2]
    congr 1
    have e0 : ‖sphereChart Z‖ = √(‖sphereChart Z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    rw [e0, ← Real.sqrt_mul (by positivity), nsq, i1, cf]
    congr 1
    field_simp
  refine ⟨k1, ?_⟩
  have sq := Real.sqrt_pos.mpr p1
  have c2 : con2 (entries (jetOf Y) w p) = con1 (entries (jetOf Y) w p) * -(r' * I1 * I2 / (r ^ 2 + I2 ^ 2)) := by
    rw [con2, con1, i2]
    have := Real.mul_self_sqrt p1.le
    field_simp
    linear_combination (I1 * I2) * this
  rw [c2, edgeK2, ← k1, ← hI1, ← hI2]
  ring

/-- **Near an edge of the cut**: the coefficients of the trace are, on the open side, functions with zero derivative, respectively zero value, at the edge `φ = e π/2`. -/
theorem edge_trace {a t e : ℝ} (ha : 0 < a) (ht : t ≠ 0) (he : e = 1 ∨ e = -1) {h : ℝ × ℝ → ℝ} (hN : ∀ᶠ y in 𝓝 (e * (a * Real.cosh t)), edgeNeumann h y)
    (hsm : (a * Real.cosh t) ^ 2 + h (0, e * (a * Real.cosh t)) ^ 2 < 1 / 16) {Y : ℝ × ℝ → ExteriorAmbient} (w : Fin 6 → ℝ × ℝ → ℝ)
    (hY : ∀ φ : ℝ, |φ| < Real.pi / 2 → Y =ᶠ[𝓝 (t, φ)] fun q => sphereChart (polarGraph a h q)) :
    ∃ K1 K2 : ℝ → ℝ, HasDerivAt K1 0 (e * (Real.pi / 2)) ∧ K2 (e * (Real.pi / 2)) = 0 ∧ (∃ d, HasDerivAt K2 d (e * (Real.pi / 2))) ∧
      ∀ᶠ φ in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] (e * (Real.pi / 2)),
        a * Real.cosh t * (1 / articleAuxiliaryRadialOmegaAmbient (Y (t, φ)) * con1 (entries (jetOf Y) w (t, φ))) = K1 φ ∧
        a * Real.cosh t * (1 / articleAuxiliaryRadialOmegaAmbient (Y (t, φ)) * con2 (entries (jetOf Y) w (t, φ))) = K2 φ := by
  set r := a * Real.cosh t with hr
  set φe := e * (Real.pi / 2) with hφe
  have r0 : 0 < r := mul_pos ha (Real.cosh_pos _)
  have co : Real.cos φe = 0 := by rcases he with rfl | rfl <;> simp [hφe]
  have si : Real.sin φe = e := by rcases he with rfl | rfl <;> simp [hφe]
  have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨G, sG, eG, nG⟩ := hN.self_of_nhds
  obtain ⟨U, hU, pU, eU⟩ := mem_nhdsWithin.mp eG
  let q : ℝ → ℝ × ℝ := fun φ => (r * Real.cos φ, r * Real.sin φ)
  have q0 : q φe = (0, e * r) := by simp only [q, co, si]; ext <;> simp [mul_comm]
  have dq (φ : ℝ) : HasDerivAt q (r * -Real.sin φ, r * Real.cos φ) φ := ((Real.hasDerivAt_cos φ).const_mul r).prodMk ((Real.hasDerivAt_sin φ).const_mul r)
  have dqe : HasDerivAt q (-(e * r), 0) φe := (dq φe).congr_deriv (by rw [co, si]; ext <;> simp [mul_comm])
  have cq : ContinuousAt q φe := (dq φe).continuousAt
  -- the normal derivative vanishes along the edge
  have edge0 : ∀ᶠ y in 𝓝 (e * r), fderiv ℝ G (0, y) (1, 0) = 0 := by
    have line : Continuous fun y : ℝ => ((0 : ℝ), y) := by fun_prop
    have e1 : ∀ᶠ y in 𝓝 (e * r), ((0 : ℝ), y) ∈ U := line.continuousAt.eventually (hU.mem_nhds pU)
    have e2 : ∀ᶠ y in 𝓝 (e * r), ContDiffAt ℝ 2 G (0, y) := line.continuousAt.eventually (sG.eventually (by simp))
    filter_upwards [hN, e1, e2] with y ⟨G', sG', eG', nG'⟩ y1 y2
    have l : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) 0 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have d1 := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (show HasFDerivAt G _ ((0 : ℝ), y) from (y2.differentiableAt (by norm_num)).hasFDerivAt) l).hasDerivWithinAt (s := Ici 0)
    have d2 := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (show HasFDerivAt G' _ ((0 : ℝ), y) from (sG'.differentiableAt (by norm_num)).hasFDerivAt) l).hasDerivWithinAt (s := Ici 0)
    have t1 : Tendsto (fun s : ℝ => (s, y)) (𝓝[Ici 0] 0) (𝓝[halfPlane] ((0 : ℝ), y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨l.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with s hs using (show (0 : ℝ) ≤ s from hs)⟩
    have ev : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), G (s, y) = G' (s, y) := by
      have e3 : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), (s, y) ∈ U := (l.continuousAt.eventually (hU.mem_nhds y1)).filter_mono nhdsWithin_le_nhds
      filter_upwards [t1.eventually eG', e3, self_mem_nhdsWithin] with s s1 s2 s3
      exact (eU ⟨s2, s3⟩).symm.trans s1
    have m0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
    have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d1 (d2.congr_of_eventuallyEq ev (ev.self_of_nhdsWithin m0))
    exact this.trans nG'
  have dG : DifferentiableAt ℝ (fderiv ℝ G) (0, e * r) := (sG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let H := fderiv ℝ (fderiv ℝ G) (0, e * r)
  have dX (v : ℝ × ℝ) : HasDerivAt (fun φ => fderiv ℝ G (q φ) v) (H (-(e * r), 0) v) φe := by
    have h1 := HasFDerivAt.comp_hasDerivAt φe (show HasFDerivAt (fderiv ℝ G) H (q φe) by rw [q0]; exact dG.hasFDerivAt) dqe
    exact h1.clm_apply (hasDerivAt_const φe v) |>.congr_deriv (by simp)
  have H12 : H (0, 1) (1, 0) = 0 := by
    have l : HasDerivAt (fun y : ℝ => ((0 : ℝ), y)) ((0 : ℝ), (1 : ℝ)) (e * r) := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h1 := HasFDerivAt.comp_hasDerivAt (e * r) (show HasFDerivAt (fderiv ℝ G) H ((0 : ℝ), e * r) from dG.hasFDerivAt) l
    have h2 : HasDerivAt (fun y => fderiv ℝ G (0, y) (1, 0)) (H (0, 1) (1, 0)) (e * r) := h1.clm_apply (hasDerivAt_const _ ((1 : ℝ), (0 : ℝ))) |>.congr_deriv (by simp)
    exact h2.unique ((hasDerivAt_const (e * r) (0 : ℝ)).congr_of_eventuallyEq edge0)
  have sym : H (1, 0) (0, 1) = 0 := by
    have := sG.isSymmSndFDerivAt (by simp)
    exact (this (1, 0) (0, 1)).trans H12
  have dX2 : HasDerivAt (fun φ => fderiv ℝ G (q φ) (0, 1)) 0 φe := (dX (0, 1)).congr_deriv (by
    have : ((-(e * r), 0) : ℝ × ℝ) = (-(e * r)) • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [this, map_smul]
    change -(e * r) * H (1, 0) (0, 1) = 0
    rw [sym, mul_zero])
  have dg : HasDerivAt (fun φ => G (q φ)) 0 φe := by
    have h1 := HasFDerivAt.comp_hasDerivAt φe (show HasFDerivAt G (fderiv ℝ G (0, e * r)) (q φe) by rw [q0]; exact (sG.differentiableAt (by norm_num)).hasFDerivAt) dqe
    refine h1.congr_deriv ?_
    have : ((-(e * r), 0) : ℝ × ℝ) = (-(e * r)) • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [this, map_smul, nG, smul_zero]
  have r1 : r < 1 := by
    have := sq_nonneg (h (0, e * r))
    nlinarith
  obtain ⟨k1, k2, k3⟩ := edge_calculus r0 r1 (mul_ne_zero ha.ne' (by rwa [Ne, Real.sinh_eq_zero]) : a * Real.sinh t ≠ 0) co (by rw [q0]; exact nG) (dX (1, 0)) dX2 dg
  refine ⟨fun φ => edgeK1 r (a * Real.sinh t) (fderiv ℝ G (q φ) (1, 0)) (fderiv ℝ G (q φ) (0, 1)) (G (q φ)) φ,
    fun φ => edgeK2 r (a * Real.sinh t) (fderiv ℝ G (q φ) (1, 0)) (fderiv ℝ G (q φ) (0, 1)) (G (q φ)) φ, k1, k2, k3, ?_⟩
  have G0 : G (0, e * r) = h (0, e * r) := (eU ⟨pU, le_refl (0 : ℝ)⟩).symm
  have nb : ∀ᶠ φ in 𝓝 φe, r ^ 2 + G (q φ) ^ 2 < 1 / 16 := by
    have c : ContinuousAt (fun φ => r ^ 2 + G (q φ) ^ 2) φe := (dg.continuousAt.pow 2).const_add _
    refine c.eventually (gt_mem_nhds ?_)
    beta_reduce
    rw [q0, G0]; exact hsm
  have e1 : ∀ᶠ φ in 𝓝 φe, q φ ∈ U := cq.eventually (hU.mem_nhds (by rw [q0]; exact pU))
  have e2 : ∀ᶠ φ in 𝓝 φe, ContDiffAt ℝ 2 G (q φ) := cq.eventually (by rw [q0]; exact sG.eventually (by simp))
  filter_upwards [nb.filter_mono nhdsWithin_le_nhds, e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with φ n1 n2 n3 n4
  have cφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo n4
  have Zn : ‖polarGraph a G (t, φ)‖ < 1 / 4 := by
    have : ‖polarGraph a G (t, φ)‖ ^ 2 = r ^ 2 + G (q φ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, polarGraph, vec_inner]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [this]; linarith
  have loc : Y =ᶠ[𝓝 (t, φ)] fun q => sphereChart (polarGraph a G q) := by
    let Qm : ℝ × ℝ → ℝ × ℝ := fun p => (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2)
    have cQ : Continuous Qm := by simp only [Qm]; fun_prop
    have m1 : ∀ᶠ p in 𝓝 (t, φ), Qm p ∈ U := cQ.continuousAt.eventually (hU.mem_nhds n2)
    have m2 : ∀ᶠ p in 𝓝 (t, φ), 0 < (Qm p).1 := (continuous_fst.comp cQ).continuousAt.eventually (lt_mem_nhds (mul_pos r0 cφ))
    filter_upwards [hY φ (abs_lt.mpr n4), m1, m2] with p p1 p2 p3
    rw [p1]
    have : h (Qm p) = G (Qm p) := eU ⟨p2, p3.le⟩
    simp only [polarGraph]
    rw [show h (a * Real.cosh p.1 * Real.cos p.2, a * Real.cosh p.1 * Real.sin p.2) = _ from this]
  exact side_coefficients ha (p := (t, φ)) ht cφ.le (n3.differentiableAt (by norm_num)) Zn loc w

theorem half_jet_sub {α : ℝ≥0} (f g : HalfNeumannC1Jet α) (x : NeckHalfAngle) : (f - g).val.val.1 x = f.val.val.1 x - g.val.val.1 x := rfl

theorem half_sub_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (L T : V →L[ℝ] HalfNeumannC1Jet α) (u : V) (x : NeckHalfAngle) :
    ((L - T) u).val.val.1 x = (L u).val.val.1 x - (T u).val.val.1 x := by rw [_root_.sub_apply, half_jet_sub]

theorem half_sub_norm {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] (L T : V →L[ℝ] E) : ‖L - T - L‖ ≤ ‖T‖ := by
  rw [sub_sub_cancel_left, norm_neg]

/-- A Neumann height at the edge: `u_σ` is stationary in `φ` and `u_φ = 0`. -/
theorem half_height_edge {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : ArticleBrokenHalfNeckHeight hS α) (t : Icc (-S) S) (right : Bool) :
    HasDerivAt (fun s => heightJet hS U.val 1 (t.1, s)) 0 (halfAngleEndpoint right).1 ∧ (∃ d', HasDerivAt (fun s => heightJet hS U.val 2 (t.1, s)) d' (halfAngleEndpoint right).1) ∧
      heightJet hS U.val 2 (t.1, (halfAngleEndpoint right).1) = 0 := by
  have hjt (m : Fin 6) (s : ℝ) : heightJet hS U.val m (t.1, s) = values (neckC2CoordinateLinear S α m U.val.val) (t, (s : AddCircle (2 * Real.pi))) := by
    unfold heightJet; rw [projIcc_val]
  have en : neckNeumannSideAngle right = (halfAngleEndpoint right).1 := by cases right <;> rfl
  have inv := (mem_neckAngularInvariantJetSubmodule_iff hS α U.val).mp U.property
  have z1 := angularInvariantJet_side_mixed_value_zero hS U.val inv t right
  have z2 := angularInvariantJet_side_angular_value_zero hS U.val inv t right
  rw [en] at z1 z2
  simp only [hjt]
  exact ⟨(neckC2HolderJet_radial_first_angular_hasDerivAt U.val t _).congr_deriv z1, ⟨_, neckC2HolderJet_angular_first_angular_hasDerivAt U.val t _⟩, z2⟩

theorem edge_defect {u v K1 K2 : ℝ → ℝ} {x d d' : ℝ} (k1 : HasDerivAt K1 0 x) (k2 : K2 x = 0) (k3 : HasDerivAt K2 d x) (d1 : HasDerivAt u 0 x) (d2 : HasDerivAt v d' x) (z : v x = 0) :
    HasDerivAt (fun s => u s - (K1 s * u s + K2 s * v s)) 0 x := (d1.sub ((k1.mul d1).add (k3.mul d2))).congr_deriv (by rw [z, k2]; ring)

theorem defect_split (W : ExteriorAmbient → ℝ) (c₀ : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (w u : Fin 6 → ℝ × ℝ → ℝ) (a t : ℝ) (s : ℝ) {k l : ℝ}
    (h1 : a * Real.cosh t * (W c₀ / W (Y (t, s)) * con1 (entries (jetOf Y) w (t, s))) = k) (h2 : a * Real.cosh t * (W c₀ / W (Y (t, s)) * con2 (entries (jetOf Y) w (t, s))) = l) :
    traceDefect W c₀ Y w a t u s = u 1 (t, s) - (k * u 1 (t, s) + l * u 2 (t, s)) := by
  simp only [traceDefect, conormal]
  rw [← h1, ← h2]
  ring

/-- The trace operator from bounds of the coefficients of the defect and their behaviour at the two endpoints. -/
theorem half_trace_of_coefficients {S a M : ℝ} {α : ℝ≥0} (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) (hS : 0 < S) (hB : 0 ≤ M) (t : Icc (-S) S) (Y : ℝ × ℝ → ExteriorAmbient) (W : ExteriorAmbient → ℝ)
    (c₀ : ExteriorAmbient) (w : Fin 6 → ℝ × ℝ → ℝ)
    (co : ∀ φ₀ : ℝ, |φ₀| < Real.pi / 2 → HB1 {s | s ∈ ball φ₀ 1 ∧ |s| < Real.pi / 2} α M (traceDefect W c₀ Y w a t.1 (sigmaJet t.1)) ∧
      HB1 {s | s ∈ ball φ₀ 1 ∧ |s| < Real.pi / 2} α M (traceDefect W c₀ Y w a t.1 (phiJet φ₀)))
    (edge : ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ K1 K2 : ℝ → ℝ, HasDerivAt K1 0 (e * (Real.pi / 2)) ∧ K2 (e * (Real.pi / 2)) = 0 ∧ (∃ d, HasDerivAt K2 d (e * (Real.pi / 2))) ∧
      ∀ᶠ φ in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] (e * (Real.pi / 2)),
        a * Real.cosh t.1 * (W c₀ / W (Y (t.1, φ)) * con1 (entries (jetOf Y) w (t.1, φ))) = K1 φ ∧
        a * Real.cosh t.1 * (W c₀ / W (Y (t.1, φ)) * con2 (entries (jetOf Y) w (t.1, φ))) = K2 φ) :
    ∃ T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] HalfNeumannC1Jet α,
      (∀ U, ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → (T U).val.val.1 x =
        a * Real.cosh t.1 * (W c₀ / W (Y (t.1, x.1)) * conormal (entries (jetOf Y) w (t.1, x.1)) fun m => heightJet hS.le U.val m (t.1, x.1))) ∧
      ‖T - neckHalfC1RadialTraceCLM hS.le α t‖ ≤ 4 * (8 * M) := by
  let F : ArticleBrokenHalfNeckHeight hS.le α → ℝ → ℝ := fun U => traceDefect W c₀ Y w a t.1 (heightJet hS.le U.val)
  have hjt (U : NeckC2HolderJet hS.le α) (m : Fin 6) (s : ℝ) : heightJet hS.le U m (t.1, s) = values (neckC2CoordinateLinear S α m U.val) (t, (s : AddCircle (2 * Real.pi))) := by
    unfold heightJet; rw [projIcc_val]
  have key := half_C1_operator hα (by exact_mod_cast hα1) F
    (fun U V φ => by
      have e : heightJet hS.le (U + V).val = _ := heightJet_add hS.le U.val V.val
      simp only [F]; rw [e]; simp only [traceDefect, conormal]; ring)
    (fun r U φ => by
      have e : heightJet hS.le (r • U).val = _ := heightJet_smul hS.le r U.val
      simp only [F]; rw [e]; simp only [traceDefect, conormal]; ring) (mul_nonneg (by norm_num) hB : 0 ≤ 8 * M)
    (fun U φ₀ hφ => by
      obtain ⟨c1, c2⟩ := co φ₀ hφ
      obtain ⟨s1, s2⟩ := slice_HB1 hS.le U.val t {s | s ∈ ball φ₀ 1 ∧ |s| < Real.pi / 2}
      have m := HB1.add (HB1.mul hB (norm_nonneg U.val) c1 s1) (HB1.mul hB (norm_nonneg U.val) c2 s2)
      exact HB1.congr_on (HB1.mono' m (le_of_eq (by change _ = 8 * M * ‖U.val‖; ring))) fun s _ => traceDefect_eq W _ Y _ a t.1 t.1 φ₀ _ s)
    (fun U right => by
      obtain ⟨e, he, ee⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (halfAngleEndpoint right).1 = e * (Real.pi / 2) := by
        cases right
        · exact ⟨-1, Or.inr rfl, (neg_one_mul _).symm⟩
        · exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
      obtain ⟨K1, K2, k1, k2, ⟨d, k3⟩, k4⟩ := edge e he
      rw [← ee] at k1 k2 k3 k4
      obtain ⟨d1, ⟨d', d2⟩, z3⟩ := half_height_edge hS.le U t right
      refine ⟨_, edge_defect k1 k2 k3 d1 d2 z3, ?_⟩
      filter_upwards [k4] with s hs
      exact defect_split W c₀ Y w _ a t.1 s hs.1 hs.2)
  refine key.elim fun T hT => ⟨neckHalfC1RadialTraceCLM hS.le α t - T, fun U x hx => ?_, ?_⟩
  · have e := half_sub_apply (neckHalfC1RadialTraceCLM hS.le α t) T U x
    have e1 : heightJet hS.le U.val 1 (t.1, x.1) = values U.val.val.2.1 (t, (x.1 : AddCircle (2 * Real.pi))) := hjt U.val 1 x.1
    refine e.trans ((congrArg₂ (fun p q : ℝ => p - q) ((neckHalfC1RadialTraceCLM_values hS.le α t U x).trans e1.symm) (hT.1 U x hx)).trans ?_)
    simp only [F, traceDefect]
    exact sub_sub_cancel _ _
  · exact (half_sub_norm (neckHalfC1RadialTraceCLM hS.le α t) T).trans hT.2

/-- **The derivative trace of an actual half neck near its ends**, `S - 1/2 < |t| ≤ S`: the normalized auxiliary conormal derivative maps the Neumann heights of def:broken to
`T_H^{1,α}`, that is, its `φ`-derivative vanishes at `φ = ±π/2`, and it differs from the trace of `∂_σ` by `160 C √τ`. The hypotheses on `I` are the Neumann condition and the
smallness of the interpolated graph at the two edge points of the cut. -/
theorem half_neck_trace {χ ψ : ℝ → ℝ} {S a k b c ρ C : ℝ} {α : ℝ≥0} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison true χ ψ S a k b c α ρ C B I)
    (hψ : ∀ x, -(1 / 2) ≤ x → ψ x = 1) (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hS : 0 < S) (hS1 : 1 ≤ S) (hcut : a * Real.cosh S = 5 / 2 * ρ) (hρ : 0 ≤ ρ)
    (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (t : Icc (-S) S) (ht1 : S - 1 / 2 < |t.1|)
    (hN : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ᶠ y in 𝓝 (e * (a * Real.cosh t.1)), edgeNeumann (fun v => I (SignType.sign t.1) ⟨v.1, v.2⟩) y)
    (hsm : ∀ e : ℝ, e = 1 ∨ e = -1 → (a * Real.cosh t.1) ^ 2 + I (SignType.sign t.1) ⟨0, e * (a * Real.cosh t.1)⟩ ^ 2 < 1 / 16) :
    let Y := neckPiece true χ ψ S a k b c B I
    let W := fun X => articleAuxiliaryRadialOmegaAmbient (0 + Q X)
    ∃ T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] HalfNeumannC1Jet α,
      (∀ U, ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → (T U).val.val.1 x =
        a * Real.cosh t.1 * (W (bridgeCentre true) / W (Y (t.1, x.1)) * conormal (entries (jetOf Y) (neckFactor 0 Q Y) (t.1, x.1)) fun m => heightJet hS.le U.val m (t.1, x.1))) ∧
      ‖T - neckHalfC1RadialTraceCLM hS.le α t‖ ≤ 160 * C * ρ := by
  have hB : 0 ≤ 5 * C * ρ := by clear h; positivity
  have hB' : 4 * (8 * (5 * C * ρ)) ≤ 160 * C * ρ := by clear h; linarith
  have ht : |t.1| ≤ S := abs_le.mpr t.2
  have t0 : t.1 ≠ 0 := fun e => by rw [e, abs_zero] at ht1; clear h; linarith
  have nQ (X : ExteriorAmbient) : articleAuxiliaryRadialOmegaAmbient (0 + Q X) = articleAuxiliaryRadialOmegaAmbient X := by
    simp only [zero_add, articleAuxiliaryRadialOmegaAmbient, LinearIsometryEquiv.norm_map]
  have n1 : ‖bridgeCentre true‖ = 1 := by simp [bridgeCentre, sphereChartXAxis]
  have hP : 1 ≤ ‖0 + Q (bridgeCentre true)‖ := by rw [zero_add, LinearIsometryEquiv.norm_map, n1]
  have p4 : Real.pi / 2 ≤ 4 := by clear h; linarith [Real.pi_lt_d2]
  have co := fun (φ₀ : ℝ) (hφ : |φ₀| < Real.pi / 2) => trace_coefficients h α.coe_nonneg hα1 hC ha hcut hρ hP (t := t.1) (φ₀ := φ₀) ht (hφ.le.trans p4)
  intro Y W
  -- the surface near the cut
  have loc (φ : ℝ) : Y =ᶠ[𝓝 (t.1, φ)] fun q => sphereChart (polarGraph a (fun v => I (SignType.sign t.1) ⟨v.1, v.2⟩) q) := by
    have o1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), S - 1 / 2 < |q.1| := (continuous_abs.comp continuous_fst).continuousAt.eventually (lt_mem_nhds ht1)
    have o2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), SignType.sign q.1 = SignType.sign t.1 := by
      rcases lt_or_gt_of_ne t0 with s | s
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), q.1 < 0 := continuous_fst.continuousAt.eventually (gt_mem_nhds s)
        filter_upwards [this] with q hq
        rw [sign_neg hq, sign_neg s]
      · have : ∀ᶠ q : ℝ × ℝ in 𝓝 (t.1, φ), 0 < q.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds s)
        filter_upwards [this] with q hq
        rw [sign_pos hq, sign_pos s]
    clear h co
    filter_upwards [o1, o2] with q q1 q2
    have z : endShift true χ ψ S a k b c q = 0 := by
      simp only [endShift, hψ _ (by linarith : -(1 / 2) ≤ |q.1| - S), sub_self, zero_mul]; rfl
    have rc : ringC a q = ⟨a * Real.cosh q.1 * Real.cos q.2, a * Real.cosh q.1 * Real.sin q.2⟩ := by simp only [ringC, mul_assoc]
    simp only [Y, neckPiece, ite_eq_right (not_le.mpr (by linarith : S - 1 < |q.1|)), z, add_zero, q2, ringSurface, rc, polarGraph, ite_true]
  have edge := fun (e : ℝ) (he : e = 1 ∨ e = -1) => edge_trace ha t0 he (hN e he) (hsm e he) (neckFactor 0 Q Y) fun φ _ => loc φ
  clear h loc hN hsm
  change ∀ φ₀ : ℝ, |φ₀| < Real.pi / 2 → HB1 {s | s ∈ ball φ₀ 1 ∧ (true = true → |s| < Real.pi / 2)} α (5 * C * ρ) (traceDefect W (bridgeCentre true) Y (neckFactor 0 Q Y) a t.1 (sigmaJet t.1)) ∧
    HB1 {s | s ∈ ball φ₀ 1 ∧ (true = true → |s| < Real.pi / 2)} α (5 * C * ρ) (traceDefect W (bridgeCentre true) Y (neckFactor 0 Q Y) a t.1 (phiJet φ₀)) at co
  have W1 : W (bridgeCentre true) = 1 := by
    simp only [W]
    rw [nQ, articleAuxiliaryRadialOmegaAmbient, n1, articleAuxiliaryRadialOmegaProfile_eq_inv one_pos (by norm_num), inv_one]
  have WY (x : ℝ × ℝ) : W (Y x) = articleAuxiliaryRadialOmegaAmbient (Y x) := nQ _
  clear_value Y W
  refine (half_trace_of_coefficients hα hα1 hS hB t Y W (bridgeCentre true) (neckFactor 0 Q Y) (fun φ₀ hφ => ?_) fun e he => ?_).elim fun T hT => ⟨T, hT.1, hT.2.trans hB'⟩
  · have eJ : {s : ℝ | s ∈ ball φ₀ 1 ∧ (true = true → |s| < Real.pi / 2)} = {s | s ∈ ball φ₀ 1 ∧ |s| < Real.pi / 2} := by ext s; simp
    rw [← eJ]
    exact co φ₀ hφ
  · simp only [W1, WY]
    exact edge e he


end Steklov.Realization.Analytic.Jets
