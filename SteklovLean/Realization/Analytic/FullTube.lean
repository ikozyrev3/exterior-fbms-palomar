module

public import SteklovLean.Realization.Analytic.AnnulusSheetOperator
public import SteklovLean.Realization.Analytic.UniformTube
public import SteklovLean.Realization.Finite.ArticleFullPlacement

@[expose] public section

/-! **prop:operator, the cuts at the full centres.** The full centres of the doubling tend to infinity as `d → 0`. There the auxiliary metric is Euclidean, and the normal
tube of the catenoid at the scale `λ(t)` depends only on `a = tanh t` and `b = 1/cosh t`, `a² + b² = 1`. Hence the chart maps and the constants of the cut identification
are uniform for all `c`, all angles and all `t` with `λ(t) ≥ 12`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "V" => ℂ × ℝ

/-- `cosh (t + u) / cosh t` and `sinh (t + u) / cosh t` for `a = tanh t`. -/
def shiftCosh (a u : ℝ) : ℝ := Real.cosh u + a * Real.sinh u
def shiftSinh (a u : ℝ) : ℝ := Real.sinh u + a * Real.cosh u

/-- The Euclidean normal tube at the scale `λ(t)` in real coordinates. -/
def flatTube (z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ)) : (ℝ × ℝ) × ℝ :=
  let a := z.1.1; let b := z.1.2; let u := z.2.1.1; let v := z.2.1.2; let s := z.2.2
  ((a * (shiftCosh a u * Real.cos v - 1) + b ^ 2 * u + s * (b * shiftSinh a u - a * b * Real.cos v) / shiftCosh a u,
    shiftCosh a u * Real.sin v - s * b * Real.sin v / shiftCosh a u),
    -b * (shiftCosh a u * Real.cos v - 1) + a * b * u + s * (b ^ 2 * Real.cos v + a * shiftSinh a u) / shiftCosh a u)

/-- The same map in the coordinates of the chart. -/
def fullModel (q : ℝ × ℝ) (y : V) : V :=
  let w := flatTube (q, ((y.1.re, y.1.im), y.2))
  (⟨w.1.1, w.1.2⟩, w.2)

theorem flatTube_smooth {z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ)} (hz : shiftCosh z.1.1 z.2.1.1 ≠ 0) : ContDiffAt ℝ ∞ flatTube z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) => shiftCosh z.1.1 z.2.1.1) z := by unfold shiftCosh; fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) => shiftSinh z.1.1 z.2.1.1) z := by unfold shiftSinh; fun_prop
  unfold flatTube
  exact ((by fun_prop (disch := assumption) : ContDiffAt ℝ ∞ _ z).prodMk (by fun_prop (disch := assumption))).prodMk (by fun_prop (disch := assumption))

theorem fullModel_joint {z : (ℝ × ℝ) × V} (hz : shiftCosh z.1.1 z.2.1.re ≠ 0) : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V => fullModel z.1 z.2) z := by
  have h1 : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × V => (z.1, ((z.2.1.re, z.2.1.im), z.2.2))) :=
    contDiff_fst.prodMk (((Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd.snd)
  have h2 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V => flatTube (z.1, ((z.2.1.re, z.2.1.im), z.2.2))) z :=
    ContDiffAt.comp z (g := flatTube) (f := fun z : (ℝ × ℝ) × V => (z.1, ((z.2.1.re, z.2.1.im), z.2.2))) (flatTube_smooth hz) h1.contDiffAt
  exact ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h2.fst).prodMk h2.snd

theorem fullModel_zero (q : ℝ × ℝ) : fullModel q 0 = 0 := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [fullModel, flatTube, shiftCosh]

/-- The differential at the centre is the identity. -/
theorem fullModel_deriv {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 = 1) : fderiv ℝ (fullModel q) 0 = ContinuousLinearMap.id ℝ V := by
  obtain ⟨a, b⟩ := q
  change a ^ 2 + b ^ 2 = 1 at hq
  have hd : HasFDerivAt (fullModel (a, b)) (fderiv ℝ (fullModel (a, b)) 0) 0 := by
    have h : ContDiffAt ℝ ∞ (fun y : V => fullModel (a, b) y) 0 := ContDiffAt.comp (0 : V) (g := fun z : (ℝ × ℝ) × V => fullModel z.1 z.2) (f := fun y => ((a, b), y))
      (fullModel_joint (by simp [shiftCosh])) (contDiffAt_const.prodMk contDiffAt_id)
    exact (h.differentiableAt (by simp)).hasFDerivAt
  refine ContinuousLinearMap.ext fun l => ?_
  obtain ⟨⟨l₁, l₂⟩, l₃⟩ := l
  have p : HasDerivAt (fun r : ℝ => r • ((⟨l₁, l₂⟩, l₃) : V)) (⟨l₁, l₂⟩, l₃) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((⟨l₁, l₂⟩, l₃) : V)
  have d1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) p (by simp)
  have lin (m : ℝ) : HasDerivAt (fun r : ℝ => r * m) m 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const m
  have dc : HasDerivAt (fun r : ℝ => Real.cosh (r * l₁)) 0 0 := by simpa using (lin l₁).cosh
  have ds : HasDerivAt (fun r : ℝ => Real.sinh (r * l₁)) l₁ 0 := by simpa using (lin l₁).sinh
  have dC : HasDerivAt (fun r : ℝ => shiftCosh a (r * l₁)) (a * l₁) 0 := (dc.add (ds.const_mul a)).congr_deriv (zero_add _)
  have dS : HasDerivAt (fun r : ℝ => shiftSinh a (r * l₁)) l₁ 0 := (ds.add (dc.const_mul a)).congr_deriv (by ring)
  have dcos : HasDerivAt (fun r : ℝ => Real.cos (r * l₂)) 0 0 := by simpa using (lin l₂).cos
  have dsin : HasDerivAt (fun r : ℝ => Real.sin (r * l₂)) l₂ 0 := by simpa using (lin l₂).sin
  have C0 : shiftCosh a (0 * l₁) = 1 := by simp [shiftCosh]
  have S0 : shiftSinh a (0 * l₁) = a := by simp [shiftSinh]
  have ne : shiftCosh a (0 * l₁) ≠ 0 := by rw [C0]; exact one_ne_zero
  let w : ℝ → (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) := fun r => ((a, b), ((r * l₁, r * l₂), r * l₃))
  have Cw : shiftCosh (w 0).1.1 (w 0).2.1.1 = 1 := C0
  have C1 : shiftCosh a 0 = 1 := by simp [shiftCosh]
  have S1 : shiftSinh a 0 = a := by simp [shiftSinh]
  have e1 : HasDerivAt (fun r => (flatTube (w r)).1.1) l₁ 0 := by
    refine ((((((dC.mul dcos).sub_const 1).const_mul a).add ((lin l₁).const_mul (b ^ 2))).add (((lin l₃).mul ((dS.const_mul b).sub (dcos.const_mul (a * b)))).div dC ne)) : HasDerivAt (fun r => (flatTube (w r)).1.1) _ 0).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, C0, S0, Cw, C1, S1, zero_mul, Real.cos_zero]
    linear_combination l₁ * hq
  have e2 : HasDerivAt (fun r => (flatTube (w r)).1.2) l₂ 0 := by
    refine (((dC.mul dsin).sub ((((lin l₃).mul_const b).mul dsin).div dC ne)) : HasDerivAt (fun r => (flatTube (w r)).1.2) _ 0).congr_deriv ?_
    simp only [Pi.mul_apply, C0, Cw, C1, zero_mul, Real.sin_zero]
    ring
  have e3 : HasDerivAt (fun r => (flatTube (w r)).2) l₃ 0 := by
    refine ((((((dC.mul dcos).sub_const 1).const_mul (-b)).add ((lin l₁).const_mul (a * b))).add (((lin l₃).mul ((dcos.const_mul (b ^ 2)).add (dS.const_mul a))).div dC ne)) : HasDerivAt (fun r => (flatTube (w r)).2) _ 0).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply, C0, S0, Cw, C1, S1, zero_mul, Real.cos_zero]
    linear_combination l₃ * hq
  have d2 := ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (e1.prodMk e2)).prodMk e3
  exact d1.unique (HasDerivAt.congr_of_eventuallyEq d2 (Eventually.of_forall fun r => by
    have h1 : (r • ((⟨l₁, l₂⟩, l₃) : V)).1.re = r * l₁ := by rw [Prod.smul_fst, Complex.smul_re, smul_eq_mul]
    have h2 : (r • ((⟨l₁, l₂⟩, l₃) : V)).1.im = r * l₂ := by rw [Prod.smul_fst, Complex.smul_im, smul_eq_mul]
    have h3 : (r • ((⟨l₁, l₂⟩, l₃) : V)).2 = r * l₃ := rfl
    simp only [Function.comp_apply, fullModel, h1, h2, h3]
    rfl))

/-- The normal tube at a full centre in the frame of the centre: `w = λ(t) ((t' - t) + i (θ' - θ))`, `s` the normal distance. -/
def fullTube {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) (y : V) : V :=
  chartSplit ((fullFrame hc hc1 t θ).symm (endpoint (normalPhase c (t + y.1.re / annulusRadius c t, θ + y.1.im / annulusRadius c t), y.2) - annulusPosition c t θ))

/-- The coordinates of a vector in the frame of a full centre. -/
theorem fullFrame_symm {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) (Z : ExteriorAmbient) :
    chartSplit ((fullFrame hc hc1 t θ).symm Z) = ((⟨inner ℝ Z (annulusTimeVector c t θ) / annulusRadius c t, inner ℝ Z (annulusAngleVector c t θ) / annulusRadius c t⟩ : ℂ),
      inner ℝ Z (annulusNormal t θ)) := by
  obtain ⟨h0, h1, h2⟩ := fullAxes_components hc hc1 t θ ((fullFrame hc hc1 t θ).symm Z)
  have e : fullAxes c t θ ((fullFrame hc hc1 t θ).symm Z) = Z := (fullFrame hc hc1 t θ).apply_symm_apply Z
  rw [e] at h0 h1 h2
  have hr := (annulusRadius_pos hc hc1 t).ne'
  rw [h0, h1, h2, mul_div_cancel_right₀ _ hr, mul_div_cancel_right₀ _ hr]
  rfl

theorem shiftCosh_eq (t u : ℝ) : Real.cosh (t + u) = Real.cosh t * shiftCosh (Real.tanh t) u ∧ Real.sinh (t + u) = Real.cosh t * shiftSinh (Real.tanh t) u := by
  have h := (Real.cosh_pos t).ne'
  constructor
  · rw [Real.cosh_add, shiftCosh, Real.tanh_eq_sinh_div_cosh]; field_simp
  · rw [Real.sinh_add, shiftSinh, Real.tanh_eq_sinh_div_cosh]; field_simp; ring

/-- The tube is the rescaled model. -/
theorem fullTube_model {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) {y : V} (h4 : 4 ≤ annulusRadius c (t + y.1.re / annulusRadius c t)) (hs : |y.2| ≤ 1 / 2) :
    fullTube hc hc1 t θ y = annulusRadius c t • fullModel (Real.tanh t, (Real.cosh t)⁻¹) ((annulusRadius c t)⁻¹ • y) := by
  obtain ⟨⟨y₁, y₂⟩, s⟩ := y
  have hl := (annulusRadius_pos hc hc1 t).ne'
  have hh := (Real.cosh_pos t).ne'
  have hν := (neckScale_pos hc hc1).ne'
  let u := y₁ / annulusRadius c t
  let v := y₂ / annulusRadius c t
  have hN : ‖annulusNormal (t + u) (θ + v)‖ = 1 := by
    have h := annulusNormal_unit (t + u) (θ + v)
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal (t + u) (θ + v))]
  have e0 : endpoint (normalPhase c (t + u, θ + v), s) = annulusPosition c (t + u) (θ + v) + s • annulusNormal (t + u) (θ + v) :=
    Jets.endpoint_flat (h4.trans (Jets.radius_le_norm c _ _)) hN hs
  have hy1 : y₁ = neckScale c * Real.cosh t * u := by simp only [u, annulusRadius]; field_simp
  have hC : Real.cosh (t + u) ≠ 0 := (Real.cosh_pos _).ne'
  obtain ⟨c1, c2⟩ := shiftCosh_eq t u
  have hC' : shiftCosh (Real.tanh t) u ≠ 0 := by intro h; rw [h, mul_zero] at c1; exact hC c1
  have trig := Real.sin_sq_add_cos_sq θ
  have hyp := Real.cosh_sq t
  have th := Real.tanh_eq_sinh_div_cosh t
  have th' := Real.tanh_eq_sinh_div_cosh (t + u)
  change chartSplit ((fullFrame hc hc1 t θ).symm (endpoint (normalPhase c (t + u, θ + v), s) - annulusPosition c t θ)) = _
  rw [e0, fullFrame_symm]
  have ev : ((annulusRadius c t)⁻¹ • (((⟨y₁, y₂⟩ : ℂ), s) : V)) = ((⟨u, v⟩ : ℂ), s / annulusRadius c t) := by
    refine Prod.ext (Complex.ext ?_ ?_) (inv_mul_eq_div _ _)
    · rw [Prod.smul_fst, Complex.smul_re, smul_eq_mul]; exact inv_mul_eq_div _ _
    · rw [Prod.smul_fst, Complex.smul_im, smul_eq_mul]; exact inv_mul_eq_div _ _
  rw [ev]
  generalize hCe : shiftCosh (Real.tanh t) u = C at *
  generalize hS : shiftSinh (Real.tanh t) u = S at *
  have hν' : 0 < neckScale c := neckScale_pos hc hc1
  have eS : Real.tanh (t + u) = S / C := by rw [th', c1, c2]; field_simp
  have X0 (r φ : ℝ) : (annulusPosition c r φ).ofLp 0 = neckScale c * Real.cosh r * Real.cos φ := rfl
  have X1 (r φ : ℝ) : (annulusPosition c r φ).ofLp 1 = neckScale c * Real.cosh r * Real.sin φ := rfl
  have X2 (r φ : ℝ) : (annulusPosition c r φ).ofLp 2 = Real.sqrt (1 - c ^ 2) + neckScale c * (r - Real.artanh c) := rfl
  have N0 (r φ : ℝ) : (annulusNormal r φ).ofLp 0 = -(Real.cosh r)⁻¹ * Real.cos φ := rfl
  have N1 (r φ : ℝ) : (annulusNormal r φ).ofLp 1 = -(Real.cosh r)⁻¹ * Real.sin φ := rfl
  have N2 (r φ : ℝ) : (annulusNormal r φ).ofLp 2 = Real.tanh r := rfl
  have T0 : (annulusTimeVector c t θ).ofLp 0 = neckScale c * Real.sinh t * Real.cos θ := rfl
  have T1 : (annulusTimeVector c t θ).ofLp 1 = neckScale c * Real.sinh t * Real.sin θ := rfl
  have T2 : (annulusTimeVector c t θ).ofLp 2 = neckScale c := rfl
  have A0 : (annulusAngleVector c t θ).ofLp 0 = -(neckScale c * Real.cosh t) * Real.sin θ := rfl
  have A1 : (annulusAngleVector c t θ).ofLp 1 = neckScale c * Real.cosh t * Real.cos θ := rfl
  have A2 : (annulusAngleVector c t θ).ofLp 2 = 0 := rfl
  have r1 : (annulusRadius c t • fullModel (Real.tanh t, (Real.cosh t)⁻¹) ((⟨u, v⟩ : ℂ), s / annulusRadius c t)) =
      ((⟨annulusRadius c t * (flatTube ((Real.tanh t, (Real.cosh t)⁻¹), ((u, v), s / annulusRadius c t))).1.1,
        annulusRadius c t * (flatTube ((Real.tanh t, (Real.cosh t)⁻¹), ((u, v), s / annulusRadius c t))).1.2⟩ : ℂ),
        annulusRadius c t * (flatTube ((Real.tanh t, (Real.cosh t)⁻¹), ((u, v), s / annulusRadius c t))).2) := by
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · rw [Prod.smul_fst, Complex.smul_re, smul_eq_mul]; rfl
    · rw [Prod.smul_fst, Complex.smul_im, smul_eq_mul]; rfl
  rw [r1]
  rw [th] at hCe hS
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      X0, X1, X2, N0, N1, N2, T0, T1, T2, flatTube, annulusRadius, hCe, hS, eS, c1, th, Real.cos_add, Real.sin_add]
    generalize Real.cosh t = h at *
    generalize Real.sinh t = k at *
    generalize neckScale c = ν at *
    generalize Real.sin θ = p at *
    generalize Real.cos θ = q at *
    generalize Real.sin v = sv at *
    generalize Real.cos v = cv at *
    linear_combination (norm := (field_simp; ring)) (ν * k * (ν * (h * C) * cv - ν * h - s * cv / (h * C)) / (ν * h)) * trig
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      X0, X1, X2, N0, N1, N2, A0, A1, A2, flatTube, annulusRadius, hCe, hS, eS, c1, th, Real.cos_add, Real.sin_add]
    generalize Real.cosh t = h at *
    generalize Real.sinh t = k at *
    generalize neckScale c = ν at *
    generalize Real.sin θ = p at *
    generalize Real.cos θ = q at *
    generalize Real.sin v = sv at *
    generalize Real.cos v = cv at *
    linear_combination (norm := (field_simp; ring)) ((ν * (h * C) - s / (h * C)) * sv) * trig
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      X0, X1, X2, N0, N1, N2, flatTube, annulusRadius, hCe, hS, eS, c1, th, Real.cos_add, Real.sin_add]
    generalize Real.cosh t = h at *
    generalize Real.sinh t = k at *
    generalize neckScale c = ν at *
    generalize Real.sin θ = p at *
    generalize Real.cos θ = q at *
    generalize Real.sin v = sv at *
    generalize Real.cos v = cv at *
    linear_combination (norm := (field_simp; ring)) (-(1 / h) * (ν * (h * C) * cv - ν * h - s * cv / (h * C))) * trig

/-- The compact set of parameters. -/
def unitPair : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 = 1}

theorem unitPair_compact : IsCompact unitPair := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ((isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun q hq => ?_)
  have hq' : q.1 ^ 2 + q.2 ^ 2 = 1 := hq
  rw [mem_closedBall_zero_iff]
  exact max_le (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg q.2])) (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg q.1]))

theorem hyperbolic_unitPair (t : ℝ) : (Real.tanh t, (Real.cosh t)⁻¹) ∈ unitPair := by
  change Real.tanh t ^ 2 + (Real.cosh t)⁻¹ ^ 2 = 1
  have h := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith [Real.cosh_sq t]

/-- The chart maps of the rescaled model, uniformly. -/
theorem fullModel_chart : ∃ (r₁ r₂ : ℝ) (P : ℝ × ℝ → V → ℂ), 0 < r₁ ∧ 0 < r₂ ∧ (∀ p ∈ unitPair, ContDiffOn ℝ ∞ (P p) (tube false r₁) ∧ P p 0 = 0 ∧
      fderivWithin ℝ (P p) (tube false r₁) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ ∧ (∀ x ∈ tube false r₂, fullModel p x ∈ tube false r₁ ∧ P p (fullModel p x) = x.1) ∧
      ∀ y ∈ tube false r₁, ∃ s : ℝ, ‖(P p y, s)‖ ≤ 2 * ‖y‖ ∧ fullModel p (P p y, s) = y) ∧
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ unitPair, ∀ j ≤ n, ∀ y ∈ tube false r₁, ‖iteratedFDerivWithin ℝ j (P p) (tube false r₁) y‖ ≤ M := by
  let O : Set ((ℝ × ℝ) × V) := {z | shiftCosh z.1.1 z.2.1.re ≠ 0}
  have oO : IsOpen O := by
    refine isOpen_ne_fun ?_ continuous_const
    have h : Continuous fun z : (ℝ × ℝ) × V => z.2.1.re := Complex.continuous_re.comp (continuous_fst.comp continuous_snd)
    exact (Real.continuous_cosh.comp h).add (continuous_fst.fst.mul (Real.continuous_sinh.comp h))
  obtain ⟨r₀, hr₀, mO, bd⟩ := uniform_slices oO (F := fun z : (ℝ × ℝ) × V => fullModel z.1 z.2) (fun z hz => (fullModel_joint hz).contDiffWithinAt) unitPair_compact
    fun q _ => by change shiftCosh q.1 (0 : V).1.re ≠ 0; simp [shiftCosh]
  have sm (p) (hp : p ∈ unitPair) (y : V) (hy : y ∈ ball (0 : V) r₀) : ContDiffAt ℝ ∞ (fullModel p) y := ((bd 0).choose_spec.2 0 le_rfl p hp y hy).1
  obtain ⟨r₁, r₂, P, h1, h2, h3, h4⟩ := uniform_chart (half := false) (T := fullModel) (K := unitPair) hr₀
    (fun p hp => ⟨fun y hy => (sm p hp y hy.2).contDiffWithinAt, fullModel_zero p, by
      rw [((sm p hp 0 (mem_ball_self hr₀)).differentiableAt (by simp)).fderivWithin (tube_unique false r₀ 0 (zero_mem_tube false hr₀))]
      exact fullModel_deriv hp, fun h => absurd h (by simp), fun h => absurd h (by simp)⟩)
    (fun n => by
      obtain ⟨M, hM, h⟩ := bd n
      refine ⟨M, hM, fun p hp j hj y hy => ?_⟩
      obtain ⟨g1, g2⟩ := h j hj p hp y hy.2
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (tube_unique false r₀) ((sm p hp y hy.2).of_le (by exact_mod_cast le_top)) hy]
      exact g2)
  refine ⟨r₁, r₂, P, h1, h2, fun p hp => ?_, h4⟩
  obtain ⟨a1, a2, a3, -, -, a6, a7⟩ := h3 p hp
  exact ⟨a1, a2, a3, a6, a7⟩

theorem tube_false (r : ℝ) : tube false r = ball (0 : V) r := by
  ext y; simp [tube, side]

/-- The scale does not drop below `4` on the patch. -/
theorem far_radius {c : ℝ} (t : ℝ) (h12 : 12 ≤ annulusRadius c t) {w : ℝ} (hw : |w| ≤ 1 / 2) : 4 ≤ annulusRadius c (t + w / annulusRadius c t) := by
  let l := annulusRadius c t
  have l0 : 0 < l := by linarith
  have u1 : |w / l| ≤ 1 := by rw [abs_div, abs_of_pos l0, div_le_one l0]; linarith
  have e : annulusRadius c (t + w / l) = l * shiftCosh (Real.tanh t) (w / l) := by
    simp only [l, annulusRadius, (shiftCosh_eq t _).1]; ring
  have low : 1 / 3 ≤ shiftCosh (Real.tanh t) (w / l) := by
    generalize w / l = u at u1
    have s1 : |Real.tanh t * Real.sinh u| ≤ |Real.sinh u| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one t).le
    have s2 : Real.cosh u - |Real.sinh u| = Real.exp (-|u|) := by
      rw [Real.abs_sinh, ← Real.cosh_abs u, Real.cosh_sub_sinh]
    have s3 : Real.exp (-1) ≤ Real.exp (-|u|) := Real.exp_le_exp.mpr (by linarith)
    have s4 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    unfold shiftCosh
    linarith [(abs_le.mp s1).1]
  change 4 ≤ annulusRadius c (t + w / l)
  rw [e]
  calc (4 : ℝ) = 12 * (1 / 3) := by norm_num
    _ ≤ _ := mul_le_mul h12 low (by norm_num) l0.le

/-- **The chart maps at the full centres**, for all `c`, all angles and all `t` with `λ(t) ≥ 12`, with uniform radii and bounds. -/
theorem full_chart_map : ∃ (r₁ r₂ : ℝ) (M : ℕ → ℝ), 0 < r₁ ∧ 0 < r₂ ∧ (∀ n, 0 ≤ M n) ∧ ∀ (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ), 12 ≤ annulusRadius c t →
    ∃ P : V → ℂ, ContDiffOn ℝ ∞ P (tube false r₁) ∧ P 0 = 0 ∧ fderivWithin ℝ P (tube false r₁) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ ∧
      ((∀ x ∈ tube false r₂, P (fullTube hc hc1 t θ x) = x.1) ∧ ∀ y ∈ tube false r₂, ∃ s : ℝ, ‖(P y, s)‖ ≤ 2 * ‖y‖ ∧ fullTube hc hc1 t θ (P y, s) = y) ∧
      ∀ n, ∀ j ≤ n, ∀ y ∈ tube false r₁, ‖iteratedFDerivWithin ℝ j P (tube false r₁) y‖ ≤ M n := by
  obtain ⟨r₁, r₂, P, h1, h2, h3, h4⟩ := fullModel_chart
  choose M hM bM using h4
  let r := min r₁ 1
  have hr : 0 < r := lt_min h1 one_pos
  refine ⟨r, min (min r₂ (1 / 4)) r, fun n => M (n + 1), hr, by positivity, fun n => hM _, fun c hc hc1 t θ h12 => ?_⟩
  let l := annulusRadius c t
  have l0 : 0 < l := by linarith
  have li : 0 < l⁻¹ := inv_pos.mpr l0
  have l1 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let q : ℝ × ℝ := (Real.tanh t, (Real.cosh t)⁻¹)
  have hq : q ∈ unitPair := hyperbolic_unitPair t
  obtain ⟨a1, a2, a3, a4, a4'⟩ := h3 q hq
  rw [tube_false] at a1 a3 a4 a4'
  have shrink {ρ : ℝ} {y : V} (hy : y ∈ ball (0 : V) ρ) : l⁻¹ • y ∈ ball (0 : V) ρ := by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg li.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) l1).trans_lt hy
  have sub : ball (0 : V) r ⊆ ball 0 r₁ := ball_subset_ball (min_le_left _ _)
  let P' : V → ℂ := fun y => l • P q (l⁻¹ • y)
  have sP (y) (hy : y ∈ ball (0 : V) r₁) : ContDiffAt ℝ ∞ (P q) y := a1.contDiffAt (isOpen_ball.mem_nhds hy)
  have sd (y) (hy : y ∈ ball (0 : V) r) : ContDiffAt ℝ ∞ (fun y => P q (l⁻¹ • y)) y :=
    ContDiffAt.comp y (g := P q) (f := fun y : V => l⁻¹ • y) (sP _ (shrink (sub hy))) (contDiffAt_id.const_smul _)
  have bd (n j : ℕ) (hj : j ≤ n) (y) (hy : y ∈ ball (0 : V) r₁) : ‖iteratedFDeriv ℝ j (P q) y‖ ≤ M n := by
    have h := bM n q hq j hj y (by rw [tube_false]; exact hy)
    rwa [tube_false, iteratedFDerivWithin_of_isOpen j isOpen_ball hy] at h
  have z0 : (0 : V) ∈ ball (0 : V) r := mem_ball_self hr
  refine ⟨P', ?_, by simp [P', a2], ?_, ⟨fun x hx => ?_, fun y hy => ?_⟩, fun n j hj y hy => ?_⟩ <;> rw [tube_false] at *
  · exact fun y hy => ((sd y hy).const_smul l).contDiffWithinAt
  · rw [fderivWithin_of_isOpen isOpen_ball z0]
    rw [fderivWithin_of_isOpen isOpen_ball (sub z0)] at a3
    have d1 : HasFDerivAt (P q) (ContinuousLinearMap.fst ℝ ℂ ℝ) (l⁻¹ • (0 : V)) := by
      rw [smul_zero, ← a3]; exact ((sP 0 (sub z0)).differentiableAt (by simp)).hasFDerivAt
    have d2 := (HasFDerivAt.comp (0 : V) (g := P q) (f := fun y : V => l⁻¹ • y) d1 ((hasFDerivAt_id (0 : V)).const_smul l⁻¹)).const_smul l
    have d3 : HasFDerivAt P' _ 0 := d2
    rw [d3.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    change l • (l⁻¹ • v).1 = v.1
    rw [Prod.smul_fst, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
  · obtain ⟨x1, x2⟩ := lt_min_iff.mp (lt_min_iff.mp (mem_ball_zero_iff.mp hx)).1
    have x2 : ‖x‖ < 1 / 2 := x2.trans (by norm_num)
    have n1 : |x.1.re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans ((norm_fst_le x).trans x2.le)
    have n2 : |x.2| ≤ 1 / 2 := (norm_snd_le x).trans x2.le
    have big := far_radius t h12 n1
    have xb : l⁻¹ • x ∈ ball (0 : V) r₂ := shrink (mem_ball_zero_iff.mpr x1)
    rw [fullTube_model hc hc1 t θ big n2]
    change l • P q (l⁻¹ • (l • fullModel q (l⁻¹ • x))) = x.1
    rw [smul_smul, inv_mul_cancel₀ l0.ne', one_smul, (a4 _ xb).2, Prod.smul_fst, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
  · have hy' := lt_min_iff.mp (mem_ball_zero_iff.mp hy)
    have y2 : ‖y‖ < 1 / 4 := (lt_min_iff.mp hy'.1).2
    obtain ⟨s, s1, s2⟩ := a4' (l⁻¹ • y) (shrink (sub (mem_ball_zero_iff.mpr hy'.2)))
    let x : V := l • (P q (l⁻¹ • y), s)
    have nx : ‖x‖ ≤ 2 * ‖y‖ := by
      calc ‖x‖ = l * ‖(P q (l⁻¹ • y), s)‖ := by simp only [x]; rw [norm_smul, Real.norm_of_nonneg l0.le]
        _ ≤ l * (2 * (l⁻¹ * ‖y‖)) := by rw [norm_smul, Real.norm_of_nonneg li.le] at s1; exact mul_le_mul_of_nonneg_left s1 l0.le
        _ = _ := by field_simp
    have x2 : ‖x‖ ≤ 1 / 2 := by linarith
    refine ⟨l * s, nx, ?_⟩
    change fullTube hc hc1 t θ x = y
    rw [fullTube_model hc hc1 t θ (far_radius t h12 ((Complex.abs_re_le_norm _).trans ((norm_fst_le x).trans x2))) ((norm_snd_le x).trans x2)]
    change l • fullModel q (l⁻¹ • (l • (P q (l⁻¹ • y), s))) = y
    rw [smul_smul, inv_mul_cancel₀ l0.ne', one_smul, s2, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
  · rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hy]
    have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le.trans (min_le_right _ _)
    have yb := shrink (sub hy)
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      have h := (convex_ball (0 : V) r₁).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := P q) (C := M (n + 1)) (fun x hx => (sP x hx).differentiableAt (by simp))
        (fun x hx => by have h := bd (n + 1) 1 (by omega) x hx; rwa [norm_iteratedFDeriv_one] at h) (mem_ball_self h1) yb
      rw [a2, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg li.le] at h
      change ‖l • P q (l⁻¹ • y)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg l0.le]
      calc _ ≤ l * (M (n + 1) * (l⁻¹ * ‖y‖)) := mul_le_mul_of_nonneg_left h l0.le
        _ = M (n + 1) * ‖y‖ := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (hM _) hy1
    · have e : iteratedFDeriv ℝ j P' y = l • iteratedFDeriv ℝ j (fun y => P q (l⁻¹ • y)) y :=
        iteratedFDeriv_const_smul_apply (a := l) ((sd y hy).of_le (by exact_mod_cast le_top))
      rw [e, norm_smul, Real.norm_of_nonneg l0.le]
      have h := Jets.dilate_jet_apply (P q) y li j
      have hp : l * l⁻¹ ^ j ≤ 1 := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ l0.ne', one_mul]
        exact pow_le_one₀ li.le l1
      calc _ ≤ l * (l⁻¹ ^ j * ‖iteratedFDeriv ℝ j (P q) (l⁻¹ • y)‖) := mul_le_mul_of_nonneg_left h l0.le
        _ = l * l⁻¹ ^ j * ‖iteratedFDeriv ℝ j (P q) (l⁻¹ • y)‖ := by ring
        _ ≤ 1 * M (n + 1) := mul_le_mul hp (bd (n + 1) j (by omega) _ yb) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _

/-- **The identification at the cuts of the full centres**, with constants independent of `c`, the angle and the height `t`, as soon as `λ(t) ≥ 12`. -/
theorem full_cut_uniform {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ r, χ r ≠ 0 → 2 / 3 ≤ r ∧ r ≤ 3 / 2) (h1 : χ 1 = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ r₂ ρ₀ C : ℝ, 0 < r₂ ∧ 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ), 12 ≤ annulusRadius c t →
      ∃ P : V → ℂ, ((∀ x ∈ tube false r₂, P (fullTube hc hc1 t θ x) = x.1) ∧ ∀ y ∈ tube false r₂, ∃ s : ℝ, ‖(P y, s)‖ ≤ 2 * ‖y‖ ∧ fullTube hc hc1 t θ (P y, s) = y) ∧
      ∀ (R μ : ℝ) (h : ℂ → ℝ), 0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ n h (unitRing false) → (∀ j ≤ n, ∀ e ∈ unitRing false, ‖iteratedFDerivWithin ℝ j h (unitRing false) e‖ ≤ μ) →
      let Φ := collarMap χ R (cutShift P R h)
      BijOn Φ (side false) (side false) ∧ (∀ e ∈ side false, ‖e‖ = 1 → Φ (R • e) = P (R • e, h e)) ∧
      (∀ z, ¬ (2 / 3 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 * R) → Φ z = z) ∧
      (∀ z ∈ side false, ∀ w ∈ side false, 1 / 2 * ‖z - w‖ ≤ ‖Φ z - Φ w‖ ∧ ‖Φ z - Φ w‖ ≤ 3 / 2 * ‖z - w‖) ∧
      ContDiffOn ℝ n (fun w => R⁻¹ • Φ (R • w) - w) (side false) ∧
      ∀ j ≤ n, ∀ w ∈ side false, ‖iteratedFDerivWithin ℝ j (fun w => R⁻¹ • Φ (R • w) - w) (side false) w‖ ≤ C * (R + μ ^ 2 / R) := by
  obtain ⟨r₁, r₂, M, hr₁, hr₂, hM, charts⟩ := full_chart_map
  obtain ⟨ρ₀, C, hρ₀, hC, main⟩ := cut_identification hχ hs h1 false hn hr₁ (hM (n + 2))
  refine ⟨r₂, ρ₀, C, hr₂, hρ₀, hC, fun c hc hc1 t θ h12 => ?_⟩
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := charts c hc hc1 t θ h12
  refine ⟨P, p4, fun R μ h hR hRρ hμ hμρ hμR hh bh => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := main P R μ h (contDiffOn_infty.mp p1 (n + 2)) (p5 (n + 2)) p2 p3 (fun h => absurd h (by simp)) hR hRρ hμ hμρ hμR hh bh
  exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- For small `d` the full centres of the doubling, at bounded distance from the critical height, satisfy `λ(t) ≥ 12`. -/
theorem full_centres_far (L : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t - realizationCriticalHeight d| ≤ L → 12 ≤ annulusRadius (realizationCriticalParameter d) t := by
  filter_upwards [criticalHeight_atTop.eventually_ge_atTop (L + 100), Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with d h1 hd t ht
  have c1 := realizationCriticalParameter_ge_half hd.2.le
  have c2 : realizationCriticalParameter d ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith [hd.2])
  have s1 : 1 / 2 ≤ Real.sqrt (1 - realizationCriticalParameter d ^ 2) := Real.le_sqrt_of_sq_le (by rw [c2]; linarith [hd.1])
  have n1 : 1 / 4 ≤ neckScale (realizationCriticalParameter d) := by
    unfold neckScale; nlinarith
  have t1 : 100 ≤ t := by linarith [(abs_le.mp ht).1]
  have h2 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h3 : 50 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  unfold annulusRadius
  nlinarith


end Steklov.Realization.Analytic.Collar
