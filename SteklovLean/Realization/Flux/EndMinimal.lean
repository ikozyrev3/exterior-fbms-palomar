module

public import SteklovLean.Realization.Flux.CylinderEnd
public import SteklovLean.Realization.Flux.EndNormal
public import SteklovLean.Realization.Flux.GlobalHeight

@[expose] public section

/-!
# The minimal surface equation on an end

In the coordinates `(t,θ) = (log r, θ)` the graph of `f` is `(e^{t+iθ}, U)` with `U(t,θ) = f(e^{t+iθ})`. `minimal_lap`: if the mean
curvature vanishes, `e^{2t} ΔU` is a cubic polynomial in the derivatives of `U` of order one and two. `minimal_end`: hence a minimal end
with `f = μ log r + ζ + O_{2,α}(r^{-δ})` satisfies `f = μ log r + ζ + O(r^{-1})`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- The graph of `U` in the coordinates `(log r, θ)`. -/
def polarSheet (U : Plane → ℝ) (y : Plane) : E3 := lift (polar y) (U y)

theorem polarSheet_first {U : Plane → ℝ} {y : Plane} (h : DifferentiableAt ℝ U y) (v : Plane) :
    fderiv ℝ (polarSheet U) y v = lift (polar y*(v.1+v.2*Complex.I)) (fderiv ℝ U y v) := by
  have d := liftL.hasFDerivAt.comp y ((hasFDerivAt_polar y).prodMk h.hasFDerivAt)
  have e : fderiv ℝ (polarSheet U) y = _ := d.fderiv
  rw [e]
  change lift _ _ = _
  congr 1

theorem polarSheet_second {U : Plane → ℝ} {y : Plane} (h : ContDiffAt ℝ 2 U y) (a v : Plane) :
    fderiv ℝ (fderiv ℝ (polarSheet U)) y a v =
      lift (polar y*((a.1+a.2*Complex.I)*(v.1+v.2*Complex.I))) (fderiv ℝ (fderiv ℝ U) y a v) := by
  have p : ContDiffAt ℝ 2 polar y := by
    have a₁ : ContDiff ℝ 2 fun x : Plane => (x.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    have a₂ : ContDiff ℝ 2 fun x : Plane => (x.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (a₁.add (a₂.mul contDiff_const)).cexp.contDiffAt
  have s : ContDiffAt ℝ 2 (polarSheet U) y := liftL.contDiff.contDiffAt.comp y (p.prodMk h)
  have d₁ : DifferentiableAt ℝ (fderiv ℝ (polarSheet U)) y := (s.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ U) y := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e₁ : fderiv ℝ (fderiv ℝ (polarSheet U)) y a v = fderiv ℝ (fun z => fderiv ℝ (polarSheet U) z v) y a := by
    rw [(d₁.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
    simp
  have ev : (fun z => fderiv ℝ (polarSheet U) z v) =ᶠ[𝓝 y] fun z => liftL (polar z*(v.1+v.2*Complex.I),fderiv ℝ U z v) := by
    filter_upwards [h.eventually (by simp)] with z hz using polarSheet_first (hz.differentiableAt (by simp)) v
  have d₃ : HasFDerivAt (fun z => fderiv ℝ U z v) _ y := d₂.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  have d₄ := liftL.hasFDerivAt.comp y (((hasFDerivAt_polar y).mul_const (v.1+v.2*Complex.I : ℂ)).prodMk d₃)
  rw [e₁,ev.fderiv_eq]
  have e₂ : fderiv ℝ (fun z => liftL (polar z*(v.1+v.2*Complex.I),fderiv ℝ U z v)) y = _ := d₄.fderiv
  rw [e₂]
  change lift _ _ = _
  congr 1
  · simp
    ring
  · simp

theorem inner_pol (P a b : ℂ) (h k : ℝ) :
    ⟪lift (P*a) h,lift (P*b) k⟫ = Complex.normSq P*(a.re*b.re+a.im*b.im)+h*k := by
  rw [inner_hor,hor_lift,hor_lift,lift_two,lift_two,Complex.normSq_apply]
  simp
  ring

/-- The normal of the graph with vertical part one. -/
def polarNormal (U : Plane → ℝ) (y : Plane) : E3 :=
  lift (polar y*((-(fderiv ℝ U y (1,0)/Complex.normSq (polar y)) : ℝ)+(-(fderiv ℝ U y (0,1)/Complex.normSq (polar y)) : ℝ)*Complex.I)) 1

theorem normSq_polar (y : Plane) : Complex.normSq (polar y) = Real.exp (2*y.1) := by
  rw [Complex.normSq_eq_norm_sq,norm_polar,← Real.exp_nat_mul]
  norm_num

theorem polarNormal_inner (U : Plane → ℝ) (y : Plane) (b : ℂ) (k : ℝ) :
    ⟪polarNormal U y,lift (polar y*b) k⟫ = k-(fderiv ℝ U y (1,0)*b.re+fderiv ℝ U y (0,1)*b.im) := by
  have E0 : Complex.normSq (polar y) ≠ 0 := by rw [normSq_polar]; positivity
  unfold polarNormal
  rw [inner_pol]
  simp
  field_simp
  ring

theorem polarNormal_orthogonal {U : Plane → ℝ} {y : Plane} (h : DifferentiableAt ℝ U y) (v : Plane) :
    ⟪polarNormal U y,fderiv ℝ (polarSheet U) y v⟫ = 0 := by
  rw [polarSheet_first h,polarNormal_inner]
  have : fderiv ℝ U y v = v.1*fderiv ℝ U y (1,0)+v.2*fderiv ℝ U y (0,1) := by
    have e : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
    conv_lhs => rw [e,map_add,map_smul,map_smul]
    rfl
  rw [this]
  simp
  ring

theorem polarSheet_injective {U : Plane → ℝ} {y : Plane} (h : DifferentiableAt ℝ U y) : Injective (fderiv ℝ (polarSheet U) y) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [polarSheet_first h] at hv
  have e := congrArg hor hv
  rw [hor_lift] at e
  have e' : polar y*(v.1+v.2*Complex.I) = 0 := e
  have c := (mul_eq_zero.mp e').resolve_left (Complex.exp_ne_zero _)
  have r := congrArg Complex.re c
  have i := congrArg Complex.im c
  simp at r i
  exact Prod.ext r i

/-- **The minimal surface equation** in the coordinates `(log r, θ)`. -/
theorem minimal_equation {U : Plane → ℝ} {y : Plane} (h : ContDiffAt ℝ 2 U y) (m : secondTrace (polarNormal U y) (polarSheet U) y = 0) :
    let a := fderiv ℝ U y (1,0)
    let b := fderiv ℝ U y (0,1)
    let D := fderiv ℝ (fderiv ℝ U) y
    Real.exp (2*y.1)*(D (1,0) (1,0)+D (0,1) (0,1)) =
      -(b^2*(D (1,0) (1,0)-a)+a^2*(D (0,1) (0,1)+a)-2*a*b*(D (1,0) (0,1)-b)) := by
  intro a b D
  have E0 := Real.exp_pos (2*y.1)
  have d := h.differentiableAt (by norm_num)
  unfold secondTrace AnnulusGraph.traceForm at m
  simp only [polarSheet_first d,polarSheet_second h,polarNormal_inner,inner_pol,normSq_polar] at m
  simp at m
  have den : (Real.exp (2*y.1)+a*a)*(Real.exp (2*y.1)+b*b)-(a*b)^2 ≠ 0 := by
    have : 0 ≤ Real.exp (2*y.1)*(a*a+b*b) := mul_nonneg E0.le (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))
    nlinarith [mul_pos E0 E0]
  rcases m with m | m
  · change (Real.exp (2*y.1)+b*b)*(D (1,0) (1,0)-a)+(Real.exp (2*y.1)+a*a)*(D (0,1) (0,1)+a)-2*(a*b)*(D (1,0) (0,1)-b) = 0 at m
    linear_combination m
  · exact absurd m den

/-- The jets of the height of an end in the coordinates `(log r, θ)`. -/
theorem logGraph.jets {α δ μ ζ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {F : ℂ → ℝ} (h : logGraph α δ 2 μ ζ F) :
    ∃ T, 0 ≤ T ∧ ∀ y : Plane, T ≤ y.1 → ContDiffAt ℝ 2 (fun y => F (polar y)) y ∧
      ‖fderiv ℝ (fun y => F (polar y)) y‖ ≤ |μ|+1 ∧ ‖fderiv ℝ (fderiv ℝ fun y => F (polar y)) y‖ ≤ |μ|+1 := by
  set U : Plane → ℝ := fun y => F (polar y) with hU
  set p : Plane → ℝ := fun y => U y-(μ*y.1+ζ) with hp
  have dp : dec α 2 δ p := h
  obtain ⟨T₁,c₁⟩ := dp.contDiffAt hα
  obtain ⟨T₂,-,s₂⟩ := dp.2.2.zero.small hδ one_pos
  obtain ⟨T₃,-,s₃⟩ := dp.2.2.2.2.small hδ one_pos
  let l : Plane →L[ℝ] ℝ := μ • ContinuousLinearMap.fst ℝ ℝ ℝ
  have nl : ‖l‖ ≤ |μ| := by
    refine l.opNorm_le_bound (abs_nonneg _) fun v => ?_
    change ‖μ*v.1‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)
  have e : U = fun y => l y+ζ+p y := by
    funext y
    change U y = μ*y.1+ζ+(U y-(μ*y.1+ζ))
    ring
  have d₁ (y : Plane) (hy : T₁ ≤ y.1) : HasFDerivAt U (l+fderiv ℝ p y) y := by
    rw [e]
    exact (l.hasFDerivAt.add_const ζ).add ((c₁ y hy).differentiableAt (by simp)).hasFDerivAt
  refine ⟨max (max (T₁+1) 0) (max T₂ T₃),(le_max_right _ _).trans (le_max_left _ _),fun y hy => ?_⟩
  have h₁ : T₁+1 ≤ y.1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
  have h₂ : T₂ ≤ y.1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have h₃ : T₃ ≤ y.1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  refine ⟨?_,?_,?_⟩
  · rw [e]
    exact (l.contDiff.contDiffAt.add contDiffAt_const).add (c₁ y (by linarith))
  · rw [(d₁ y (by linarith)).fderiv]
    exact (norm_add_le _ _).trans (add_le_add nl (s₂ y h₂).le)
  · have ev : fderiv ℝ U =ᶠ[𝓝 y] fun z => l+fderiv ℝ p z := by
      filter_upwards [half_nhds h₁] with z hz using (d₁ z hz).fderiv
    rw [ev.fderiv_eq,fderiv_const_add]
    exact (s₃ y h₃).le.trans (by linarith [abs_nonneg μ])

theorem lap_second {v : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ 2 v x) :
    CylinderEnd.lap v x = fderiv ℝ (fderiv ℝ v) x (1,0) (1,0)+fderiv ℝ (fderiv ℝ v) x (0,1) (0,1) := by
  have d₂ := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v z := by
    filter_upwards [h.eventually (by simp)] with z hz using hz.differentiableAt (by simp)
  have l₁ (t : ℝ) : HasDerivAt (fun t : ℝ => ((t,x.2) : Plane)) (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x.2)
  have l₂ (t : ℝ) : HasDerivAt (fun t : ℝ => ((x.1,t) : Plane)) (0,1) t := (hasDerivAt_const t x.1).prodMk (hasDerivAt_id t)
  have e₁ : (deriv fun t => v (t,x.2)) =ᶠ[𝓝 x.1] fun t => fderiv ℝ v (t,x.2) (1,0) := by
    filter_upwards [(l₁ x.1).continuousAt.eventually ev] with t ht using (ht.hasFDerivAt.comp_hasDerivAt t (l₁ t)).deriv
  have e₂ : (deriv fun t => v (x.1,t)) =ᶠ[𝓝 x.2] fun t => fderiv ℝ v (x.1,t) (0,1) := by
    filter_upwards [(l₂ x.2).continuousAt.eventually ev] with t ht using (ht.hasFDerivAt.comp_hasDerivAt t (l₂ t)).deriv
  have a (w : Plane) : HasFDerivAt (fun z => fderiv ℝ v z w) _ x := d₂.clm_apply (hasFDerivAt_const w x)
  unfold CylinderEnd.lap
  have b₁ : deriv (fun t => fderiv ℝ v (t,x.2) (1,0)) x.1 = _ :=
    ((a (1,0)).comp_hasDerivAt (f := fun t : ℝ => ((t,x.2) : Plane)) x.1 (l₁ x.1)).deriv
  have b₂ : deriv (fun t => fderiv ℝ v (x.1,t) (0,1)) x.2 = _ :=
    ((a (0,1)).comp_hasDerivAt (f := fun t : ℝ => ((x.1,t) : Plane)) x.2 (l₂ x.2)).deriv
  rw [e₁.deriv_eq,e₂.deriv_eq,b₁,b₂]
  simp

/-- **A minimal end is regular**: `f = μ log r + ζ + O(r^{-1})`. -/
theorem minimal_end {α δ μ ζ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {F : ℂ → ℝ} (h : logGraph α δ 2 μ ζ F) {T : ℝ}
    (m : ∀ y : Plane, T ≤ y.1 → secondTrace (polarNormal (fun y => F (polar y)) y) (polarSheet fun y => F (polar y)) y = 0) :
    ∃ A R : ℝ, 0 < R ∧ ∀ Z : ℂ, R ≤ ‖Z‖ → |F Z-(μ*Real.log ‖Z‖+ζ)| ≤ A/‖Z‖ := by
  obtain ⟨T₁,T₁0,J⟩ := h.jets hα hδ
  obtain ⟨T₂,-,s₂⟩ := (dec.zero h).small hδ one_pos
  set U : Plane → ℝ := fun y => F (polar y) with hU
  let K := |μ|+1
  have K1 : 1 ≤ K := by unfold K; linarith [abs_nonneg μ]
  let Ta := max T₁ (max T T₂)
  have a₁ : T₁ ≤ Ta := le_max_left _ _
  have a₂ : T ≤ Ta := (le_max_left _ _).trans (le_max_right _ _)
  have a₃ : T₂ ≤ Ta := (le_max_right _ _).trans (le_max_right _ _)
  have T0 : 0 ≤ Ta := T₁0.trans a₁
  have per (s θ : ℝ) : U (s,θ+2*Real.pi) = U (s,θ) := by
    have : polar (s,θ+2*Real.pi) = polar (s,θ) := by
      unfold polar
      rw [show ((s,θ+2*Real.pi) : Plane).1+(((s,θ+2*Real.pi) : Plane).2 : ℂ)*Complex.I = ((s:ℂ)+θ*Complex.I)+2*Real.pi*Complex.I by push_cast; ring]
      exact Complex.exp_periodic _
    simp only [hU,this]
  have n₁ : ‖((1,0) : Plane)‖ = 1 := by simp [Prod.norm_def]
  have n₂ : ‖((0,1) : Plane)‖ = 1 := by simp [Prod.norm_def]
  have gr (x : Plane) (hx : Ta ≤ x.1) : |U x| ≤ (8*K^3+|ζ|)*(1+x.1) := by
    have s : |U x-(μ*x.1+ζ)| < 1 := s₂ x (a₃.trans hx)
    have x0 : 0 ≤ x.1 := T0.trans hx
    have t₁ := abs_add_le (U x-(μ*x.1+ζ)) (μ*x.1+ζ)
    have t₂ := abs_add_le (μ*x.1) ζ
    rw [sub_add_cancel] at t₁
    rw [abs_mul,abs_of_nonneg x0] at t₂
    have k₁ : K ≤ K^3 := le_self_pow₀ K1 (by norm_num)
    have : |μ| *x.1 ≤ K*x.1 := mul_le_mul_of_nonneg_right (by unfold K; linarith) x0
    nlinarith [abs_nonneg ζ]
  have eq (x : Plane) (hx : Ta ≤ x.1) : |CylinderEnd.lap U x| ≤ (8*K^3+|ζ|)*Real.exp (-(3/2*x.1)) := by
    obtain ⟨j₀,j₁,j₂⟩ := J x (a₁.trans hx)
    have M := minimal_equation j₀ (m x (a₂.trans hx))
    simp only at M
    have b₁ (v : Plane) (hv : ‖v‖ = 1) : |fderiv ℝ U x v| ≤ K := by
      have := (fderiv ℝ U x).le_of_opNorm_le j₁ v
      rwa [hv,mul_one] at this
    have b₂ (v w : Plane) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |fderiv ℝ (fderiv ℝ U) x v w| ≤ K := by
      have t := (fderiv ℝ (fderiv ℝ U) x).le_of_opNorm_le j₂ v
      have := (fderiv ℝ (fderiv ℝ U) x v).le_of_opNorm_le t w
      rwa [hv,hw,mul_one,mul_one] at this
    rw [lap_second j₀]
    have q₁ := b₁ _ n₁
    have q₂ := b₁ _ n₂
    have r₁ := b₂ _ _ n₁ n₁
    have r₂ := b₂ _ _ n₂ n₂
    have r₃ := b₂ _ _ n₁ n₂
    generalize fderiv ℝ U x (1,0) = a at *
    generalize fderiv ℝ U x (0,1) = b at *
    generalize fderiv ℝ (fderiv ℝ U) x (1,0) (1,0) = d₁ at *
    generalize fderiv ℝ (fderiv ℝ U) x (0,1) (0,1) = d₂ at *
    generalize fderiv ℝ (fderiv ℝ U) x (1,0) (0,1) = d₃ at *
    have K0 : 0 ≤ K := by linarith
    have cube {u v w : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K) (hw : |w| ≤ 2*K) : |u*v*w| ≤ 2*K^3 := by
      rw [abs_mul,abs_mul]
      calc |u| *|v| *|w| ≤ K*K*(2*K) := by gcongr
        _ = _ := by ring
    have two {u v : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K) : |u-v| ≤ 2*K := (abs_sub u v).trans (by linarith)
    have two' {u v : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K) : |u+v| ≤ 2*K := (abs_add_le u v).trans (by linarith)
    have c₁ := cube q₂ q₂ (two r₁ q₁)
    have c₂ := cube q₁ q₁ (two' r₂ q₁)
    have c₃ := cube q₁ q₂ (two r₃ q₂)
    have E0 := Real.exp_pos (2*x.1)
    have big : Real.exp (2*x.1)*|d₁+d₂| ≤ 8*K^3 := by
      have e₀ : Real.exp (2*x.1)*|d₁+d₂| = |Real.exp (2*x.1)*(d₁+d₂)| := by rw [abs_mul,abs_of_pos E0]
      rw [e₀,M]
      rw [abs_le] at c₁ c₂ c₃ ⊢
      constructor <;> nlinarith [c₁.1,c₁.2,c₂.1,c₂.2,c₃.1,c₃.2]
    have x0 : 0 ≤ x.1 := T0.trans hx
    have ee : Real.exp (2*x.1)*Real.exp (-(2*x.1)) = 1 := by rw [← Real.exp_add]; simp
    calc |d₁+d₂| = Real.exp (2*x.1)*|d₁+d₂| *Real.exp (-(2*x.1)) := by linear_combination (-|d₁+d₂|)*ee
      _ ≤ 8*K^3*Real.exp (-(2*x.1)) := by gcongr
      _ ≤ (8*K^3+|ζ|)*Real.exp (-(3/2*x.1)) := by
        have : Real.exp (-(2*x.1)) ≤ Real.exp (-(3/2*x.1)) := Real.exp_le_exp.mpr (by linarith)
        have := abs_nonneg ζ
        gcongr
        linarith
  obtain ⟨B,C,A,exp⟩ := CylinderEnd.cylinder_expansion T0 (by positivity) (fun x hx => (J x (a₁.trans hx)).1) (fun s θ _ => per s θ) gr eq
  -- the two expansions agree
  have l₁ : Tendsto (fun s : ℝ => U (s,0)-(μ*s+ζ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₄,-,s₄⟩ := (dec.zero h).small hδ hε
    exact ⟨T₄,fun s hs => by simpa [Real.dist_eq] using s₄ (s,0) hs⟩
  have l₂ : Tendsto (fun s : ℝ => U (s,0)-(B*s+C)) atTop (𝓝 0) := by
    have t : Tendsto (fun s : ℝ => A*Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul A
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop (Ta+1)] with s hs using exp (s,0) hs
  have l₃ : Tendsto (fun s : ℝ => (B-μ)*s+(C-ζ)) atTop (𝓝 0) := by
    have := l₁.sub l₂
    rw [sub_zero] at this
    exact this.congr fun s => by ring
  have e₁ : B-μ = 0 := by
    have t := (l₃.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id)).sub l₃
    rw [sub_zero] at t
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun s => ?_) t
    simp only [comp_apply,id]
    ring
  have e₂ : C-ζ = 0 := by
    rw [e₁] at l₃
    simpa using l₃
  refine ⟨A,Real.exp (Ta+1),Real.exp_pos _,fun Z hZ => ?_⟩
  have Z0 : 0 < ‖Z‖ := (Real.exp_pos _).trans_le hZ
  obtain ⟨y,y₁,rfl⟩ := polar_surj (norm_pos_iff.mp Z0)
  have hy : Ta+1 ≤ y.1 := by rw [y₁]; exact (Real.le_log_iff_exp_le Z0).mpr hZ
  have := exp y hy
  rw [show B = μ by linarith,show C = ζ by linarith] at this
  rw [← y₁,norm_polar,div_eq_mul_inv,← Real.exp_neg]
  exact this

/-! ### Total curvature -/

/-- The density `|A|² dA` of the total curvature of a parametrized surface; `|A|² = H² - 2K`. -/
def curvatureDensity (Ψ : Plane → E3) (y : Plane) : ℝ :=
  let D := fderiv ℝ Ψ y
  let N := unitCross D
  let B := fderiv ℝ (fderiv ℝ Ψ) y
  let g := ⟪D (1,0),D (1,0)⟫*⟪D (0,1),D (0,1)⟫-⟪D (1,0),D (0,1)⟫^2
  (secondTrace N Ψ y^2-2*((⟪N,B (1,0) (1,0)⟫*⟪N,B (0,1) (0,1)⟫-⟪N,B (1,0) (0,1)⟫^2)/g))*Real.sqrt g

theorem density_algebra {e K a b l n m : ℝ} (he : 1 ≤ e) (hK : 1 ≤ K) (ha : |a| ≤ K) (hb : |b| ≤ K) (hl : |l| ≤ 2*K) (hn : |n| ≤ 2*K)
    (hm : |m| ≤ 2*K) {E G F g : ℝ} (hE : E = e+a*a) (hG : G = e+b*b) (hF : F = a*b) (hg : g = E*G-F^2) :
    |(((G*l+E*n-2*F*m)/g)^2-2*((l*n-m^2)/g))*Real.sqrt g| ≤ (64*K^2*(1+K^2)^2+16*K^2)*e⁻¹ := by
  have e0 : 0 < e := by linarith
  have K0 : 0 < K := by linarith
  have aa : a*a ≤ K^2 := by rw [← abs_mul_abs_self a,pow_two]; gcongr
  have bb : b*b ≤ K^2 := by rw [← abs_mul_abs_self b,pow_two]; gcongr
  have ab : |F| ≤ K^2 := by rw [hF,abs_mul,pow_two]; gcongr
  have K2 : K^2 ≤ K^2*e := le_mul_of_one_le_right (by positivity) he
  have g1 : e^2 ≤ g := by
    rw [hg,hE,hG,hF]
    nlinarith [mul_nonneg e0.le (mul_self_nonneg a),mul_nonneg e0.le (mul_self_nonneg b)]
  have g0 : 0 < g := lt_of_lt_of_le (by positivity) g1
  set s := Real.sqrt g with hs
  have s1 : e ≤ s := Real.le_sqrt_of_sq_le g1
  have s0 : 0 < s := e0.trans_le s1
  have ss : s^2 = g := Real.sq_sqrt g0.le
  have E1 : |E| ≤ (1+K^2)*e := by
    rw [hE,abs_of_nonneg (by nlinarith [mul_self_nonneg a])]; nlinarith
  have G1 : |G| ≤ (1+K^2)*e := by
    rw [hG,abs_of_nonneg (by nlinarith [mul_self_nonneg b])]; nlinarith
  have F1 : |F| ≤ (1+K^2)*e := ab.trans (by nlinarith)
  have pr {u v : ℝ} (hu : |u| ≤ (1+K^2)*e) (hv : |v| ≤ 2*K) : |u*v| ≤ (1+K^2)*e*(2*K) := by rw [abs_mul]; gcongr
  have num : |G*l+E*n-2*F*m| ≤ 8*K*(1+K^2)*e := by
    have p₁ := abs_le.mp (pr G1 hl)
    have p₂ := abs_le.mp (pr E1 hn)
    have p₃ := abs_le.mp (pr F1 hm)
    rw [abs_le]
    constructor <;> nlinarith [p₁.1,p₁.2,p₂.1,p₂.2,p₃.1,p₃.2]
  have det : |l*n-m^2| ≤ 8*K^2 := by
    have q₁ : |l*n| ≤ 2*K*(2*K) := by rw [abs_mul]; gcongr
    have q₂ : m^2 ≤ 2*K*(2*K) := by rw [← sq_abs,pow_two]; gcongr
    have q₁ := abs_le.mp q₁
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg m]
  have x₁ : ((G*l+E*n-2*F*m)/g)^2*s ≤ 64*K^2*(1+K^2)^2*e⁻¹ := by
    have h₁ : ((G*l+E*n-2*F*m)/g)^2*s = (G*l+E*n-2*F*m)^2/s^3 := by rw [← ss]; field_simp
    have h₂ : (G*l+E*n-2*F*m)^2 ≤ (8*K*(1+K^2)*e)^2 := by rw [← sq_abs]; gcongr
    rw [h₁]
    calc (G*l+E*n-2*F*m)^2/s^3 ≤ (8*K*(1+K^2)*e)^2/e^3 := by gcongr
      _ = _ := by field_simp; ring
  have x₂ : |2*((l*n-m^2)/g)*s| ≤ 16*K^2*e⁻¹ := by
    have h₁ : 2*((l*n-m^2)/g)*s = 2*(l*n-m^2)/s := by rw [← ss]; field_simp
    rw [h₁,abs_div,abs_mul,abs_of_pos s0,abs_two]
    calc 2*|l*n-m^2|/s ≤ 2*(8*K^2)/e := by gcongr
      _ = _ := by field_simp; ring
  rw [sub_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ((G*l+E*n-2*F*m)/g)^2*s)]
  linarith

/-- `|A| = O(r^{-2})` on an end, in the form `|A|² dA = O(e^{-2t}) dt dθ`. -/
theorem polar_density {U : Plane → ℝ} {y : Plane} {K : ℝ} (hK : 1 ≤ K) (hy : 0 ≤ y.1) (h : ContDiffAt ℝ 2 U y)
    (h₁ : ‖fderiv ℝ U y‖ ≤ K) (h₂ : ‖fderiv ℝ (fderiv ℝ U) y‖ ≤ K) :
    |curvatureDensity (polarSheet U) y| ≤ (64*K^2*(1+K^2)^2+16*K^2)*Real.exp (-(2*y.1)) := by
  have d := h.differentiableAt (by norm_num)
  have n₁ : ‖((1,0) : Plane)‖ = 1 := by simp [Prod.norm_def]
  have n₂ : ‖((0,1) : Plane)‖ = 1 := by simp [Prod.norm_def]
  have b₁ (v : Plane) (hv : ‖v‖ = 1) : |fderiv ℝ U y v| ≤ K := by
    have := (fderiv ℝ U y).le_of_opNorm_le h₁ v
    rwa [hv,mul_one] at this
  have b₂ (v w : Plane) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |fderiv ℝ (fderiv ℝ U) y v w| ≤ K := by
    have t := (fderiv ℝ (fderiv ℝ U) y).le_of_opNorm_le h₂ v
    have := (fderiv ℝ (fderiv ℝ U) y v).le_of_opNorm_le t w
    rwa [hv,hw,mul_one,mul_one] at this
  have inj := polarSheet_injective d
  -- the unit normal
  have N1 : 1 ≤ ‖polarNormal U y‖ := by
    have q := inner_hor (polarNormal U y) (polarNormal U y)
    rw [real_inner_self_eq_norm_sq] at q
    have v : polarNormal U y 2 = 1 := lift_two _ _
    have p : 0 ≤ ((starRingEnd ℂ) (hor (polarNormal U y))*hor (polarNormal U y)).re := by
      rw [mul_comm,Complex.mul_conj]
      exact Complex.normSq_nonneg _
    rw [v] at q
    nlinarith [norm_nonneg (polarNormal U y)]
  have N0 : 0 < ‖polarNormal U y‖ := by linarith
  obtain ⟨u₁,u₂⟩ := unit_normal_cases inj (N := ‖polarNormal U y‖⁻¹ • polarNormal U y)
    (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ N0.ne']) fun v => by
      rw [real_inner_smul_left,polarNormal_orthogonal d,mul_zero]
  set c := ⟪‖polarNormal U y‖⁻¹ • polarNormal U y,unitCross (fderiv ℝ (polarSheet U) y)⟫
  have eN : unitCross (fderiv ℝ (polarSheet U) y) = (c*‖polarNormal U y‖⁻¹) • polarNormal U y := by
    rw [mul_smul,u₁,smul_smul,← pow_two,u₂,one_smul]
  have cb : |c*‖polarNormal U y‖⁻¹| ≤ 1 := by
    have : |c| = 1 := by
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).mp (by rw [sq_abs,u₂])
    rw [abs_mul,this,one_mul,abs_inv,abs_norm]
    exact inv_le_one_of_one_le₀ N1
  set κ := c*‖polarNormal U y‖⁻¹
  unfold curvatureDensity secondTrace AnnulusGraph.traceForm
  simp only [eN,real_inner_smul_left,polarSheet_first d,polarSheet_second h,polarNormal_inner,inner_pol,normSq_polar]
  have q₁ := b₁ _ n₁
  have q₂ := b₁ _ n₂
  have r₁ := b₂ _ _ n₁ n₁
  have r₂ := b₂ _ _ n₂ n₂
  have r₃ := b₂ _ _ n₁ n₂
  generalize fderiv ℝ U y (1,0) = a at *
  generalize fderiv ℝ U y (0,1) = b at *
  generalize fderiv ℝ (fderiv ℝ U) y (1,0) (1,0) = d₁ at *
  generalize fderiv ℝ (fderiv ℝ U) y (0,1) (0,1) = d₂ at *
  generalize fderiv ℝ (fderiv ℝ U) y (1,0) (0,1) = d₃ at *
  have ee : Real.exp (-(2*y.1)) = (Real.exp (2*y.1))⁻¹ := Real.exp_neg _
  have e1 : 1 ≤ Real.exp (2*y.1) := Real.one_le_exp (by linarith)
  rw [ee]
  generalize Real.exp (2*y.1) = e at *
  have K0 : 0 ≤ K := by linarith
  have ks {v : ℝ} (hv : |v| ≤ 2*K) : |κ*v| ≤ 2*K := by
    rw [abs_mul]
    calc |κ| *|v| ≤ 1*(2*K) := by gcongr
      _ = _ := one_mul _
  have l₁ : |κ*(d₁-a)| ≤ 2*K := ks ((abs_sub _ _).trans (by linarith))
  have l₂ : |κ*(d₂+a)| ≤ 2*K := ks ((abs_add_le _ _).trans (by linarith))
  have l₃ : |κ*(d₃-b)| ≤ 2*K := ks ((abs_sub _ _).trans (by linarith))
  refine le_trans (le_of_eq ?_) (density_algebra e1 hK q₁ q₂ l₁ l₂ l₃ rfl rfl rfl rfl)
  congr 1
  simp

end SteklovLean.Realization.Flux.EndDecay
