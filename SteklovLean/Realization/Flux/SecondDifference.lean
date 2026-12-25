module

public import Mathlib
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Second differences of a smooth density, and an odd symmetry

The flux of a pair of graphs `B ± v` through a cut is a second difference of the flux density in the jet of the height. This
file contains the estimates for a general function `G` that is four times differentiable on a convex set `K`, with bounds `M`:

* `second_diff`, `taylor_second_diff`: the second difference, up to terms of order two and four;
* `odd_cap`: if `G` is odd under a linear symmetry `σ`, only the cross term between the even and the odd part of the increment
  contributes to the integral over a symmetric interval.
-/

noncomputable section
open Set Filter MeasureTheory intervalIntegral Topology
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace SteklovLean.Realization.Flux

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second derivative, as a bilinear map. -/
abbrev hess (G : X → F) : X → X →L[ℝ] X →L[ℝ] F := fderiv ℝ (fderiv ℝ G)

/-- `G` has derivatives through order four on `K`, and they are bounded by `M`. -/
structure jetBound (G : X → ℝ) (K : Set X) (M : ℝ) : Prop where
  smooth : ∀ x ∈ K, ContDiffAt ℝ 4 G x
  first : ∀ x ∈ K, ‖fderiv ℝ G x‖ ≤ M
  second : ∀ x ∈ K, ‖hess G x‖ ≤ M
  third : ∀ x ∈ K, ‖fderiv ℝ (hess G) x‖ ≤ M
  fourth : ∀ x ∈ K, ‖hess (hess G) x‖ ≤ M

theorem contDiffAt_fderiv {G : X → F} {x : X} {n : ℕ} (h : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ℕ∞) G x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ G) x :=
  h.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast le_rfl)

theorem jetBound.smooth_first {G : X → ℝ} {K : Set X} {M : ℝ} (h : jetBound G K M) {x : X} (hx : x ∈ K) :
    ContDiffAt ℝ 3 (fderiv ℝ G) x := contDiffAt_fderiv (n := 3) (h.smooth x hx)

theorem jetBound.smooth_hess {G : X → ℝ} {K : Set X} {M : ℝ} (h : jetBound G K M) {x : X} (hx : x ∈ K) :
    ContDiffAt ℝ 2 (hess G) x := contDiffAt_fderiv (n := 2) (h.smooth_first hx)

/-- A smooth function has bounded derivatives on a compact set. -/
theorem exists_jetBound {G : X → ℝ} {K : Set X} (hK : IsCompact K) (h : ∀ x ∈ K, ContDiffAt ℝ 4 G x) :
    ∃ M : ℝ, 0 < M ∧ jetBound G K M := by
  have h₁ (x) (hx : x ∈ K) : ContDiffAt ℝ 3 (fderiv ℝ G) x := contDiffAt_fderiv (n := 3) (h x hx)
  have h₂ (x) (hx : x ∈ K) : ContDiffAt ℝ 2 (hess G) x := contDiffAt_fderiv (n := 2) (h₁ x hx)
  have h₃ (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (fderiv ℝ (hess G)) x := contDiffAt_fderiv (n := 1) (h₂ x hx)
  have h₄ (x) (hx : x ∈ K) : ContDiffAt ℝ 0 (hess (hess G)) x := contDiffAt_fderiv (n := 0) (h₃ x hx)
  obtain ⟨M₁,b₁⟩ := hK.exists_bound_of_continuousOn fun x hx => (h₁ x hx).continuousAt.continuousWithinAt
  obtain ⟨M₂,b₂⟩ := hK.exists_bound_of_continuousOn fun x hx => (h₂ x hx).continuousAt.continuousWithinAt
  obtain ⟨M₃,b₃⟩ := hK.exists_bound_of_continuousOn fun x hx => (h₃ x hx).continuousAt.continuousWithinAt
  obtain ⟨M₄,b₄⟩ := hK.exists_bound_of_continuousOn fun x hx => (h₄ x hx).continuousAt.continuousWithinAt
  have a₁ := le_abs_self M₁
  have a₂ := le_abs_self M₂
  have a₃ := le_abs_self M₃
  have a₄ := le_abs_self M₄
  have p₁ := abs_nonneg M₁
  have p₂ := abs_nonneg M₂
  have p₃ := abs_nonneg M₃
  have p₄ := abs_nonneg M₄
  exact ⟨|M₁|+|M₂|+|M₃|+|M₄|+1,by positivity,h,fun x hx => (b₁ x hx).trans (by linarith),
    fun x hx => (b₂ x hx).trans (by linarith),fun x hx => (b₃ x hx).trans (by linarith),
    fun x hx => (b₄ x hx).trans (by linarith)⟩

/-- Integration of a power bound. -/
theorem growth {g g' : ℝ → F} {n : ℕ} {C : ℝ} (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖g' t‖ ≤ C*t^n) (h0 : g 0 = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ C*t^(n+1) := by
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 1 (by simp))
  have B (x : ℝ) : HasDerivAt (fun t => C*t^(n+1)) (C*((n+1 : ℕ)*x^n)) x := by
    simpa using (hasDerivAt_pow (n+1) x).const_mul C
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := g')
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (by simp [h0]) B fun t ht => ?_
  refine (h t ⟨ht.1,ht.2.le⟩).trans (mul_le_mul_of_nonneg_left ?_ C0)
  have : 0 ≤ t^n := pow_nonneg ht.1 n
  push_cast
  nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem segment_mem {K : Set X} (hK : Convex ℝ K) {b u : X} (hp : b+u ∈ K) (hm : b-u ∈ K) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : b+t • u ∈ K ∧ b-t • u ∈ K := by
  have e₁ : b+t • u = ((1+t)/2) • (b+u)+((1-t)/2) • (b-u) := by module
  have e₂ : b-t • u = ((1-t)/2) • (b+u)+((1+t)/2) • (b-u) := by module
  constructor
  · rw [e₁]; exact hK hp hm (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
  · rw [e₂]; exact hK hp hm (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

theorem line_deriv {f : X → F} {b u : X} {t : ℝ} (h : DifferentiableAt ℝ f (b+t • u)) :
    HasDerivAt (fun s : ℝ => f (b+s • u)) (fderiv ℝ f (b+t • u) u) t := by
  have l : HasDerivAt (fun s : ℝ => b+s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add b
  exact h.hasFDerivAt.comp_hasDerivAt t l

theorem line_deriv_sub {f : X → F} {b u : X} {t : ℝ} (h : DifferentiableAt ℝ f (b-t • u)) :
    HasDerivAt (fun s : ℝ => f (b-s • u)) (-fderiv ℝ f (b-t • u) u) t := by
  have e (s : ℝ) : b-s • u = b+s • -u := by module
  simp only [e] at h ⊢
  simpa using line_deriv h

/-- The second difference is quadratic in the increment. -/
theorem second_diff {f : X → F} {K : Set X} (hK : Convex ℝ K) {M : ℝ} (h1 : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (h2 : ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ f) x) (hM : ∀ x ∈ K, ‖hess f x‖ ≤ M) {b u : X}
    (hp : b+u ∈ K) (hm : b-u ∈ K) : ‖f (b+u)+f (b-u)-(2:ℝ) • f b‖ ≤ 2*M*‖u‖^2 := by
  have := growth (n := 1) (C := 2*M*‖u‖^2) (g := fun t : ℝ => f (b+t • u)+f (b-t • u)-(2:ℝ) • f b)
    (g' := fun t => fderiv ℝ f (b+t • u) u+-fderiv ℝ f (b-t • u) u)
    (fun t ht => ((line_deriv (h1 _ (segment_mem hK hp hm ht).1)).add
      (line_deriv_sub (h1 _ (segment_mem hK hp hm ht).2))).sub_const _) (fun t ht => ?_) (by simp [two_smul])
      1 (by simp)
  · simpa using this
  · obtain ⟨m₁,m₂⟩ := segment_mem hK hp hm ht
    have l := hK.norm_image_sub_le_of_norm_fderiv_le h2 hM m₂ m₁
    rw [← sub_eq_add_neg,← ContinuousLinearMap.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have e : b+t • u-(b-t • u) = (2*t) • u := by module
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.1])] at l
    calc _ ≤ M*(2*t*‖u‖)*‖u‖ := mul_le_mul_of_nonneg_right l (norm_nonneg _)
      _ = _ := by ring

/-- The second difference minus the second derivative is of order four. -/
theorem taylor_second_diff {G : X → ℝ} {K : Set X} (hK : Convex ℝ K) {M : ℝ} (h : jetBound G K M) {b u : X}
    (hb : b ∈ K) (hp : b+u ∈ K) (hm : b-u ∈ K) :
    |G (b+u)+G (b-u)-2*G b-hess G b u u| ≤ 2*M*‖u‖^4 := by
  have d₁ (x) (hx : x ∈ K) : DifferentiableAt ℝ G x := (h.smooth x hx).differentiableAt (by norm_num)
  have d₂ (x) (hx : x ∈ K) : DifferentiableAt ℝ (fderiv ℝ G) x := (h.smooth_first hx).differentiableAt (by norm_num)
  have d₃ (x) (hx : x ∈ K) : DifferentiableAt ℝ (hess G) x := (h.smooth_hess hx).differentiableAt (by norm_num)
  have d₄ (x) (hx : x ∈ K) : DifferentiableAt ℝ (fderiv ℝ (hess G)) x :=
    (contDiffAt_fderiv (n := 1) (h.smooth_hess hx)).differentiableAt (by norm_num)
  have ev (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => fderiv ℝ G (b+s • u) u+-fderiv ℝ G (b-s • u) u-2*s*hess G b u u)
        (hess G (b+t • u) u u+hess G (b-t • u) u u-2*hess G b u u) t := by
    obtain ⟨m₁,m₂⟩ := segment_mem hK hp hm ht
    have a₁ := (line_deriv (d₂ _ m₁)).clm_apply (hasDerivAt_const t u)
    have a₂ := ((line_deriv_sub (d₂ _ m₂)).clm_apply (hasDerivAt_const t u)).neg
    have a₃ := ((hasDerivAt_id t).const_mul 2).mul_const (hess G b u u)
    refine ((a₁.add a₂).sub a₃).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp [hess]
    · simp [hess]
  have s₁ := growth (n := 2) (C := 2*M*‖u‖^4) ev (fun t ht => ?_) (by simp)
  · have s₂ := growth (n := 3) (C := 2*M*‖u‖^4)
      (g := fun t : ℝ => G (b+t • u)+G (b-t • u)-2*G b-t^2*hess G b u u) (fun t ht => ?_) s₁ (by simp; ring)
      1 (by simp)
    · simpa using s₂
    · obtain ⟨m₁,m₂⟩ := segment_mem hK hp hm ht
      have a := ((hasDerivAt_pow 2 t).mul_const (hess G b u u))
      convert (((line_deriv (d₁ _ m₁)).add (line_deriv_sub (d₁ _ m₂))).sub_const (2*G b)).sub a using 1
      simp
  · obtain ⟨m₁,m₂⟩ := segment_mem hK hp hm ht
    have l := second_diff hK d₃ d₄ h.fourth m₁ m₂
    have e : hess G (b+t • u) u u+hess G (b-t • u) u u-2*hess G b u u =
        (hess G (b+t • u)+hess G (b-t • u)-(2:ℝ) • hess G b) u u := by simp
    rw [e]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at l
    calc _ ≤ 2*M*(t^2*‖u‖^2)*‖u‖*‖u‖ := by gcongr
      _ = _ := by ring

theorem jetBound.hess_apply {G : X → ℝ} {K : Set X} {M : ℝ} (h : jetBound G K M) {x : X} (hx : x ∈ K) (u w : X) :
    |hess G x u w| ≤ M*‖u‖*‖w‖ := by
  refine (ContinuousLinearMap.le_opNorm₂ (hess G x) u w).trans ?_
  have := h.second x hx
  gcongr

theorem jetBound.hess_sub {G : X → ℝ} {K : Set X} {M : ℝ} (hK : Convex ℝ K) (h : jetBound G K M) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) (u w : X) : |hess G x u w-hess G y u w| ≤ M*‖x-y‖*‖u‖*‖w‖ := by
  have l := hK.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h.smooth_hess hx).differentiableAt (by norm_num)) h.third hy hx
  have := ContinuousLinearMap.le_opNorm₂ (hess G x-hess G y) u w
  simp only [ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at this
  refine this.trans ?_
  gcongr

/-- A first order bound. -/
theorem jetBound.first_order {G : X → ℝ} {K : Set X} {M : ℝ} (hK : Convex ℝ K) (h : jetBound G K M) {x x₀ u : X}
    (hx : x ∈ K) (hx₀ : x₀ ∈ K) (hu : x+u ∈ K) :
    |G (x+u)-G x-fderiv ℝ G x₀ u| ≤ M*(‖x-x₀‖+‖u‖)*‖u‖ := by
  have d₂ (x) (hx : x ∈ K) : DifferentiableAt ℝ (fderiv ℝ G) x := (h.smooth_first hx).differentiableAt (by norm_num)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (h.first x hx)
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x+t • u ∈ K := by
    have : x+t • u = (1-t) • x+t • (x+u) := by module
    rw [this]
    exact hK hx hu (by linarith [ht.2]) ht.1 (by ring)
  have := growth (n := 0) (C := M*(‖x-x₀‖+‖u‖)*‖u‖) (g := fun t : ℝ => G (x+t • u)-G x-t*fderiv ℝ G x₀ u)
    (g' := fun t => fderiv ℝ G (x+t • u) u-fderiv ℝ G x₀ u) (fun t ht => ?_) (fun t ht => ?_) (by simp) 1 (by simp)
  · simpa using this
  · have a := (hasDerivAt_id t).mul_const (fderiv ℝ G x₀ u)
    refine (((line_deriv ((h.smooth _ (mem t ht)).differentiableAt (by norm_num))).sub_const (G x)).sub a).congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp
    · simp
  · have l := hK.norm_image_sub_le_of_norm_fderiv_le d₂ h.second hx₀ (mem t ht)
    rw [← ContinuousLinearMap.sub_apply,pow_zero,mul_one]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (l.trans ?_) (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ M0
    have e : x+t • u-x₀ = (x-x₀)+t • u := by module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The second derivative of an odd function under a linear symmetry. -/
theorem hess_odd {G : X → ℝ} (σ : X ≃L[ℝ] X) (odd : ∀ x, G (σ x) = -G x) {x : X}
    (hd : DifferentiableAt ℝ (fderiv ℝ G) (σ x)) (u w : X) : hess G (σ x) (σ u) (σ w) = -hess G x u w := by
  have e (y : X) : fderiv ℝ G y = -(fderiv ℝ G (σ y)).comp (σ : X →L[ℝ] X) := by
    have h₁ : fderiv ℝ (G ∘ σ) y = (fderiv ℝ G (σ y)).comp (σ : X →L[ℝ] X) := σ.comp_right_fderiv
    have h₂ : G ∘ σ = -G := funext odd
    rw [h₂,fderiv_neg] at h₁
    rw [← h₁,neg_neg]
  have h : HasFDerivAt (fun y => -(fderiv ℝ G (σ y)).comp (σ : X →L[ℝ] X)) _ x :=
    ((hd.hasFDerivAt.comp x σ.hasFDerivAt).clm_comp (hasFDerivAt_const (σ : X →L[ℝ] X) x)).neg
  have e₂ : fderiv ℝ G = fun y => -(fderiv ℝ G (σ y)).comp (σ : X →L[ℝ] X) := funext e
  rw [← e₂] at h
  have h₃ := h.fderiv
  change fderiv ℝ (fderiv ℝ G) (σ x) (σ u) (σ w) = -fderiv ℝ (fderiv ℝ G) x u w
  rw [h₃]
  simp

theorem symm_cube : (0:ℝ) ≤ Real.pi/2 := by positivity

/-- **The odd symmetry.** Let `G` be odd under `σ`. Along a cut parametrized by `θ ∈ [-π/2,π/2]` let `x` be the base jet, at
distance `δ` from a symmetric jet `xs`, and let the increment be `w = we+wo+rem`, with `we` even and `wo` odd. Then the
integral of the second difference is `π q`, where `q` is the cross term of the leading parts `pn`, `po` at the centre `x₀`,
up to the stated errors. -/
theorem odd_cap {G : X → ℝ} {K : Set X} (hK : Convex ℝ K) {M : ℝ} (jb : jetBound G K M) (σ : X ≃L[ℝ] X)
    (odd : ∀ x, G (σ x) = -G x) {x xs x₀ w we wo pn po : ℝ → X} {q W V E δ η P Q : ℝ}
    (cx : ContinuousOn x (Icc (-(Real.pi/2)) (Real.pi/2))) (cs : ContinuousOn xs (Icc (-(Real.pi/2)) (Real.pi/2)))
    (cw : ContinuousOn w (Icc (-(Real.pi/2)) (Real.pi/2))) (ce : ContinuousOn we (Icc (-(Real.pi/2)) (Real.pi/2)))
    (co : ContinuousOn wo (Icc (-(Real.pi/2)) (Real.pi/2)))
    (mem : ∀ θ ∈ Icc (-(Real.pi/2)) (Real.pi/2), x θ ∈ K ∧ x θ+w θ ∈ K ∧ x θ-w θ ∈ K ∧ xs θ ∈ K ∧ x₀ θ ∈ K)
    (sym : ∀ θ ∈ Icc (-(Real.pi/2)) (Real.pi/2), xs (-θ) = σ (xs θ) ∧ we (-θ) = σ (we θ) ∧ wo (-θ) = -σ (wo θ))
    (cross : ∀ θ ∈ Icc (-(Real.pi/2)) (Real.pi/2), hess G (x₀ θ) (pn θ) (po θ)+hess G (x₀ θ) (po θ) (pn θ) = q)
    (hw : ∀ θ ∈ Icc (-(Real.pi/2)) (Real.pi/2), ‖w θ‖ ≤ W ∧ ‖we θ‖ ≤ W ∧ ‖pn θ‖ ≤ W ∧ ‖wo θ‖ ≤ V)
    (he : ∀ θ ∈ Icc (-(Real.pi/2)) (Real.pi/2), ‖w θ-(we θ+wo θ)‖ ≤ E ∧ ‖x θ-xs θ‖ ≤ δ ∧ ‖xs θ-x₀ θ‖ ≤ η ∧
      ‖we θ-pn θ‖ ≤ P ∧ ‖wo θ-po θ‖ ≤ Q) :
    |(∫ θ in -(Real.pi/2)..Real.pi/2, (G (x θ+w θ)+G (x θ-w θ)-2*G (x θ)))-Real.pi*q| ≤
      Real.pi*(2*M*W^4+M*δ*W^2+M*E*(2*W+V)+2*M*(η*W*V+P*V+W*Q)) := by
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  have hI : uIcc (-(Real.pi/2)) (Real.pi/2) = I := uIcc_of_le (by linarith [symm_cube])
  have zI : (0:ℝ) ∈ I := ⟨by linarith [symm_cube],symm_cube⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (jb.first _ (mem 0 zI).1)
  have cG : ContinuousOn G K := fun y hy => (jb.smooth y hy).continuousAt.continuousWithinAt
  have cH : ContinuousOn (hess G) K := fun y hy => (jb.smooth_hess hy).continuousAt.continuousWithinAt
  let S := fun θ => G (x θ+w θ)+G (x θ-w θ)-2*G (x θ)
  let Z := fun θ => hess G (xs θ) (we θ) (we θ)+hess G (xs θ) (wo θ) (wo θ)
  have cS : ContinuousOn S I :=
    ((cG.comp (cx.add cw) fun θ h => (mem θ h).2.1).add (cG.comp (cx.sub cw) fun θ h => (mem θ h).2.2.1)).sub
      (continuousOn_const.mul (cG.comp cx fun θ h => (mem θ h).1))
  have cHs : ContinuousOn (fun θ => hess G (xs θ)) I := cH.comp cs fun θ h => (mem θ h).2.2.2.1
  have cZ : ContinuousOn Z I := ((cHs.clm_apply ce).clm_apply ce).add ((cHs.clm_apply co).clm_apply co)
  have iS : IntervalIntegrable S volume (-(Real.pi/2)) (Real.pi/2) := ContinuousOn.intervalIntegrable (by rwa [hI])
  have iZ : IntervalIntegrable Z volume (-(Real.pi/2)) (Real.pi/2) := ContinuousOn.intervalIntegrable (by rwa [hI])
  have neg (θ : ℝ) (h : θ ∈ I) : Z (-θ) = -Z θ := by
    obtain ⟨e₁,e₂,e₃⟩ := sym θ h
    have m : -θ ∈ I := ⟨by linarith [h.2],by linarith [h.1]⟩
    have d : DifferentiableAt ℝ (fderiv ℝ G) (σ (xs θ)) := by
      rw [← e₁]
      exact (jb.smooth_first (mem _ m).2.2.2.1).differentiableAt (by norm_num)
    simp only [Z,e₁,e₂,e₃,map_neg,ContinuousLinearMap.neg_apply,neg_neg,hess_odd σ odd d]
    ring
  have zero : ∫ θ in -(Real.pi/2)..Real.pi/2, Z θ = 0 := by
    have h₁ : ∫ θ in -(Real.pi/2)..Real.pi/2, Z (-θ) = ∫ θ in -(Real.pi/2)..Real.pi/2, Z θ := by
      rw [integral_comp_neg,neg_neg]
    have h₂ : ∫ θ in -(Real.pi/2)..Real.pi/2, Z (-θ) = ∫ θ in -(Real.pi/2)..Real.pi/2, -Z θ :=
      integral_congr fun θ h => neg θ (by rwa [hI] at h)
    rw [h₂,intervalIntegral.integral_neg] at h₁
    linarith
  have point (θ : ℝ) (h : θ ∈ I) :
      |S θ-Z θ-q| ≤ 2*M*W^4+M*δ*W^2+M*E*(2*W+V)+2*M*(η*W*V+P*V+W*Q) := by
    obtain ⟨m₁,m₂,m₃,m₄,m₅⟩ := mem θ h
    obtain ⟨b₁,b₂,b₃,b₄⟩ := hw θ h
    obtain ⟨b₅,b₆,b₇,b₈,b₉⟩ := he θ h
    have n₁ := norm_nonneg (w θ)
    have W0 : 0 ≤ W := n₁.trans b₁
    have V0 : 0 ≤ V := (norm_nonneg _).trans b₄
    have E0 : 0 ≤ E := (norm_nonneg _).trans b₅
    have δ0 : 0 ≤ δ := (norm_nonneg _).trans b₆
    have η0 : 0 ≤ η := (norm_nonneg _).trans b₇
    have P0 : 0 ≤ P := (norm_nonneg _).trans b₈
    have Q0 : 0 ≤ Q := (norm_nonneg _).trans b₉
    have t₁ : |S θ-hess G (x θ) (w θ) (w θ)| ≤ 2*M*W^4 :=
      (taylor_second_diff hK jb m₁ m₂ m₃).trans (by gcongr)
    have t₂ : |hess G (x θ) (w θ) (w θ)-hess G (xs θ) (w θ) (w θ)| ≤ M*δ*W^2 :=
      (jb.hess_sub hK m₁ m₄ _ _).trans (by rw [pow_two,← mul_assoc]; gcongr)
    have t₃ : |hess G (xs θ) (w θ-(we θ+wo θ)) (w θ)| ≤ M*E*W := (jb.hess_apply m₄ _ _).trans (by gcongr)
    have t₄ : |hess G (xs θ) (we θ+wo θ) (w θ-(we θ+wo θ))| ≤ M*(W+V)*E := by
      refine (jb.hess_apply m₄ _ _).trans ?_
      have := (norm_add_le (we θ) (wo θ)).trans (add_le_add b₂ b₄)
      gcongr
    have t₅ : |hess G (xs θ) (we θ) (wo θ)-hess G (x₀ θ) (we θ) (wo θ)| ≤ M*η*W*V :=
      (jb.hess_sub hK m₄ m₅ _ _).trans (by gcongr)
    have t₆ : |hess G (xs θ) (wo θ) (we θ)-hess G (x₀ θ) (wo θ) (we θ)| ≤ M*η*V*W :=
      (jb.hess_sub hK m₄ m₅ _ _).trans (by gcongr)
    have t₇ : |hess G (x₀ θ) (we θ-pn θ) (wo θ)| ≤ M*P*V := (jb.hess_apply m₅ _ _).trans (by gcongr)
    have t₈ : |hess G (x₀ θ) (wo θ) (we θ-pn θ)| ≤ M*V*P := (jb.hess_apply m₅ _ _).trans (by gcongr)
    have t₉ : |hess G (x₀ θ) (pn θ) (wo θ-po θ)| ≤ M*W*Q := (jb.hess_apply m₅ _ _).trans (by gcongr)
    have t₀ : |hess G (x₀ θ) (wo θ-po θ) (pn θ)| ≤ M*Q*W := (jb.hess_apply m₅ _ _).trans (by gcongr)
    have c := cross θ h
    simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply] at t₃ t₄ t₇ t₈ t₉ t₀
    simp only [Z]
    rw [abs_le] at *
    constructor <;> nlinarith only [t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈,t₉,t₀,c]
  have total : (∫ θ in -(Real.pi/2)..Real.pi/2, S θ)-Real.pi*q = ∫ θ in -(Real.pi/2)..Real.pi/2, (S θ-Z θ-q) := by
    rw [intervalIntegral.integral_sub (iS.sub iZ) (by simp),intervalIntegral.integral_sub iS iZ,zero,
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  change |(∫ θ in -(Real.pi/2)..Real.pi/2, S θ)-Real.pi*q| ≤ _
  rw [total]
  have := norm_integral_le_of_norm_le_const (a := -(Real.pi/2)) (b := Real.pi/2) (f := fun θ => S θ-Z θ-q)
    (C := 2*M*W^4+M*δ*W^2+M*E*(2*W+V)+2*M*(η*W*V+P*V+W*Q)) fun θ h => by
      rw [uIoc_of_le (by linarith [symm_cube])] at h
      exact point θ ⟨h.1.le,h.2⟩
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [show Real.pi/2-(-(Real.pi/2)) = Real.pi by ring,abs_of_pos Real.pi_pos]
  ring

end SteklovLean.Realization.Flux
