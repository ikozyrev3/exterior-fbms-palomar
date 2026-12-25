module

public import Batteries.Tactic.OpenPrivate
public import SteklovLean.Realization.Finite.FieldPatch
public import SteklovLean.Realization.Finite.ScaledSurfaceChart

@[expose] public section

/-!
# The auxiliary graphs over the ends of the annulus have bounded geometry

`half_deriv_bounds`: two-sided distance estimates on a half-ball bound the derivative at its centre. `end_graph_scale`: at a
point with `λ(t) ≥ 4` the auxiliary graph of a function whose first two jets are at most `η λ(t)` has bounded geometry in
`(t,θ)` at the scale `λ(t)`, with universal constants.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError ScaledHolder FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E" => ExteriorAmbient
open SteklovLean.Realization.Finite.AnnulusGraph (product_bound post)

/-- The derivative in a direction which points into the half plane is a limit of difference quotients. -/
theorem half_deriv_lim {T r : ℝ} {x : Plane} (hr : 0 < r) (hx : x ∈ upperHalf T) {Φ : Plane → ExteriorAmbient}
    (h : DifferentiableAt ℝ Φ x) {v : Plane} (hv : 0 ≤ v.1) :
    Tendsto (fun t : ℝ => t⁻¹*‖Φ (x+t • v)-Φ x‖) (𝓝[>] 0) (𝓝 ‖fderiv ℝ Φ x v‖) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x+t • v ∈ upperHalf T ∩ closedBall x r ∧ dist (x+t • v) x = t*‖v‖ := by
  have g : HasDerivAt (fun t : ℝ => Φ (x+t • v)) (fderiv ℝ Φ x v) 0 := by
    have l : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have h' : HasFDerivAt Φ (fderiv ℝ Φ x) (x+(0:ℝ) • v) := by rw [zero_smul,add_zero]; exact h.hasFDerivAt
    exact h'.comp_hasDerivAt 0 l
  have lim := g.tendsto_slope_zero_right.norm
  simp only [zero_add,zero_smul,add_zero] at lim
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t*‖v‖ < r := by
    have c : Tendsto (fun t : ℝ => t*‖v‖) (𝓝 0) (𝓝 (0*‖v‖)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at c
    exact (c.eventually_lt_const hr).filter_mono nhdsWithin_le_nhds
  refine ⟨lim.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t t0
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (show 0 < t from t0)]
  · filter_upwards [small,self_mem_nhdsWithin] with t ht t0
    have t0 : 0 < t := t0
    have d : dist (x+t • v) x = t*‖v‖ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos t0]
    refine ⟨t0,⟨?_,by rw [mem_closedBall,d]; exact ht.le⟩,d⟩
    change T ≤ x.1+t*v.1
    have : T ≤ x.1 := hx
    linarith [mul_nonneg t0.le hv]

/-- A lower distance estimate on a half-ball bounds the derivative at its centre from below. -/
theorem half_deriv_lower {T r lo : ℝ} {x : Plane} (hr : 0 < r) (hx : x ∈ upperHalf T) {Φ : Plane → ExteriorAmbient}
    (h : DifferentiableAt ℝ Φ x) (b : ∀ y ∈ upperHalf T ∩ closedBall x r, lo*dist y x ≤ ‖Φ y-Φ x‖) (v : Plane) :
    lo*‖v‖ ≤ ‖fderiv ℝ Φ x v‖ := by
  wlog hv : 0 ≤ v.1 generalizing v
  · have := this (-v) (by push Not at hv; exact (neg_pos.mpr hv).le)
    rwa [map_neg,norm_neg,norm_neg] at this
  obtain ⟨lim,near⟩ := half_deriv_lim hr hx h hv
  refine ge_of_tendsto lim (near.mono fun t ⟨t0,m,d⟩ => ?_)
  have := b _ m
  rw [d] at this
  rw [le_inv_mul_iff₀ t0]; linarith

/-- An upper distance estimate on a half-ball bounds the derivative at its centre from above. -/
theorem half_deriv_upper {T r hi : ℝ} {x : Plane} (hr : 0 < r) (hx : x ∈ upperHalf T) {Φ : Plane → ExteriorAmbient}
    (h : DifferentiableAt ℝ Φ x) (b : ∀ y ∈ upperHalf T ∩ closedBall x r, ‖Φ y-Φ x‖ ≤ hi*dist y x) (v : Plane) :
    ‖fderiv ℝ Φ x v‖ ≤ hi*‖v‖ := by
  wlog hv : 0 ≤ v.1 generalizing v
  · have := this (-v) (by push Not at hv; exact (neg_pos.mpr hv).le)
    rwa [map_neg,norm_neg,norm_neg] at this
  obtain ⟨lim,near⟩ := half_deriv_lim hr hx h hv
  refine le_of_tendsto lim (near.mono fun t ⟨t0,m,d⟩ => ?_)
  have := b _ m
  rw [d] at this
  rw [inv_mul_le_iff₀ t0]; linarith

/-- **Auxiliary graphs over the ends.** -/
theorem end_graph_scale : ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {c : ℝ} {f : Plane → ℝ} {x : Plane}, 0 < c → c < 1 →
    Real.artanh c ≤ x.1 → 1/2 ≤ annulusRadius c x.1 → 4 ≤ ‖annulusPosition c x.1 x.2‖ → ContDiffAt ℝ 2 f x →
    (∀ i ≤ 2, ‖iteratedFDeriv ℝ i f x‖ ≤ η*annulusRadius c x.1) →
    chartScale (auxSheet c f) x (annulusRadius c x.1) C := by
  obtain ⟨B,hB,jets⟩ := end_phase_jets 2
  refine ⟨1/(72*B),B+18,by positivity,by positivity,?_⟩
  intro c f x hc hc1 hx hl h4 hf hj
  set l := annulusRadius c x.1 with el
  have l0 : 0 < l := by linarith
  have B0 : 0 < B := by linarith
  let η := 1/(72*B)*l
  have η0 : 0 < η := by positivity
  obtain ⟨sm,jb⟩ := jets c x.1 x.2 hc hc1 hx (by linarith) 0 (by simp)
  rw [add_zero] at sm jb
  let p := ContinuousLinearMap.fst ℝ E E ∘ endPhase c x.1
  let v := ContinuousLinearMap.snd ℝ E E ∘ endPhase c x.1
  have hp : ContDiffAt ℝ ∞ p x := sm.fst
  have hv : ContDiffAt ℝ ∞ v x := sm.snd
  have hv' (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i v x‖ ≤ B :=
    (post sm _ (ContinuousLinearMap.norm_snd_le ..) i).trans (jb i hi)
  have hp' (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i p x‖ ≤ B :=
    (post sm _ (ContinuousLinearMap.norm_fst_le ..) i).trans (jb i hi)
  -- the two parts of the graph
  let G : Plane → E := l • p
  let N : Plane → E := fun y => f y • v y
  have e : sheet c f = G+N := by
    funext y
    change annulusPosition c y.1 y.2+f y • annulusNormal y.1 y.2 =
      l • (l⁻¹ • annulusPosition c y.1 y.2)+f y • annulusNormal y.1 y.2
    rw [smul_inv_smul₀ l0.ne']
  have eG (y : Plane) : G y = annulusPosition c y.1 y.2 := by
    change l • (l⁻¹ • annulusPosition c y.1 y.2) = _
    rw [smul_inv_smul₀ l0.ne']
  have s₁ : ContDiffAt ℝ 2 G x := (hp.of_le (by simp)).const_smul l
  have s₂ : ContDiffAt ℝ 2 N x := hf.smul (hv.of_le (by simp))
  have b₁ (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i G x‖ ≤ l*B := by
    rw [iteratedFDeriv_const_smul_apply (hp.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos l0]
    exact mul_le_mul_of_nonneg_left (hp' i hi) l0.le
  have b₂ (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i N x‖ ≤ l/18 := by
    have hg : ContDiffAt ℝ 2 (η⁻¹ • f) x := hf.const_smul η⁻¹
    have h := product_bound (r := 1) one_pos le_rfl hg hv (fun j hj' => by
      rw [one_pow,one_mul,iteratedFDeriv_const_smul_apply (hf.of_le (by exact_mod_cast hj')),norm_smul,norm_inv,
        Real.norm_eq_abs,abs_of_pos η0,inv_mul_le_iff₀ η0,mul_one]
      exact hj j hj') hv' hi
    rw [one_pow,one_mul,mul_one] at h
    have eN : N = η • fun y => (η⁻¹ • f) y • v y := by
      funext y
      simp only [N,Pi.smul_apply,smul_smul,smul_eq_mul]
      rw [mul_inv_cancel_left₀ η0.ne']
    have sN : ContDiffAt ℝ 2 (fun y => (η⁻¹ • f) y • v y) x := hg.smul (hv.of_le (by simp))
    rw [eN,iteratedFDeriv_const_smul_apply (sN.of_le (by exact_mod_cast hi)),norm_smul,Real.norm_eq_abs,abs_of_pos η0]
    refine (mul_le_mul_of_nonneg_left h η0.le).trans (le_of_eq ?_)
    unfold η
    field_simp
    norm_num
  -- near the point the auxiliary graph is the graph in the direction of the normal
  have near : auxSheet c f =ᶠ[𝓝 x] G+N := by
    rw [← e]
    refine (relative_flat_source hf.continuousAt ?_).2.1
    have h := hj 0 (by omega)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    have h₁ : 1/(72*B)*l ≤ 1/72*l := by
      refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by linarith)) l0.le
    have h₂ : l ≤ ‖annulusPosition c x.1 x.2‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [position_norm_sq]
      linarith [sq_nonneg (annulusHeight c x.1)]
    linarith
  have dG : DifferentiableAt ℝ G x := s₁.differentiableAt (by norm_num)
  have low (w : Plane) : l/9*‖w‖ ≤ ‖fderiv ℝ G x w‖ := by
    refine half_deriv_lower (T := Real.artanh c) one_pos hx dG (fun y hy => ?_) w
    have d : dist y x ≤ 1 := mem_closedBall.mp hy.2
    rw [eG,eG]
    exact annulus_chord_far hc hc1 hy.1 hx ((le_max_left _ _).trans d) (by simp) (by linarith)
  have n₁ (H : Plane → E) (w : Plane) : ‖fderiv ℝ H x w‖ ≤ ‖iteratedFDeriv ℝ 1 H x‖*‖w‖ := by
    rw [norm_iteratedFDeriv_one]; exact (fderiv ℝ H x).le_opNorm w
  have dN : DifferentiableAt ℝ N x := s₂.differentiableAt (by norm_num)
  have first (w : Plane) : fderiv ℝ (auxSheet c f) x w = fderiv ℝ G x w+fderiv ℝ N x w := by
    rw [near.fderiv_eq,fderiv_add dG dN]; rfl
  have sN (w : Plane) : ‖fderiv ℝ N x w‖ ≤ l/18*‖w‖ :=
    (n₁ N w).trans (mul_le_mul_of_nonneg_right (b₂ 1 (by omega)) (norm_nonneg w))
  have hC : l/(B+18) ≤ l/18 := div_le_div_of_nonneg_left l0.le (by norm_num) (by linarith)
  have hlB : l*B+l/18 ≤ (B+18)*l := by linarith
  refine ⟨(s₁.add s₂).congr_of_eventuallyEq near,fun w => ?_,fun w => ?_,fun w z => ?_⟩
  · rw [first]
    have t := norm_sub_le_norm_add (fderiv ℝ G x w) (fderiv ℝ N x w)
    have h := mul_le_mul_of_nonneg_right hC (norm_nonneg w)
    linarith [low w,sN w]
  · rw [first]
    have h := mul_le_mul_of_nonneg_right hlB (norm_nonneg w)
    have h₁ := (n₁ G w).trans (mul_le_mul_of_nonneg_right (b₁ 1 (by omega)) (norm_nonneg w))
    linarith [norm_add_le (fderiv ℝ G x w) (fderiv ℝ N x w),sN w]
  · have h := (fderiv ℝ (fderiv ℝ (auxSheet c f)) x).le_opNorm₂ w z
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,mul_assoc] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [(near.iteratedFDeriv ℝ 2).eq_of_nhds,iteratedFDeriv_add_apply s₁ s₂]
    exact (norm_add_le _ _).trans ((add_le_add (b₁ 2 le_rfl) (b₂ 2 le_rfl)).trans hlB)

end SteklovLean.Realization.Finite.StackOuter
