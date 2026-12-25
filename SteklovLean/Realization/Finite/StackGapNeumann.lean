module

public import SteklovLean.Realization.Finite.InitialStackScalar
public import SteklovLean.Realization.Finite.StackSheetNeumann

@[expose] public section

/-!
# The Neumann condition of the gap at a mark of a stacking

The gap is the vertical height of half the difference of two neighbouring sheets. Outside the mark this field has the Robin
condition, so `mark_edge` gives the Neumann condition, on an edge of fixed length without the mark.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale InitialError
local notation "Plane" => ℝ × ℝ

/-- **The gap of a stacking satisfies the Neumann condition** on the edge near a mark, without the mark. -/
theorem stack_gap_neumann {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) {d : ℝ} (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ → ℕ) (m : ℕ) (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput n m) (s : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ) (α : ℕ → ℝ),
      stackingPhaseMetricSeparated n m v z.2.1 d → ∀ i, 0 < i ∧ i < m+2 → ∀ j, ∀ t : ℝ, t ≠ 0 → |t| < r →
        edgeNeumann (gapPlane (stackGap W (m+2) (stackingPhysicalAngle n m v z) s α i j)) t := by
  obtain ⟨r₁,hr₁,lift⟩ := stack_gap_lift hW hd
  have line : Tendsto (fun y : ℝ => ((0,y) : Plane)) (𝓝 0) (𝓝 0) := (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨r₂,hr₂,edge⟩ := Metric.eventually_nhds_iff.mp ((mark_edge hW).and
    (line.eventually (eventually_eventually_nhds.mpr hW.near)))
  refine ⟨min (min r₁ r₂) (min δ (min (d/4) (1/4))),by have := hW.pos; positivity,?_⟩
  intro n m v z s α sep i hi j t t0 ht
  simp only [lt_min_iff] at ht
  obtain ⟨⟨t₁,t₂⟩,t₃,t₄,t₅⟩ := ht
  have nt : ‖((0,t) : Plane)‖ = |t| := by simp [Prod.norm_def]
  obtain ⟨G,sG,eG⟩ := lift n m v z s α sep i hi j (0,t) le_rfl (fun h => t0 (congrArg Prod.snd h)) (by rwa [nt])
  obtain ⟨⟨w₁,_,fac⟩,near⟩ := edge (show dist t 0 < r₂ by rwa [Real.dist_eq,sub_zero])
  let a := stackingPhysicalAngle n m v z
  let θ := (a i j).toReal
  have hθ : ((θ : ℝ) : Real.Angle) = a i j := Real.Angle.coe_toReal _
  have inv (y : Plane) (hy : ‖y‖ < δ) := hW.inverse 0 y (by simpa using hy.le)
  obtain ⟨i₁,i₂,_,_⟩ := inv (0,t) (by rwa [nt])
  set b := (W (0,t)).2
  have ew : W (0,t) = (0,b) := Prod.ext w₁ rfl
  have b0 : b ≠ 0 := by
    intro h
    have h0 := (inv 0 (by simpa using hW.pos)).1
    rw [hW.zero] at h0
    rw [ew,h] at i₁
    exact t0 (congrArg Prod.snd (i₁.symm.trans h0))
  have b2 : |b| ≤ 4*|t| := by
    have := (norm_snd_le (W (0,t))).trans i₂
    rwa [nt] at this
  have apart (k : ℕ) (hk : i = k-1 ∨ i = k) (i' : ℕ) (hk' : i' = k-1 ∨ i' = k) (hi' : 0 < i' ∧ i' < m+2) (j') :
      ((θ+b : ℝ) : AddCircle (2*Real.pi)) ≠ a i' j' := by
    intro e
    have e2 : a i j+(b : Real.Angle) = a i' j' := by rw [← hθ,← Real.Angle.coe_add]; exact e
    by_cases hh : (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount n i)) = ⟨i',j'⟩
    · cases hh
      have h0 : (b : Real.Angle) = 0 := by simpa using e2
      have hpi : |b| < Real.pi := by linarith [Real.pi_gt_three]
      have h3 := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hpi).1,(abs_lt.mp hpi).2.le⟩
      rw [h0,Real.Angle.toReal_zero] at h3
      exact b0 h3.symm
    · have h1 := stack_marks_angle sep hi hi' hk hk' j j' hh
      change d < dist (a i' j') (a i j) at h1
      rw [← e2,dist_eq_norm,add_sub_cancel_left] at h1
      have h2 : ‖(b : Real.Angle)‖ ≤ ‖b‖ := QuotientAddGroup.norm_mk_le_norm
      rw [Real.norm_eq_abs] at h2
      linarith
  obtain ⟨F₁,s₁,e₁,d₁⟩ := sheet_robin_at (a := a) (ell := m+2) s α i (θ+b) (apart i (.inr rfl))
  obtain ⟨F₂,s₂,e₂,d₂⟩ := sheet_robin_at (a := a) (ell := m+2) s α (i+1) (θ+b) (apart (i+1) (.inl (by omega)))
  let S : Plane → Plane := fun x => (stackTime+x.1,θ+x.2)
  have S0 : S (W (0,t)) = (stackTime,θ+b) := by rw [ew]; simp [S]
  have cS : ContDiff ℝ ∞ S := by unfold S; fun_prop
  let F : Plane → ℝ := fun x => (F₂ (S x)-F₁ (S x))/2
  have dF : DifferentiableAt ℝ F (W (0,t)) := by
    have h₁ : DifferentiableAt ℝ F₁ (S (W (0,t))) := by rw [S0]; exact s₁.differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ F₂ (S (W (0,t))) := by rw [S0]; exact s₂.differentiableAt (by simp)
    have hS := (cS.differentiable (by simp)) (W (0,t))
    have h : DifferentiableAt ℝ (fun x => F₂ (S x)-F₁ (S x)) (W (0,t)) := (h₂.comp _ hS).sub (h₁.comp _ hS)
    exact (h.mul_const (2:ℝ)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun x => div_eq_mul_inv _ _)
  have rob : HasDerivAt (fun x : ℝ => F (x,b)) (4/5*F (W (0,t))) 0 := by
    have sh : HasDerivAt (fun x : ℝ => stackTime+x) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add _
    have h := ((d₂.sub d₁).div_const 2).congr_deriv
      (show _ = 4/5*((F₂ (stackTime,θ+b)-F₁ (stackTime,θ+b))/2) by ring)
    have h' := (HasDerivAt.scomp_of_eq (0:ℝ) h sh (add_zero stackTime).symm).congr_deriv (one_smul ℝ _)
    refine h'.congr_deriv ?_
    change _ = 4/5*((F₂ (S (W (0,t)))-F₁ (S (W (0,t))))/2)
    rw [S0]
  have der := fac F dF rob
  -- the gap along the curve
  have cv : ContinuousAt (fun x : ℝ => ((x,t) : Plane)) 0 := by fun_prop
  have cW : ContinuousAt W (0,t) := near.self_of_nhds.1.continuousAt
  have cSW : ContinuousAt (fun x : ℝ => S (W (x,t))) 0 :=
    ContinuousAt.comp (g := S) cS.continuous.continuousAt (ContinuousAt.comp (g := W) (f := fun x : ℝ => ((x,t) : Plane)) cW cv)
  have val : ∀ᶠ x in 𝓝[≥] (0:ℝ), G (x,t) =
      stackGraphDenom (markBase W) (x,t)*stackGraphArea (markBase W) (x,t)*F (W (x,t)) := by
    have c₁ : ∀ᶠ x in 𝓝 (0:ℝ), ‖((x,t) : Plane)‖ < δ :=
      cv.norm.eventually_lt_const (by change ‖((0,t) : Plane)‖ < δ; rwa [nt])
    have f₁ := cSW.eventually (show ∀ᶠ q in 𝓝 (S (W (0,t))), _ from by rw [S0]; exact e₁)
    have f₂ := cSW.eventually (show ∀ᶠ q in 𝓝 (S (W (0,t))), _ from by rw [S0]; exact e₂)
    filter_upwards [(cv.eventually eG).filter_mono nhdsWithin_le_nhds,(cv.eventually near).filter_mono nhdsWithin_le_nhds,
      c₁.filter_mono nhdsWithin_le_nhds,f₁.filter_mono nhdsWithin_le_nhds,f₂.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x h₁ h₂ h₃ h₄ h₅ hx
    have w0 : 0 ≤ (W (x,t)).1 := (inv (x,t) h₃).2.2.1.mpr hx
    have T : stackTime ≤ (S (W (x,t))).1 := le_add_of_nonneg_right w0
    have q : collarSource (4/5) (a i j) ((4/5:ℝ) • W (x,t)) = stackNativePoint (S (W (x,t))) T :=
      (collarSource_position (c := 4/5) (by norm_num) (a i j) w0).2.2
    rw [← h₁ hx,stackGap_factor hW (m+2) a s α i j h₃.le hx (h₂.2.differentiableAt (by simp)),q]
    unfold verticalFactor stackingHalfGap
    change _ = _*((F₂ (S (W (x,t)))-F₁ (S (W (x,t))))/2)
    rw [h₄ T,h₅ T]
  have m0 : (0:ℝ) ∈ Ici (0:ℝ) := le_refl (0:ℝ)
  refine ⟨G,sG.of_le (by simp),eventually_nhdsWithin_iff.mpr (eG.mono fun x h hx => h hx),?_⟩
  exact neumann_of_curve (γ := fun x : ℝ => ((x,t) : Plane)) one_ne_zero (sG.differentiableAt (by simp))
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)).hasDerivWithinAt
    (der.hasDerivWithinAt.congr_of_eventuallyEq val (val.self_of_nhdsWithin m0))

end SteklovLean.Realization.Finite.StackOuter
