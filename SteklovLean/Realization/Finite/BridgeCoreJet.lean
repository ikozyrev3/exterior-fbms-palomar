module

public import SteklovLean.Realization.Finite.CoreChart

@[expose] public section

/-!
# The jet of a bridge core, at its own scale

On the core of a bridge the chart `Y` is `C²` close to the scaled catenoid `a·cat`. Hence with `r = a cosh σ`,
`(r/2)|v| ≤ |DY v| ≤ 3r|v|` and `|D²Y(v,w)| ≤ 5r|v||w|` (`nearCatenoid.jet`): the chart has bounded geometry at the scale `r`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open ScaledHolder BridgeScale BridgeTail BridgeCurvature AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The differential of the unit catenoid is `cosh σ` times an isometry for the Euclidean norm. -/
theorem cat_fderiv (x v : Plane) : fderiv ℝ (fun y : Plane => cat y.1 y.2) x v = v.1 • catS x.1 x.2+v.2 • catT x.1 x.2 := by
  have : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by simp
  conv_lhs => rw [this]
  rw [map_add,map_smul,map_smul,(cat_frame x).1,(cat_frame x).2]

theorem cat_fderiv_sq (x v : Plane) :
    ‖fderiv ℝ (fun y : Plane => cat y.1 y.2) x v‖^2 = Real.cosh x.1^2*(v.1^2+v.2^2) := by
  obtain ⟨_,n₂,n₃,_,_,n₆⟩ := frame_norms x.1 x.2
  rw [cat_fderiv,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,n₆,norm_smul,norm_smul,n₂,n₃,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem cat_fderiv_bounds (x v : Plane) :
    Real.cosh x.1*‖v‖ ≤ ‖fderiv ℝ (fun y : Plane => cat y.1 y.2) x v‖ ∧
      ‖fderiv ℝ (fun y : Plane => cat y.1 y.2) x v‖ ≤ 2*Real.cosh x.1*‖v‖ := by
  have c0 := Real.cosh_pos x.1
  have e := cat_fderiv_sq x v
  have h₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h₂ : |v.2| ≤ ‖v‖ := norm_snd_le v
  have s₁ : v.1^2 ≤ ‖v‖^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have s₂ : v.2^2 ≤ ‖v‖^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have low : ‖v‖^2 ≤ v.1^2+v.2^2 := by
    rcases max_choice ‖v.1‖ ‖v.2‖ with h | h
    · rw [Prod.norm_def,h,Real.norm_eq_abs,sq_abs]; linarith [sq_nonneg v.2]
    · rw [Prod.norm_def,h,Real.norm_eq_abs,sq_abs]; linarith [sq_nonneg v.1]
  have c2 : 0 < Real.cosh x.1^2 := by positivity
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [e,mul_pow]
    exact mul_le_mul_of_nonneg_left low c2.le
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [e,mul_pow,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) c2.le,mul_nonneg c2.le (sq_nonneg ‖v‖)]

theorem catSS_norm (s t : ℝ) : ‖catSS s t‖ ≤ Real.cosh s := by
  refine le_of_sq_le_sq ?_ (Real.cosh_pos s).le
  rw [← real_inner_self_eq_norm_sq,catSS,vec_inner]
  nlinarith [Real.cos_sq_add_sin_sq t]

theorem catST_norm (s t : ℝ) : ‖catST s t‖ ≤ Real.cosh s := by
  refine le_of_sq_le_sq ?_ (Real.cosh_pos s).le
  rw [← real_inner_self_eq_norm_sq,catST,vec_inner]
  nlinarith [Real.cos_sq_add_sin_sq t,Real.cosh_sq s]

/-- A bilinear map of the plane is bounded by its values on the frame. -/
theorem bilinear_frame_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (A : Plane →L[ℝ] Plane →L[ℝ] W) {C : ℝ}
    (h₁ : ‖A (1,0) (1,0)‖ ≤ C) (h₂ : ‖A (1,0) (0,1)‖ ≤ C) (h₃ : ‖A (0,1) (1,0)‖ ≤ C) (h₄ : ‖A (0,1) (0,1)‖ ≤ C)
    (v w : Plane) : ‖A v w‖ ≤ 4*C*(‖v‖*‖w‖) := by
  have e (v : Plane) : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by simp
  have C0 : 0 ≤ C := (norm_nonneg _).trans h₁
  have t {p q : ℝ} {z : W} (hp : |p| ≤ ‖v‖) (hq : |q| ≤ ‖w‖) (hz : ‖z‖ ≤ C) : ‖p • q • z‖ ≤ ‖v‖*‖w‖*C := by
    rw [norm_smul,norm_smul,← mul_assoc]
    exact mul_le_mul (mul_le_mul hp hq (abs_nonneg _) (norm_nonneg _)) hz (norm_nonneg _) (by positivity)
  have eq : A v w = (v.1 • w.1 • A (1,0) (1,0)+v.1 • w.2 • A (1,0) (0,1))+
      (v.2 • w.1 • A (0,1) (1,0)+v.2 • w.2 • A (0,1) (0,1)) := by
    conv_lhs => rw [e v,e w]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_add]
    rw [smul_comm w.1 v.1,smul_comm w.1 v.2,smul_comm w.2 v.1,smul_comm w.2 v.2]
    abel
  rw [eq]
  have v₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
  have v₂ : |v.2| ≤ ‖v‖ := norm_snd_le v
  have w₁ : |w.1| ≤ ‖w‖ := norm_fst_le w
  have w₂ : |w.2| ≤ ‖w‖ := norm_snd_le w
  have := norm_add₄_le (a := v.1 • w.1 • A (1,0) (1,0)) (b := v.1 • w.2 • A (1,0) (0,1))
    (c := v.2 • w.1 • A (0,1) (1,0)) (d := v.2 • w.2 • A (0,1) (0,1))
  rw [← add_assoc]
  linarith [t v₁ w₁ h₁,t v₁ w₂ h₂,t v₂ w₁ h₃,t v₂ w₂ h₄]

theorem cat_second (x v w : Plane) :
    ‖fderiv ℝ (fderiv ℝ (fun y : Plane => cat y.1 y.2)) x v w‖ ≤ 4*Real.cosh x.1*(‖v‖*‖w‖) := by
  let c : Plane → ExteriorAmbient := fun y => cat y.1 y.2
  have d2 : HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) x) x :=
    ((cat_smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  have ap (w : Plane) : HasFDerivAt (fun z => fderiv ℝ c z w)
      ((ContinuousLinearMap.apply ℝ ExteriorAmbient w).comp (fderiv ℝ (fderiv ℝ c) x)) x :=
    (ContinuousLinearMap.apply ℝ ExteriorAmbient w).hasFDerivAt.comp x d2
  have a₁₁ : fderiv ℝ (fderiv ℝ c) x (1,0) (1,0) = catSS x.1 x.2 := by
    have h := HasFDerivAt.comp_hasDerivAt x.1 (f := fun s : ℝ => (s,x.2)) (ap (1,0))
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
    refine h.unique ((catS_ds x.1 x.2).congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact (cat_frame (s,x.2)).1
  have a₁₂ : fderiv ℝ (fderiv ℝ c) x (1,0) (0,1) = catST x.1 x.2 := by
    have h := HasFDerivAt.comp_hasDerivAt x.1 (f := fun s : ℝ => (s,x.2)) (ap (0,1))
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
    refine h.unique ((catT_ds x.1 x.2).congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact (cat_frame (s,x.2)).2
  have a₂₂ : fderiv ℝ (fderiv ℝ c) x (0,1) (0,1) = -catSS x.1 x.2 := by
    have h := HasFDerivAt.comp_hasDerivAt x.2 (f := fun s : ℝ => (x.1,s)) (ap (0,1))
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
    refine h.unique ((catT_dt x.1 x.2).congr_of_eventuallyEq (.of_forall fun s => ?_))
    exact (cat_frame (x.1,s)).2
  have a₂₁ : fderiv ℝ (fderiv ℝ c) x (0,1) (1,0) = catST x.1 x.2 := by
    rw [← a₁₂]
    exact (cat_smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (0,1) (1,0)
  refine bilinear_frame_le _ ?_ ?_ ?_ ?_ v w
  · exact a₁₁ ▸ catSS_norm _ _
  · exact a₁₂ ▸ catST_norm _ _
  · exact a₂₁ ▸ catST_norm _ _
  · exact a₂₂ ▸ (norm_neg (catSS x.1 x.2)).trans_le (catSS_norm _ _)

/-- **The core of a bridge has bounded geometry at the scale `r = a cosh σ`.** -/
theorem nearCatenoid.jet {Y : Plane → ExteriorAmbient} {a : ℝ} {x₀ x : Plane} (ha : 0 < a)
    (h : nearCatenoid Y a x₀) (hx : x ∈ ball x₀ 1) :
    let r := a*Real.cosh x.1
    ContDiffAt ℝ 2 Y x ∧ (∀ v, r/2*‖v‖ ≤ ‖fderiv ℝ Y x v‖ ∧ ‖fderiv ℝ Y x v‖ ≤ 3*r*‖v‖) ∧
      ∀ v w, ‖fderiv ℝ (fderiv ℝ Y) x v w‖ ≤ 5*r*(‖v‖*‖w‖) := by
  intro r
  obtain ⟨hY,h₁,h₂⟩ := h x hx
  let c : Plane → ExteriorAmbient := fun y => cat y.1 y.2
  let V : Plane → ExteriorAmbient := fun y => Y y-a • c y
  have cs : ContDiffAt ℝ 2 c x := (cat_smooth.of_le (by simp)).contDiffAt
  have hV : ContDiffAt ℝ 2 V x := hY.sub (cs.const_smul a)
  have ar : a ≤ r := le_mul_of_one_le_right ha.le (Real.one_le_cosh _)
  have near {f : Plane → ExteriorAmbient} (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have two {f : Plane → ExteriorAmbient} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e₁ : fderiv ℝ Y =ᶠ[𝓝 x] fun y => fderiv ℝ V y+a • fderiv ℝ c y := by
    filter_upwards [near hV,near cs] with y hy hy'
    have : Y = fun y => V y+a • c y := by funext y; simp [V]
    conv_lhs => rw [this]
    exact (hy.hasFDerivAt.add (hy'.hasFDerivAt.const_smul a)).fderiv
  have s₁ (v : Plane) : fderiv ℝ Y x v = fderiv ℝ V x v+a • fderiv ℝ c x v := by
    rw [e₁.self_of_nhds]; rfl
  have s₂ (v w : Plane) : fderiv ℝ (fderiv ℝ Y) x v w = fderiv ℝ (fderiv ℝ V) x v w+a • fderiv ℝ (fderiv ℝ c) x v w := by
    have := ((two hV).hasFDerivAt.add ((two cs).hasFDerivAt.const_smul a)).fderiv
    rw [e₁.fderiv_eq]
    exact congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] ExteriorAmbient => L v w) this
  refine ⟨hY,fun v => ?_,fun v w => ?_⟩
  · obtain ⟨b₁,b₂⟩ := cat_fderiv_bounds x v
    have n : ‖a • fderiv ℝ c x v‖ = a*‖fderiv ℝ c x v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    have q : ‖fderiv ℝ V x v‖ ≤ r/16*‖v‖ :=
      ((fderiv ℝ V x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h₁.trans (by linarith)) (norm_nonneg _))
    have b₃ := mul_le_mul_of_nonneg_left b₁ ha.le
    have b₄ := mul_le_mul_of_nonneg_left b₂ ha.le
    rw [← mul_assoc] at b₃
    rw [show a*(2*Real.cosh x.1*‖v‖) = 2*r*‖v‖ by simp only [r]; ring] at b₄
    have rv : 0 ≤ r*‖v‖ := mul_nonneg (ha.le.trans ar) (norm_nonneg _)
    change r*‖v‖ ≤ a*‖fderiv ℝ c x v‖ at b₃
    change a*‖fderiv ℝ c x v‖ ≤ _ at b₄
    have t₁ := norm_add_le (fderiv ℝ V x v) (a • fderiv ℝ c x v)
    have t₂ := norm_sub_le_norm_add (a • fderiv ℝ c x v) (fderiv ℝ V x v)
    rw [add_comm (a • _)] at t₂
    rw [s₁]
    constructor <;> linarith
  · rw [s₂]
    refine (norm_add_le _ _).trans ?_
    have n : ‖a • fderiv ℝ (fderiv ℝ c) x v w‖ ≤ 4*r*(‖v‖*‖w‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (cat_second x v w) ha.le).trans_eq (by simp only [r]; ring)
    have q : ‖fderiv ℝ (fderiv ℝ V) x v w‖ ≤ r*(‖v‖*‖w‖) := by
      refine ((fderiv ℝ (fderiv ℝ V) x).le_opNorm₂ v w).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₂.trans (by linarith)) (by positivity)
    linarith

end SteklovLean.Realization.Finite.InitialError
