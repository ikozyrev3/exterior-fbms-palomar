module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.BridgeCatenoidVariation
public import SteklovLean.Realization.Finite.RingGluing

@[expose] public section

/-!
# A bridge core as a chart

A map which is `C¹` close to the scaled catenoid `a·cat` on a unit patch of the parameters is regular, its
normal is close to the normal of the catenoid, and its chords are comparable with `a` times the distance of the
parameters.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open ScaledHolder BridgeScale BridgeTail BridgeCurvature AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- `Y` is `C²` close to `a·cat` on the unit patch at `x₀`, relative to `a`. -/
def nearCatenoid (Y : Plane → ExteriorAmbient) (a : ℝ) (x₀ : Plane) : Prop :=
  ∀ x ∈ ball x₀ 1, ContDiffAt ℝ 2 Y x ∧ ‖fderiv ℝ (fun y => Y y-a • cat y.1 y.2) x‖ ≤ a/16 ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => Y y-a • cat y.1 y.2)) x‖ ≤ a/16

theorem nearCatenoid.congr {Y Y' : Plane → ExteriorAmbient} {a : ℝ} {x₀ : Plane}
    (h : nearCatenoid Y a x₀) (e : EqOn Y' Y (ball x₀ 1)) : nearCatenoid Y' a x₀ := by
  intro x hx
  have ev : Y' =ᶠ[𝓝 x] Y := eventually_of_mem (isOpen_ball.mem_nhds hx) e
  refine ⟨(h x hx).1.congr_of_eventuallyEq ev,?_⟩
  suffices key : (fun y => Y' y-a • cat y.1 y.2) =ᶠ[𝓝 x] fun y => Y y-a • cat y.1 y.2 by
    rw [key.fderiv_eq,key.fderiv.fderiv_eq]
    exact (h x hx).2
  exact ev.mono fun y hy => by beta_reduce; rw [hy]

/-- The scaled `C^{4,α}` estimate gives the `C²` estimate. -/
theorem nearCatenoid_of_holder {Y : Plane → ExteriorAmbient} {e : ExteriorAmbient} {α a r C : ℝ} {x₀ : Plane}
    (hr : 0 < r) (hC : 0 ≤ C) (small : r*C ≤ a/16)
    (h : MemScaledHolder (ball x₀ 1) 4 α 1 (fun x => r⁻¹ • (Y x-(e+a • cat x.1 x.2))))
    (hn : scaledHolderNorm (ball x₀ 1) 4 α 1 (fun x => r⁻¹ • (Y x-(e+a • cat x.1 x.2))) ≤ C) :
    nearCatenoid Y a x₀ := by
  let V := fun x : Plane => r⁻¹ • (Y x-(e+a • cat x.1 x.2))
  have cs : ContDiff ℝ ∞ fun x : Plane => a • cat x.1 x.2 := cat_smooth.const_smul a
  have eq : Y = fun x => r • V x+(e+a • cat x.1 x.2) := by
    funext x
    simp only [V]
    rw [smul_inv_smul₀ hr.ne',sub_add_cancel]
  intro x hx
  have hV : ContDiffAt ℝ 2 V x :=
    ((h.2.2.2.1 x hx).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by norm_num)
  constructor
  · rw [eq]
    exact (hV.const_smul r).add (contDiffAt_const.add (cs.contDiffAt.of_le (by simp)))
  · have e' : (fun y => Y y-a • cat y.1 y.2) = fun y => r • V y+e := by
      funext y
      conv_lhs => rw [eq]
      beta_reduce
      abel
    have first : fderiv ℝ (fun y => r • V y+e) =ᶠ[𝓝 x] fun y => r • fderiv ℝ V y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      have dV : DifferentiableAt ℝ V y :=
        ((h.2.2.2.1 y hy).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
      rw [fderiv_add_const,fderiv_fun_const_smul dV]
    have d2 : DifferentiableAt ℝ (fderiv ℝ V) x :=
      (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have nr : ‖r‖ = r := by rw [Real.norm_eq_abs,abs_of_pos hr]
    rw [e',first.fderiv_eq,first.self_of_nhds,fderiv_fun_const_smul d2]
    have j₁ := jet_le h (j := 1) (by norm_num) hx
    have j₂ := jet_le h (j := 2) (by norm_num) hx
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,norm_iteratedFDeriv_one] at j₁
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at j₂
    simp only [one_pow,one_mul] at j₁ j₂
    have m₁ := (mul_le_mul_of_nonneg_left (j₁.trans hn) hr.le).trans small
    have m₂ := (mul_le_mul_of_nonneg_left (j₂.trans hn) hr.le).trans small
    refine ⟨?_,?_⟩
    · rw [norm_smul,nr]; exact m₁
    · have := ContinuousLinearMap.opNorm_smul_le r (fderiv ℝ (fderiv ℝ V) x)
      rw [nr] at this
      exact this.trans m₂

theorem cat_frame (x : Plane) : fderiv ℝ (fun y : Plane => cat y.1 y.2) x (1,0) = catS x.1 x.2 ∧
    fderiv ℝ (fun y : Plane => cat y.1 y.2) x (0,1) = catT x.1 x.2 := by
  have hd := ((cat_smooth.differentiable (by simp)) x).hasFDerivAt
  constructor
  · exact (HasFDerivAt.comp_hasDerivAt x.1 (f := fun s : ℝ => (s,x.2)) hd
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).unique (cat_ds x.1 x.2)
  · exact (HasFDerivAt.comp_hasDerivAt x.2 (f := fun s : ℝ => (x.1,s)) hd
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).unique (cat_dt x.1 x.2)

theorem frame_norms (s t : ℝ) : ‖nor s t‖ = 1 ∧ ‖catS s t‖ = Real.cosh s ∧ ‖catT s t‖ = Real.cosh s ∧
    inner ℝ (nor s t) (catS s t) = 0 ∧ inner ℝ (nor s t) (catT s t) = 0 ∧
      inner ℝ (catS s t) (catT s t) = 0 := by
  have cp := Real.cosh_pos s
  have sq (v : ExteriorAmbient) {l : ℝ} (hl : 0 ≤ l) (h : inner ℝ v v = l^2) : ‖v‖ = l := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg v) hl).mp h
  have ct := Real.cos_sq_add_sin_sq t
  have hy := Real.cosh_sq s
  refine ⟨sq _ zero_le_one ?_,sq _ cp.le ?_,sq _ cp.le ?_,?_,?_,?_⟩
  · rw [nor,vec_inner,Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination ct-hy
  · rw [catS,vec_inner]
    linear_combination Real.sinh s^2*ct-hy
  · rw [catT,vec_inner]
    linear_combination Real.cosh s^2*ct
  · rw [nor,catS,vec_inner,Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -Real.sinh s*ct
  · rw [nor,catT,vec_inner]; ring
  · rw [catS,catT,vec_inner]; ring

/-- The oriented normal of an almost orthogonal frame. -/
theorem oriented_pos {z : SurfaceJet} {A : ℝ} (hA : 0 < A) (hn : ‖z.1‖ = 1)
    (hu : |‖z.2.1‖-A| ≤ A/16) (hv : |‖z.2.2.1‖-A| ≤ A/16) (hf : |inner ℝ z.2.1 z.2.2.1| ≤ A^2/7)
    (hp : |inner ℝ z.1 z.2.1| ≤ A/16) (hq : |inner ℝ z.1 z.2.2.1| ≤ A/16) :
    0 < inner ℝ (oriented z) z.1 := by
  obtain ⟨n,u,v,w⟩ := z
  change ‖n‖ = 1 at hn
  change |‖u‖-A| ≤ A/16 at hu
  change |‖v‖-A| ≤ A/16 at hv
  change |inner ℝ u v| ≤ A^2/7 at hf
  change |inner ℝ n u| ≤ A/16 at hp
  change |inner ℝ n v| ≤ A/16 at hq
  let E := inner ℝ u u
  let G := inner ℝ v v
  let f := inner ℝ u v
  let p := inner ℝ n u
  let q := inner ℝ n v
  have key : 0 < inner ℝ (AnnulusGraph.projected (n,u,v,w)) n := by
    have e : inner ℝ (AnnulusGraph.projected (n,u,v,w)) n = E*G-f^2-(G*p^2+E*q^2-2*(f*(p*q))) := by
      simp only [AnnulusGraph.projected,detJet,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq n,hn]
      rw [real_inner_comm n u,real_inner_comm n v]
      change (E*G-f^2)*1^2-(G*p-f*q)*p-(E*q-f*p)*q = _
      ring
    rw [e]
    have bd {l : ℝ} (h : |l-A| ≤ A/16) : A^2*(7/8) ≤ l^2 ∧ l^2 ≤ A^2*(9/8+1/100) := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      constructor
      · have := pow_le_pow_left₀ (by positivity) (show A*(15/16) ≤ l by linarith) 2
        linarith [sq_nonneg A]
      · have := pow_le_pow_left₀ (by linarith) (show l ≤ A*(17/16) by linarith) 2
        linarith [sq_nonneg A]
    obtain ⟨E₁,E₂⟩ := bd hu
    obtain ⟨G₁,G₂⟩ := bd hv
    rw [← real_inner_self_eq_norm_sq] at E₁ E₂ G₁ G₂
    change A^2*(7/8) ≤ E at E₁
    change E ≤ _ at E₂
    change A^2*(7/8) ≤ G at G₁
    change G ≤ _ at G₂
    have A2 : 0 < A^2 := by positivity
    have p₂ : p^2 ≤ A^2/256 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hp 2
      rw [sq_abs] at this
      linarith
    have q₂ : q^2 ≤ A^2/256 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hq 2
      rw [sq_abs] at this
      linarith
    have f₂ : f^2 ≤ (A^2/7)^2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hf 2
      rwa [sq_abs] at this
    have m₁ : A^2*(7/8)*(A^2*(7/8)) ≤ E*G := mul_le_mul E₁ G₁ (by positivity) (by linarith)
    have m₂ : G*p^2 ≤ A^2*(9/8+1/100)*(A^2/256) := mul_le_mul G₂ p₂ (sq_nonneg _) (by positivity)
    have m₃ : E*q^2 ≤ A^2*(9/8+1/100)*(A^2/256) := mul_le_mul E₂ q₂ (sq_nonneg _) (by positivity)
    have m₄ : -(f*(p*q)) ≤ A^2/7*(A/16*(A/16)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul,abs_mul]
      exact mul_le_mul hf (mul_le_mul hp hq (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    have A4 : 0 < A^2*A^2 := by positivity
    linarith
  have ne : AnnulusGraph.projected (n,u,v,w) ≠ 0 := fun h => by
    rw [h,inner_zero_left] at key
    exact lt_irrefl _ key
  change 0 < inner ℝ (‖AnnulusGraph.projected (n,u,v,w)‖⁻¹ • AnnulusGraph.projected (n,u,v,w)) n
  rw [real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr ne)) key

theorem nearCatenoid.oriented {Y : Plane → ExteriorAmbient} {a : ℝ} {x₀ x : Plane} (ha : 0 < a)
    (h : nearCatenoid Y a x₀) (hx : x ∈ ball x₀ 1) :
    0 < inner ℝ (oriented (jet (nor x.1 x.2) Y x.1 x.2 1)) (nor x.1 x.2) := by
  obtain ⟨hY,hd,_⟩ := h x hx
  have cs : DifferentiableAt ℝ (fun y : Plane => a • cat y.1 y.2) x :=
    (cat_smooth.const_smul a).differentiable (by simp) x
  have dY : DifferentiableAt ℝ Y x := hY.differentiableAt (by simp)
  let L := fderiv ℝ (fun y : Plane => Y y-a • cat y.1 y.2) x
  have split (w : Plane) : fderiv ℝ Y x w = a • fderiv ℝ (fun y : Plane => cat y.1 y.2) x w+L w := by
    have e : L = fderiv ℝ Y x-a • fderiv ℝ (fun y : Plane => cat y.1 y.2) x := by
      change fderiv ℝ (fun y : Plane => Y y-a • cat y.1 y.2) x = _
      rw [fderiv_fun_sub dY cs,fderiv_fun_const_smul (cat_smooth.differentiable (by simp) x)]
    rw [e]
    simp
  let c := Real.cosh x.1
  have c1 : 1 ≤ c := Real.one_le_cosh _
  obtain ⟨n₁,n₂,n₃,n₄,n₅,n₆⟩ := frame_norms x.1 x.2
  have err {w : Plane} (hw : ‖w‖ ≤ 1) : ‖L w‖ ≤ a/16 := by
    calc ‖L w‖ ≤ ‖L‖*‖w‖ := L.le_opNorm w
      _ ≤ a/16*1 := mul_le_mul hd hw (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have w₁ : ‖((1,0) : Plane)‖ ≤ 1 := by simp [Prod.norm_def]
  have w₂ : ‖((0,1) : Plane)‖ ≤ 1 := by simp [Prod.norm_def]
  have s₁ := split (1,0)
  have s₂ := split (0,1)
  rw [(cat_frame x).1] at s₁
  rw [(cat_frame x).2] at s₂
  have aA : a/16 ≤ a*c/16 := by
    have := mul_le_mul_of_nonneg_left c1 ha.le
    linarith
  have nrm {v e : ExteriorAmbient} (hv : ‖v‖ = c) (he : ‖e‖ ≤ a/16) : |‖a • v+e‖-a*c| ≤ a*c/16 := by
    have h₁ : ‖a • v‖ = a*c := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,hv]
    rw [← h₁]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left,h₁]
    exact he.trans aA
  have orth {v e : ExteriorAmbient} (hv : inner ℝ (nor x.1 x.2) v = 0) (he : ‖e‖ ≤ a/16) :
      |inner ℝ (nor x.1 x.2) (a • v+e)| ≤ a*c/16 := by
    rw [inner_add_right,real_inner_smul_right,hv,mul_zero,zero_add]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [n₁,one_mul]
    exact he.trans aA
  have ej := jet_eq (t := x.1) (θ := x.2) hY (nor x.1 x.2) 1
  rw [ej]
  refine oriented_pos (A := a*c) (by positivity) n₁ ?_ ?_ ?_ ?_ ?_
  · change |‖fderiv ℝ Y x (1,0)‖-a*c| ≤ _
    rw [s₁]; exact nrm n₂ (err w₁)
  · change |‖fderiv ℝ Y x (0,1)‖-a*c| ≤ _
    rw [s₂]; exact nrm n₃ (err w₂)
  · change |inner ℝ (fderiv ℝ Y x (1,0)) (fderiv ℝ Y x (0,1))| ≤ _
    rw [s₁,s₂]
    have e₁ := err w₁
    have e₂ := err w₂
    generalize L (1,0) = P at *
    generalize L (0,1) = Q at *
    have e : inner ℝ (a • catS x.1 x.2+P) (a • catT x.1 x.2+Q) =
        a*inner ℝ (catS x.1 x.2) Q+a*inner ℝ P (catT x.1 x.2)+inner ℝ P Q := by
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,n₆]
      ring
    rw [e]
    have b₁ := abs_real_inner_le_norm (catS x.1 x.2) Q
    have b₂ := abs_real_inner_le_norm P (catT x.1 x.2)
    have b₃ := abs_real_inner_le_norm P Q
    rw [n₂] at b₁
    rw [n₃] at b₂
    have c₁ : |inner ℝ (catS x.1 x.2) Q| ≤ c*(a*c/16) :=
      b₁.trans (mul_le_mul_of_nonneg_left (e₂.trans aA) (by positivity))
    have c₂ : |inner ℝ P (catT x.1 x.2)| ≤ a*c/16*c :=
      b₂.trans (mul_le_mul_of_nonneg_right (e₁.trans aA) (by positivity))
    have c₃ : |inner ℝ P Q| ≤ a*c/16*(a*c/16) :=
      b₃.trans (mul_le_mul (e₁.trans aA) (e₂.trans aA) (norm_nonneg _) (by positivity))
    have t₁ := abs_add_three (a*inner ℝ (catS x.1 x.2) Q) (a*inner ℝ P (catT x.1 x.2)) (inner ℝ P Q)
    rw [abs_mul,abs_mul,abs_of_pos ha] at t₁
    have d₁ := mul_le_mul_of_nonneg_left c₁ ha.le
    have d₂ := mul_le_mul_of_nonneg_left c₂ ha.le
    have pos : 0 ≤ (a*c)^2 := sq_nonneg _
    have x₁ : a*(c*(a*c/16)) = (a*c)^2/16 := by ring
    have x₂ : a*(a*c/16*c) = (a*c)^2/16 := by ring
    have x₃ : a*c/16*(a*c/16) = (a*c)^2/256 := by ring
    rw [x₁] at d₁
    rw [x₂] at d₂
    rw [x₃] at c₃
    linarith
  · change |inner ℝ (nor x.1 x.2) (fderiv ℝ Y x (1,0))| ≤ _
    rw [s₁]; exact orth n₄ (err w₁)
  · change |inner ℝ (nor x.1 x.2) (fderiv ℝ Y x (0,1))| ≤ _
    rw [s₂]; exact orth n₅ (err w₂)

/-- Chords of the catenoid. -/
theorem cat_chord (x y : Plane) (h : |x.2-y.2| ≤ 2) :
    dist x y/2 ≤ ‖cat x.1 x.2-cat y.1 y.2‖ := by
  have e : ‖cat x.1 x.2-cat y.1 y.2‖^2 = (Real.cosh x.1-Real.cosh y.1)^2+
      Real.cosh x.1*Real.cosh y.1*(4*Real.sin ((x.2-y.2)/2)^2)+(x.1-y.1)^2 := by
    have v : cat x.1 x.2-cat y.1 y.2 = vec (Real.cosh x.1*Real.cos x.2-Real.cosh y.1*Real.cos y.2)
        (Real.cosh x.1*Real.sin x.2-Real.cosh y.1*Real.sin y.2) (x.1-y.1) := by
      unfold cat vec
      module
    have s : 4*Real.sin ((x.2-y.2)/2)^2 = 2-2*(Real.cos x.2*Real.cos y.2+Real.sin x.2*Real.sin y.2) := by
      rw [← Real.cos_sub,Real.sin_sq_eq_half_sub]
      rw [show 2*((x.2-y.2)/2) = x.2-y.2 by ring]
      ring
    rw [v,← real_inner_self_eq_norm_sq,vec_inner,s]
    linear_combination Real.cosh x.1^2*Real.cos_sq_add_sin_sq x.2+
      Real.cosh y.1^2*Real.cos_sq_add_sin_sq y.2
  have cc : 1 ≤ Real.cosh x.1*Real.cosh y.1 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have s2 : (x.2-y.2)^2/4 ≤ 4*Real.sin ((x.2-y.2)/2)^2 := by
    have h₁ := Real.mul_le_sin (x := |x.2-y.2|/2) (by positivity) (by linarith [Real.two_le_pi])
    have h₂ : 1/2 ≤ 2/Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_le_four]
    have h₃ : |x.2-y.2|/4 ≤ Real.sin (|x.2-y.2|/2) := by
      have := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ |x.2-y.2|/2 by positivity)
      linarith
    have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
    have h₅ : Real.sin (|x.2-y.2|/2)^2 = Real.sin ((x.2-y.2)/2)^2 := by
      rcases abs_cases (x.2-y.2) with ⟨h,_⟩ | ⟨h,_⟩
      · rw [h]
      · rw [h,neg_div,Real.sin_neg,neg_sq]
    rw [h₅] at h₄
    have h₆ : (|x.2-y.2|/4)^2 = (x.2-y.2)^2/16 := by rw [div_pow,sq_abs]; norm_num
    rw [h₆] at h₄
    linarith
  have s3 : 4*Real.sin ((x.2-y.2)/2)^2 ≤ Real.cosh x.1*Real.cosh y.1*(4*Real.sin ((x.2-y.2)/2)^2) :=
    le_mul_of_one_le_left (by positivity) cc
  have d : dist x y^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    rcases max_cases |x.1-y.1| |x.2-y.2| with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h,sq_abs]
    · linarith [sq_nonneg (x.2-y.2)]
    · linarith [sq_nonneg (x.1-y.1)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [e]
  have : (dist x y/2)^2 = dist x y^2/4 := by ring
  rw [this]
  linarith [sq_nonneg (Real.cosh x.1-Real.cosh y.1),sq_nonneg (x.1-y.1)]

theorem nearCatenoid.chord {Y : Plane → ExteriorAmbient} {a : ℝ} {x₀ x y : Plane} (ha : 0 < a)
    (h : nearCatenoid Y a x₀) (hx : x ∈ ball x₀ 1) (hy : y ∈ ball x₀ 1) :
    a/4*dist x y ≤ ‖Y x-Y y‖ ∧ ‖Y x-Y y‖ ≤ a*(3*Real.cosh (|x₀.1|+1))*dist x y := by
  let V := fun z : Plane => Y z-a • cat z.1 z.2
  have cs : Differentiable ℝ fun y : Plane => cat y.1 y.2 := cat_smooth.differentiable (by simp)
  have dV (z : Plane) (hz : z ∈ ball x₀ 1) : DifferentiableAt ℝ V z :=
    ((h z hz).1.differentiableAt (by simp)).sub ((cs z).const_smul a)
  have lip := (convex_ball x₀ 1).norm_image_sub_le_of_norm_fderiv_le dV (fun z hz => (h z hz).2.1) hy hx
  rw [← dist_eq_norm x y] at lip
  have d0 : 0 ≤ dist x y := dist_nonneg
  have c1 := Real.one_le_cosh (|x₀.1|+1)
  have hφ : |x.2-y.2| ≤ 2 := by
    have h₁ : |x.2-y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y x₀]
  have eq : Y x-Y y = a • (cat x.1 x.2-cat y.1 y.2)+(V x-V y) := by
    simp only [V]
    module
  have na : ‖a • (cat x.1 x.2-cat y.1 y.2)‖ = a*‖cat x.1 x.2-cat y.1 y.2‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (cat_chord x y hφ) ha.le
    have h₂ := norm_sub_le_norm_add (a • (cat x.1 x.2-cat y.1 y.2)) (V x-V y)
    rw [← eq,na] at h₂
    have : 0 ≤ a*dist x y := by positivity
    linarith
  · have up : ‖cat x.1 x.2-cat y.1 y.2‖ ≤ 2*Real.cosh (|x₀.1|+1)*dist x y := by
      have := (convex_ball x₀ 1).norm_image_sub_le_of_norm_fderiv_le (f := fun y : Plane => cat y.1 y.2)
        (C := 2*Real.cosh (|x₀.1|+1)) (fun z _ => cs z) (fun z hz => ?_) hy hx
      · rwa [← dist_eq_norm x y] at this
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        have sp : w = w.1 • ((1,0) : Plane)+w.2 • ((0,1) : Plane) := by ext <;> simp
        have cz : Real.cosh z.1 ≤ Real.cosh (|x₀.1|+1) := by
          rw [Real.cosh_le_cosh,abs_of_pos (show 0 < |x₀.1|+1 by positivity)]
          have h₁ : |z.1-x₀.1| ≤ dist z x₀ := by rw [← Real.dist_eq]; exact le_max_left _ _
          linarith [abs_sub_abs_le_abs_sub z.1 x₀.1,mem_ball.mp hz]
        obtain ⟨_,n₂,n₃,_⟩ := frame_norms z.1 z.2
        have w₁ : |w.1| ≤ ‖w‖ := le_max_left _ _
        have w₂ : |w.2| ≤ ‖w‖ := le_max_right _ _
        conv_lhs => rw [sp]
        rw [map_add,map_smul,map_smul,(cat_frame z).1,(cat_frame z).2]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,n₂,n₃,Real.norm_eq_abs,Real.norm_eq_abs]
        have a₁ := mul_le_mul w₁ cz (Real.cosh_pos _).le (norm_nonneg _)
        have a₂ := mul_le_mul w₂ cz (Real.cosh_pos _).le (norm_nonneg _)
        linarith
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [na]
    have h₁ := mul_le_mul_of_nonneg_left up ha.le
    have h₂ : a*dist x y ≤ a*dist x y*Real.cosh (|x₀.1|+1) := le_mul_of_one_le_right (by positivity) c1
    have : 0 ≤ a*dist x y := by positivity
    linarith

end SteklovLean.Realization.Finite.InitialError
