module

public import SteklovLean.Realization.Finite.EndPatch
public import SteklovLean.Realization.Finite.FieldSource
public import SteklovLean.Realization.Finite.ScaledEndScalars
public import SteklovLean.Realization.Finite.SharpMiddleSource

@[expose] public section

/-!
# The graph of a Jacobi field on a small patch far from the origin

Where `|Y| ≥ 7/2` the auxiliary graph is the Euclidean normal graph. On patches of size `r` in the
coordinates `(t,θ)` around height `t` lengths are multiplied by `λ(t)`, and the normalized curvature at
the scale `λ(t) r` is again at most `C a² M³`, uniformly in the parameter `c ≥ 1/2` and in `t`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

theorem cosh_chord (a b : ℝ) :
    (Real.cosh ((a+b)/2))^2*(a-b)^2 ≤ (Real.cosh a-Real.cosh b)^2+(a-b)^2 := by
  have e : Real.cosh a-Real.cosh b = 2*Real.sinh ((a+b)/2)*Real.sinh ((a-b)/2) := by
    have h₁ : a = (a+b)/2+(a-b)/2 := by ring
    have h₂ : b = (a+b)/2-(a-b)/2 := by ring
    conv_lhs => rw [h₁,h₂,Real.cosh_add,Real.cosh_sub]
    ring
  have s : ((a-b)/2)^2 ≤ Real.sinh ((a-b)/2)^2 := by
    refine sq_le_sq.mpr ?_
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  rw [e,Real.cosh_sq]
  have := mul_le_mul_of_nonneg_left s (sq_nonneg (2*Real.sinh ((a+b)/2)))
  linarith [show (2*Real.sinh ((a+b)/2))^2*((a-b)/2)^2 = Real.sinh ((a+b)/2)^2*(a-b)^2 by ring,
    show (2*Real.sinh ((a+b)/2))^2*Real.sinh ((a-b)/2)^2 =
      (2*Real.sinh ((a+b)/2)*Real.sinh ((a-b)/2))^2 by ring]

/-- The chord of the annulus near height `t` in units of `λ(t)`. -/
theorem annulus_chord_far {c t : ℝ} (hc : 0 < c) (hc1 : c < 1) {x y : Plane} (hx : Real.artanh c ≤ x.1)
    (hy : Real.artanh c ≤ y.1) (tx : |x.1-t| ≤ 1) (ty : |y.1-t| ≤ 1) (hd : dist x y ≤ 2) :
    annulusRadius c t/9*dist x y ≤ ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖ := by
  have h := ambient_chord_identity (c := c) (⟨x.1,hx⟩,(x.2 : AddCircle (2*Real.pi)))
    (⟨y.1,hy⟩,(y.2 : AddCircle (2*Real.pi)))
  rw [annulusCylinderPosition_coe,annulusCylinderPosition_coe,dist_eq_norm] at h
  change _ = (annulusRadius c y.1-annulusRadius c x.1)^2+annulusRadius c x.1*annulusRadius c y.1*
    angleChord (((y.2 : ℝ) : Real.Angle)-((x.2 : ℝ) : Real.Angle))^2+(neckScale c*(y.1-x.1))^2 at h
  have n0 := neckScale_pos hc hc1
  have r0 := annulusRadius_pos hc hc1 t
  have low (s : ℝ) (hs : |s-t| ≤ 1) : annulusRadius c t/3 ≤ annulusRadius c s := by
    have h₁ := end_radius_compare hc hc1 (show |t-s| ≤ 1 by rwa [abs_sub_comm])
    have h₂ := annulusRadius_pos hc hc1 s
    have h₃ := mul_le_mul_of_nonneg_right (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) h₂.le
    linarith
  have a₁ := abs_le.mp tx
  have a₂ := abs_le.mp ty
  have mid := low ((y.1+x.1)/2) (abs_le.mpr ⟨by linarith [a₁.1,a₂.1],by linarith [a₁.2,a₂.2]⟩)
  have b₁ : (annulusRadius c t/3)^2*(y.1-x.1)^2 ≤
      (annulusRadius c y.1-annulusRadius c x.1)^2+(neckScale c*(y.1-x.1))^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (cosh_chord y.1 x.1) (sq_nonneg (neckScale c))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) mid 2) (sq_nonneg (y.1-x.1))
    unfold annulusRadius at h₂ ⊢
    linarith
  have h₂ : |y.2-x.2| ≤ dist x y := by rw [abs_sub_comm,← Real.dist_eq]; exact le_max_right _ _
  have h₃ := angleChord_lower_bound_toReal ((y.2-x.2 : ℝ) : Real.Angle)
  have p := Real.pi_gt_three
  have b := abs_le.mp (h₂.trans hd)
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith,by linarith⟩] at h₃
  rw [← Real.Angle.coe_sub] at h
  have b₂ : (annulusRadius c t/3)^2*((y.2-x.2)^2/9) ≤ annulusRadius c x.1*annulusRadius c y.1*
      angleChord ((y.2-x.2 : ℝ) : Real.Angle)^2 := by
    have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
    rw [div_pow,sq_abs] at h₄
    have h₄' : (y.2-x.2)^2/9 ≤ angleChord ((y.2-x.2 : ℝ) : Real.Angle)^2 := by
      rw [show (9:ℝ) = 3^2 by norm_num]; exact h₄
    have h₅ := mul_le_mul (low x.1 tx) (low y.1 ty) (by positivity) (annulusRadius_pos hc hc1 _).le
    rw [sq (annulusRadius c t/3)]
    exact mul_le_mul h₅ h₄' (by positivity)
      (mul_pos (annulusRadius_pos hc hc1 _) (annulusRadius_pos hc hc1 _)).le
  have b₃ : dist x y^2 ≤ (y.1-x.1)^2+(y.2-x.2)^2 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    rcases max_choice |x.1-y.1| |x.2-y.2| with e | e <;> rw [e,sq_abs]
    · linarith [sq_nonneg (y.2-x.2),show (x.1-y.1)^2 = (y.1-x.1)^2 by ring]
    · linarith [sq_nonneg (y.1-x.1),show (x.2-y.2)^2 = (y.2-x.2)^2 by ring]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h]
  have b₄ := mul_le_mul_of_nonneg_left b₃ (sq_nonneg (annulusRadius c t/9))
  have b₅ : 0 ≤ (annulusRadius c t/3)^2*(y.1-x.1)^2 := by positivity
  linarith [show (annulusRadius c t/9*dist x y)^2 = (annulusRadius c t/9)^2*dist x y^2 by ring,
    show (annulusRadius c t/3)^2 = 9*(annulusRadius c t/9)^2 by ring]

/-- **The far part.** Patches where `|Y| ≥ 7/2`. -/
theorem far_field_source {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C L : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ L ∧ ∀ {S T : Set Plane} {c t θ r a M P : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t → IsOpen S → Convex ℝ S →
      S ⊆ ball (t,θ) 1 → T ⊆ closure S → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x ∧ annulusRadius c t ≤ 2*annulusRadius c x.1 ∧ Real.artanh c ≤ x.1 ∧
        7/2 ≤ ‖annulusPosition c x.1 x.2‖) → 1 ≤ M → 1 ≤ P →
      |a| ≤ P*r^2 → |a| *M ≤ ε*r →
      sheetEstimate α c r (annulusRadius c t) L
        (C*P*a^2*M^3) (a • u) T := by
  obtain ⟨B,hB,main⟩ := end_holder_with_loss ha ha1
  obtain ⟨K,hK,phase⟩ := end_phase_control 1 ha ha1
  refine ⟨1/(200*(1+K)),4*B+1,K+10,by positivity,by positivity,by linarith,?_⟩
  intro S T c t θ r a M P u hc hc1 ht hl ho hv hs hT hd hr1 hu hnu jac hM hP ha2 hsm
  have hr : 0 < r := hu.2.2.1
  let l := annulusRadius c t
  have l0 : 0 < l := annulusRadius_pos hc hc1 t
  have hl' : 1/2 ≤ l := hl
  have e1 : 1/(200*(1+K)) ≤ 1/200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have M0 : 0 < M := by linarith
  have aM0 : 0 ≤ |a| *M := by positivity
  have q₁ : |a| *M ≤ 1/200*r := hsm.trans (mul_le_mul_of_nonneg_right e1 hr.le)
  have q₂ : (1+K)*(|a| *M) ≤ 1/200*r := by
    have h := mul_le_mul_of_nonneg_left hsm (by linarith : 0 ≤ 1+K)
    refine h.trans (le_of_eq ?_)
    field_simp
  have al (z : ℝ) (hz : 0 ≤ z) : z/l ≤ 2*z := by
    rw [div_le_iff₀ l0]
    have := mul_le_mul_of_nonneg_left hl' (by linarith : 0 ≤ 2*z)
    linarith
  have abl : |a/l| = |a|/l := by rw [abs_div,abs_of_pos l0]
  obtain ⟨b₁,b₂⟩ := main (S := S) (T := T) (r := r) (M := M) (a := a) (P := 2*P) hc hc1 ht hl ho hv hs hT hd hr1 hM
    (by linarith) (by
      change |a/l| ≤ _
      rw [abl]
      linarith [al |a| (abs_nonneg a)]) (by
      change |a/l| *M ≤ _
      rw [abl,div_mul_eq_mul_div]
      linarith [al _ aM0]) (by linarith) hu hnu (fun x hx => (jac x hx).1) (fun x hx => (jac x hx).2.1)
  have val (x : Plane) (hx : x ∈ T) : |(a • u) x| ≤ |a| *M := by
    have h := (closed_jet_bound ho hu (show 0 ≤ 2 by decide) (hT hx) (jac x hx).1.1).trans hnu
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg a)
  have smooth (x : Plane) (hx : x ∈ T) : ContDiffAt ℝ 2 (a • u) x := (jac x hx).1.1.const_smul a
  have flat (x : Plane) (hx : x ∈ T) : 3+2*|(a • u) x| < ‖annulusPosition c x.1 x.2‖ := by
    have := val x hx
    linarith [(jac x hx).2.2.2]
  have src (x : Plane) (hx : x ∈ T) : auxSource c (a • u) x.1 x.2 (l*r) =
      l⁻¹*(l^3*(r^2*euclideanTrace c (a • u) x)) := by
    rw [SharpMiddle.flat_at_scale hc hc1 (smooth x hx).continuousAt (flat x hx)]
    field_simp
  let D := (4*B+1)*P*a^2*M^3
  have D0 : l⁻¹*(B*a^2*M^3*(2*P)) ≤ D := by
    have h := al (B*a^2*M^3*(2*P)) (by positivity)
    rw [div_eq_inv_mul] at h
    have : 0 ≤ P*a^2*M^3 := by positivity
    simp only [D]
    linarith
  -- the coordinates of the annulus and its normal
  have Lip (x : Plane) (hx : x ∈ closure S) (y : Plane) (hy : y ∈ closure S) :
      ‖endPhase c t x-endPhase c t y‖ ≤ K*‖x-y‖ := by
    obtain ⟨hm,hb⟩ := phase c t θ hc hc1 ht hl
    have sm : ContDiff ℝ ∞ (endPhase c t) :=
      ((normalPhase_contDiff c).fst.const_smul _).prodMk (normalPhase_contDiff c).snd
    exact closure_lipschitz isOpen_ball (convex_ball (t,θ) 1)
      (fun z _ => (sm.differentiable (by simp)) z)
      (fun z hz => by
        have h := (scaled_jet_le_scaledHolderNorm isOpen_ball hm (le_refl 1) hz).trans hb
        rwa [norm_iteratedFDeriv_one,one_pow,one_mul] at h)
      (closure_mono hs hx) (closure_mono hs hy) sm.continuous.continuousAt sm.continuous.continuousAt
  have fl (x : Plane) (hx : x ∈ T) (y : Plane) (hy : y ∈ T) :
      ‖(a • u) x • annulusNormal x.1 x.2-(a • u) y • annulusNormal y.1 y.2‖ ≤ 1/200*‖x-y‖ := by
    have h₁ : ‖u x-u y‖ ≤ M/r*‖x-y‖ := closure_lipschitz ho hv
      (fun z hz => (hu.2.2.2.1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => by
        have h := (scaled_jet_le_scaledHolderNorm ho hu (show 1 ≤ 2 by norm_num) hz).trans hnu
        rw [norm_iteratedFDeriv_one,pow_one] at h
        rwa [le_div_iff₀ hr,mul_comm]) (hT hx) (hT hy) (jac x hx).1.1.continuousAt (jac y hy).1.1.continuousAt
    have h₂ : ‖annulusNormal x.1 x.2-annulusNormal y.1 y.2‖ ≤ K*‖x-y‖ :=
      (norm_snd_le (endPhase c t x-endPhase c t y)).trans (Lip x (hT hx) y (hT hy))
    have n1 : ‖annulusNormal x.1 x.2‖ = 1 := by
      have h := annulusNormal_unit x.1 x.2
      rw [real_inner_self_eq_norm_sq] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    have e : (a • u) x • annulusNormal x.1 x.2-(a • u) y • annulusNormal y.1 y.2 =
        (a*(u x-u y)) • annulusNormal x.1 x.2+(a • u) y • (annulusNormal x.1 x.2-annulusNormal y.1 y.2) := by
      simp only [Pi.smul_apply,smul_eq_mul]
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,n1,mul_one,norm_mul,Real.norm_eq_abs a,Real.norm_eq_abs ((a • u) y)]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg a)
    have h₄ := mul_le_mul (val y hy) h₂ (norm_nonneg _) aM0
    have h₅ : |a| *M/r+|a| *M*K ≤ 1/200 := by
      have : |a| *M ≤ |a| *M/r := by rw [le_div_iff₀ hr]; exact mul_le_of_le_one_right aM0 hr1
      have h₆ := mul_le_mul_of_nonneg_right this hK
      have h₇ : (1+K)*(|a| *M)/r ≤ 1/200 := by rw [div_le_iff₀ hr]; exact q₂
      linarith [show (1+K)*(|a| *M)/r = |a| *M/r+|a| *M/r*K by ring]
    calc _ ≤ |a| *(M/r*‖x-y‖)+|a| *M*(K*‖x-y‖) := add_le_add h₃ h₄
      _ = (|a| *M/r+|a| *M*K)*‖x-y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)
  refine ⟨fun x hx => ?_,fun x hx y hy => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · obtain ⟨g₁,g₂,_⟩ := relative_flat_source (smooth x hx).continuousAt (flat x hx)
    refine ⟨fun q => (g₁ q).trans (by rw [g₂.eq_of_nhds]),flat_orientation hc hc1 (smooth x hx) ?_ g₂⟩
    rw [abs_mul]
    have h₁ := val x hx
    have h₂ := curvature_le_two hc hc1 (jac x hx).1.2.1
    exact (mul_le_mul (h₁.trans (q₁.trans (by linarith : _ ≤ (1/200:ℝ)))) h₂ (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  · have s (z : Plane) (hz : z ∈ T) : auxSheet c (a • u) z =
        annulusPosition c z.1 z.2+(a • u) z • annulusNormal z.1 z.2 :=
      (relative_flat_source (smooth z hz).continuousAt (flat z hz)).2.1.eq_of_nhds
    have near (z : Plane) (hz : z ∈ T) : dist z (t,θ) ≤ 1 :=
      closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall (hT hz)
    have dxy : dist x y ≤ 2 := by linarith [dist_triangle_right x y (t,θ),near x hx,near y hy]
    have h₁ : l/9*dist x y ≤ _ := annulus_chord_far hc hc1 (jac x hx).2.2.1 (jac y hy).2.2.1
      (jac x hx).1.2.2.1 (jac y hy).1.2.2.1 dxy
    have h₂ : ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖ ≤ l*(K*‖x-y‖) := by
      have h := (norm_fst_le (endPhase c t x-endPhase c t y)).trans (Lip x (hT hx) y (hT hy))
      change ‖l⁻¹ • annulusPosition c x.1 x.2-l⁻¹ • annulusPosition c y.1 y.2‖ ≤ _ at h
      rwa [← smul_sub,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos l0,inv_mul_le_iff₀ l0] at h
    have h₃ := fl x hx y hy
    rw [s x hx,s y hy,add_sub_add_comm]
    have tri := norm_sub_le_norm_add (annulusPosition c x.1 x.2-annulusPosition c y.1 y.2)
      ((a • u) x • annulusNormal x.1 x.2-(a • u) y • annulusNormal y.1 y.2)
    have tri' := norm_add_le (annulusPosition c x.1 x.2-annulusPosition c y.1 y.2)
      ((a • u) x • annulusNormal x.1 x.2-(a • u) y • annulusNormal y.1 y.2)
    have h₄ := mul_le_mul_of_nonneg_right hl' (dist_nonneg (x := x) (y := y))
    rw [← dist_eq_norm x y] at h₂ h₃
    change l/(K+10)*dist x y ≤ _ ∧ _ ≤ (K+10)*l*dist x y
    have h₅ : l/(K+10)*dist x y ≤ l/10*dist x y :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left l0.le (by norm_num) (by linarith)) dist_nonneg
    have h₆ : 0 ≤ l*dist x y := mul_nonneg l0.le dist_nonneg
    constructor <;> linarith
  · change |auxSource c (a • u) x.1 x.2 (l*r)| ≤ D
    rw [src x hx,abs_mul,abs_of_pos (inv_pos.mpr l0)]
    exact (mul_le_mul_of_nonneg_left (b₁ x hx) (inv_pos.mpr l0).le).trans D0
  · change |auxSource c (a • u) x.1 x.2 (l*r)-auxSource c (a • u) y.1 y.2 (l*r)| ≤ D*(dist x y/r)^α
    have pr : 0 < r^α := Real.rpow_pos_of_pos hr α
    rw [src x hx,src y hy,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr l0),Real.div_rpow dist_nonneg hr.le,
      ← mul_div_assoc,le_div_iff₀ pr]
    have h₁ := mul_le_mul_of_nonneg_left (b₂ x hx y hy) (inv_pos.mpr l0).le
    have h₂ := mul_le_mul_of_nonneg_right D0 (by positivity : 0 ≤ dist x y^α)
    change l⁻¹*(r^α*|l^3*(r^2*euclideanTrace c (a • u) x)-l^3*(r^2*euclideanTrace c (a • u) y)|) ≤
      l⁻¹*(B*a^2*M^3*(2*P)*dist x y^α) at h₁
    linarith

end SteklovLean.Realization.Finite.StackOuter
