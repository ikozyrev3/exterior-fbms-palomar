module

public import SteklovLean.Realization.Embedding.BridgeTube

@[expose] public section

/-! Points of one bridge that are close in space are close in the parameters. The displacement
`O(r²)` from the catenoid is comparable with the waist `a` on the tails, where `r² = O(a)`. There
the two sheets are told apart by the height `aσ`, and on one sheet the radius fixes `σ`. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeCurvature

theorem cat_dist_sq (x y : ℝ × ℝ) : ‖cat x.1 x.2-cat y.1 y.2‖^2 =
    (Real.cosh x.1-Real.cosh y.1)^2+
      4*Real.cosh x.1*Real.cosh y.1*Real.sin ((x.2-y.2)/2)^2+(x.1-y.1)^2 := by
  have v : cat x.1 x.2-cat y.1 y.2 = vec (Real.cosh x.1*Real.cos x.2-Real.cosh y.1*Real.cos y.2)
      (Real.cosh x.1*Real.sin x.2-Real.cosh y.1*Real.sin y.2) (x.1-y.1) := by
    unfold cat vec
    module
  have s : 4*Real.sin ((x.2-y.2)/2)^2 =
      2-2*(Real.cos x.2*Real.cos y.2+Real.sin x.2*Real.sin y.2) := by
    rw [← Real.cos_sub,Real.sin_sq_eq_half_sub,show 2*((x.2-y.2)/2) = x.2-y.2 by ring]
    ring
  rw [v,← real_inner_self_eq_norm_sq,vec_inner]
  linear_combination Real.cosh x.1^2*Real.cos_sq_add_sin_sq x.2+
    Real.cosh y.1^2*Real.cos_sq_add_sin_sq y.2-Real.cosh x.1*Real.cosh y.1*s

/-- Comparison of `σ` and `cosh σ` away from the waist. -/
theorem cosh_gap {s t : ℝ} (hs : 1 ≤ s) (h : s ≤ t) :
    (t-s)*Real.cosh s ≤ 2*(Real.cosh t-Real.cosh s) := by
  have h₁ : Real.cosh s ≤ 2*Real.sinh s := by
    have e₁ := Real.exp_one_gt_d9
    have e₂ := Real.exp_le_exp.mpr hs
    have e₃ : Real.exp (-s)*Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have e₄ : Real.exp (-s) ≤ 1/2 := by nlinarith [Real.exp_pos (-s)]
    rw [Real.cosh_eq,Real.sinh_eq]
    linarith
  have d : 0 ≤ t-s := sub_nonneg.mpr h
  have h₂ : Real.cosh t = Real.cosh s*Real.cosh (t-s)+Real.sinh s*Real.sinh (t-s) := by
    rw [← Real.cosh_add]; congr 1; ring
  have h₃ := Real.self_le_sinh_iff.mpr d
  have h₄ := Real.one_le_cosh (t-s)
  have h₅ := Real.cosh_pos s
  have h₆ : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr (by linarith)
  have i₁ : (t-s)*Real.cosh s ≤ (t-s)*(2*Real.sinh s) := by gcongr
  have i₂ : Real.sinh s*(t-s) ≤ Real.sinh s*Real.sinh (t-s) := by gcongr
  nlinarith

/-- **Near points of a displaced catenoid have near parameters.** -/
theorem catenoid_near {θ N W : ℝ} (hθ : 0 < θ) (hN : 1 ≤ N) (hW : 0 < W) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ a : ℝ, 0 < a → ∀ (x y : ℝ × ℝ) (e f : ExteriorAmbient),
      ‖e‖ ≤ N*(a*Real.cosh x.1)^2 → ‖f‖ ≤ N*(a*Real.cosh y.1)^2 →
      a*Real.cosh x.1 ≤ δ → a*Real.cosh y.1 ≤ δ →
      (a*Real.cosh x.1)^2 ≤ W*a → (a*Real.cosh y.1)^2 ≤ W*a →
      ‖(a • cat x.1 x.2+e)-(a • cat y.1 y.2+f)‖ ≤ c*a →
      ∃ n : ℤ, |x.1-y.1| < θ ∧ |x.2-y.2-n*(2*Real.pi)| < θ := by
  let m := min θ 1/32
  let Z := 1+2*N*W
  let T := Real.cosh (Z+1)
  have m0 : 0 < m := by unfold m; positivity
  have mθ : 32*m ≤ θ := by unfold m; linarith [min_le_left θ 1]
  have m1 : 32*m ≤ 1 := by unfold m; linarith [min_le_right θ 1]
  have N0 : 0 < N := by linarith
  have Z1 : 1 ≤ Z := by unfold Z; nlinarith [mul_pos N0 hW]
  have T1 : 1 ≤ T := Real.one_le_cosh _
  refine ⟨m/(N*T),m,by positivity,m0,?_⟩
  intro a ha x y e f he hf hx hy hxW hyW near
  let H := Real.cosh x.1
  let G := Real.cosh y.1
  let D := ‖cat x.1 x.2-cat y.1 y.2‖
  have H1 : 1 ≤ H := Real.one_le_cosh _
  have G1 : 1 ≤ G := Real.one_le_cosh _
  have D0 : 0 ≤ D := norm_nonneg _
  change ‖e‖ ≤ N*(a*H)^2 at he
  change ‖f‖ ≤ N*(a*G)^2 at hf
  change a*H ≤ _ at hx
  change a*G ≤ _ at hy
  change (a*H)^2 ≤ _ at hxW
  change (a*G)^2 ≤ _ at hyW
  have main : a*D ≤ m*a+N*(a*H)^2+N*(a*G)^2 := by
    have eq : a • (cat x.1 x.2-cat y.1 y.2) =
        ((a • cat x.1 x.2+e)-(a • cat y.1 y.2+f))-e+f := by module
    have h := norm_add_le (((a • cat x.1 x.2+e)-(a • cat y.1 y.2+f))-e) f
    have h' := norm_sub_le ((a • cat x.1 x.2+e)-(a • cat y.1 y.2+f)) e
    rw [← eq,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h
    linarith
  have dZ : D ≤ Z := by
    refine le_of_mul_le_mul_left (main.trans ?_) ha
    have i₁ := mul_le_mul_of_nonneg_left hxW N0.le
    have i₂ := mul_le_mul_of_nonneg_left hyW N0.le
    unfold Z
    nlinarith
  have dT : D ≤ m+m/T*(H+G) := by
    refine le_of_mul_le_mul_left (main.trans ?_) ha
    have i (h : ℝ) (h1 : 1 ≤ h) (hh : a*h ≤ m/(N*T)) : N*(a*h)^2 ≤ a*(m/T*h) := by
      calc N*(a*h)^2 = N*(a*h)*(a*h) := by ring
        _ ≤ N*(a*h)*(m/(N*T)) := by gcongr
        _ = a*(m/T*h) := by field_simp
    linarith [i H H1 hx,i G G1 hy]
  have dμ : D ≤ 2*m*(H+G) := by
    have : m/T ≤ m := div_le_self m0.le T1
    have : m/T*(H+G) ≤ m*(H+G) := by gcongr
    nlinarith
  have sq : D^2 = (H-G)^2+4*H*G*Real.sin ((x.2-y.2)/2)^2+(x.1-y.1)^2 := cat_dist_sq x y
  have pos : 0 ≤ 4*H*G*Real.sin ((x.2-y.2)/2)^2 := by positivity
  have hHG : |H-G| ≤ D := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x.1-y.1)]) D0
  have hσ : |x.1-y.1| ≤ D := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (H-G)]) D0
  obtain ⟨u₁,u₂⟩ := abs_le.mp (hHG.trans dμ)
  have H3 : H ≤ 3*G := by nlinarith
  have G3 : G ≤ 3*H := by nlinarith
  -- the parameter along the neck
  have along : |x.1-y.1| < θ := by
    by_cases small : H ≤ T ∧ G ≤ T
    · refine (hσ.trans dT).trans_lt ?_
      have : m/T*(H+G) ≤ m/T*(2*T) := by gcongr; linarith [small.1,small.2]
      have e₁ : m/T*(2*T) = 2*m := by field_simp
      linarith
    · have big : Z+1 < |x.1| ∨ Z+1 < |y.1| := by
        by_contra hh
        rw [not_or,not_lt,not_lt] at hh
        refine small ⟨?_,?_⟩
        · exact Real.cosh_le_cosh.mpr (hh.1.trans (le_abs_self _))
        · exact Real.cosh_le_cosh.mpr (hh.2.trans (le_abs_self _))
      have hz := hσ.trans dZ
      -- both parameters lie on one side, at distance at least one from the waist
      have one (s t : ℝ) (hs : 1 ≤ s) (ht : 1 ≤ t) (h₁ : Real.cosh s = H) (h₂ : Real.cosh t = G) :
          |s-t| < θ := by
        rcases le_total s t with h|h
        · have g := cosh_gap hs h
          rw [h₁,h₂] at g
          rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
          have : (t-s)*H ≤ 16*m*H := by nlinarith
          have := le_of_mul_le_mul_right this (by linarith)
          linarith
        · have g := cosh_gap ht h
          rw [h₁,h₂] at g
          rw [abs_of_nonneg (sub_nonneg.mpr h)]
          have : (s-t)*G ≤ 16*m*G := by nlinarith
          have := le_of_mul_le_mul_right this (by linarith)
          linarith
      obtain ⟨z₁,z₂⟩ := abs_le.mp hz
      have side : (1 ≤ x.1 ∧ 1 ≤ y.1) ∨ (1 ≤ -x.1 ∧ 1 ≤ -y.1) := by
        rcases big with h|h <;> rcases lt_abs.mp h with h|h
        · left; constructor <;> linarith
        · right; constructor <;> linarith
        · left; constructor <;> linarith
        · right; constructor <;> linarith
      rcases side with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact one _ _ h₁ h₂ rfl rfl
      · have := one _ _ h₁ h₂ (Real.cosh_neg _) (Real.cosh_neg _)
        rwa [neg_sub_neg,abs_sub_comm] at this
  -- the angle
  let ψ := x.2-y.2
  let n := round (ψ/(2*Real.pi))
  have hp := Real.pi_pos
  refine ⟨n,along,?_⟩
  change |ψ-n*(2*Real.pi)| < θ
  let v := ψ-n*(2*Real.pi)
  have hv : |v| ≤ Real.pi := by
    have h := abs_sub_round (ψ/(2*Real.pi))
    have e₁ : v = (ψ/(2*Real.pi)-n)*(2*Real.pi) := by simp only [v]; field_simp
    rw [e₁,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith
  have hs : Real.sin (v/2)^2 = Real.sin (ψ/2)^2 := by
    have e₁ : v/2 = ψ/2-n*Real.pi := by simp only [v]; ring
    rw [e₁,Real.sin_sub_int_mul_pi,mul_pow]
    rcases Int.even_or_odd n with h|h
    · rw [h.neg_one_zpow]; ring
    · rw [h.neg_one_zpow]; ring
  have bound : Real.sin (v/2)^2 ≤ (4*m)^2 := by
    rw [hs]
    have h₁ : 4*H*G*Real.sin (ψ/2)^2 ≤ (2*m*(H+G))^2 := by
      have := pow_le_pow_left₀ D0 dμ 2
      nlinarith [sq_nonneg (H-G),sq_nonneg (x.1-y.1)]
    have h₂ : (H+G)^2 ≤ 16*(H*G) := by nlinarith
    have h₃ : (2*m*(H+G))^2 ≤ (4*H*G)*(4*m)^2 := by
      calc (2*m*(H+G))^2 = 4*m^2*(H+G)^2 := by ring
        _ ≤ 4*m^2*(16*(H*G)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left (h₁.trans h₃) (by positivity)
  have hsin : |Real.sin (v/2)| ≤ 4*m := abs_le_of_sq_le_sq bound (by positivity)
  have hj := Real.mul_abs_le_abs_sin (x := v/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hj
  have h₄ : |v| ≤ 4*m*Real.pi := by
    have e₁ : 2/Real.pi*(|v|/2) = |v|/Real.pi := by field_simp
    rw [e₁] at hj
    exact (div_le_iff₀ hp).mp (hj.trans hsin)
  change |v| < θ
  nlinarith [Real.pi_lt_four]

/-- A full bridge is periodic in the angle. -/
theorem forcedBridge_periodic (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ × ℝ → ℝ) (n : ℤ) (x : ℝ × ℝ) :
    forcedBridge false χ a k b c B (x+(0,n*(2*Real.pi))) = forcedBridge false χ a k b c B x := by
  have h : ((x.2+n*(2*Real.pi) : ℝ) : Real.Angle) = (x.2 : Real.Angle) := by
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨n,by ring⟩
  have h₁ := Real.cos_add_int_mul_two_pi x.2 n
  have h₂ := Real.sin_add_int_mul_two_pi x.2 n
  simp only [forcedBridge,rawPoint,forceVector,forceHeight,forceAngle,Prod.fst_add,Prod.snd_add,
    add_zero,h,h₁,h₂,Bool.false_eq_true,ite_false]

/-- **The tube condition on a whole bridge**, forced core and tails together. Two points of the
bridge at distance at most `c a` satisfy it with `κ = C/a`, and they agree only if the
parameters agree (modulo `2π` for a full bridge). -/
theorem bridge_tube {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hsup : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {K U W : ℝ} (hK : 0 < K) (hU : 0 < U)
    (hW : 0 < W) :
    ∃ δ c₀ C : ℝ, 0 < δ ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ (half : Bool) {B : ℝ × ℝ → ℝ} {R k t a b c : ℝ},
      MiddleJet B R K k t → |k| ≤ K → |t| ≤ K → 0 < a → |b|+|c| ≤ U*a →
      let Y := forcedBridge half χ a k b c B
      let good := fun x : ℝ × ℝ => |x.2| ≤ (if half then Real.pi/2 else Real.pi) ∧
        a*Real.cosh x.1 ≤ δ ∧ 3*(a*Real.cosh x.1) < R ∧ (a*Real.cosh x.1)^2 ≤ W*a
      ∀ x y : ℝ × ℝ, good x → good y → ‖Y x-Y y‖ ≤ c₀*a →
        tubeCondition (C/a) (Y x) (Y y) (unitCross (fderiv ℝ Y x)) (unitCross (fderiv ℝ Y y)) ∧
        ∃ n : ℤ, (half = true → n = 0) ∧ a/2*‖x-(y+(0,n*(2*Real.pi)))‖ ≤ ‖Y x-Y y‖ := by
  obtain ⟨N,δ₁,hN,hδ₁,-,shape⟩ := bridge_shape hc he hsup hm hK hU
  obtain ⟨θ,δ₂,C,hθ,hθ1,hδ₂,hC,patch⟩ := bridge_patch_tube hc he hsup hm hK hU
  obtain ⟨δ₃,c₀,hδ₃,hc₀,near⟩ := catenoid_near hθ hN hW
  refine ⟨min δ₁ (min δ₂ δ₃),c₀,C,by positivity,hc₀,hC,?_⟩
  intro half B R k t a b c hB hk ht apos hbc Y good x y hx hy hxy
  have four {z : ℝ × ℝ} (hz : good z) : |z.2| ≤ 4 := by
    refine hz.1.trans ?_
    split_ifs <;> linarith [Real.pi_lt_four,Real.pi_pos]
  have rep (z : ℝ × ℝ) (hz : good z) : ∃ e : ExteriorAmbient,
      ‖e‖ ≤ N*(a*Real.cosh z.1)^2 ∧ Y z = bridgeCentre half+(a • cat z.1 z.2+e) := by
    obtain ⟨w,hw,ew⟩ := shape half hB hk ht apos hbc z (four hz)
      (hz.2.1.trans (min_le_left _ _)) hz.2.2.1
    refine ⟨(a*Real.cosh z.1)^2 • w z,?_,?_⟩
    · have := (hw z (mem_ball_self one_pos)).2 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at this
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm]
      gcongr
    · rw [← add_assoc]
      exact ew z (mem_ball_self one_pos)
  obtain ⟨e,he',ex⟩ := rep x hx
  obtain ⟨f,hf,fy⟩ := rep y hy
  have small {z : ℝ × ℝ} (hz : good z) : a*Real.cosh z.1 ≤ δ₂ ∧ a*Real.cosh z.1 ≤ δ₃ :=
    ⟨hz.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hz.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨n,n₁,n₂⟩ := near a apos x y e f he' hf (small hx).2 (small hy).2 hx.2.2.2 hy.2.2.2 (by
    rw [ex,fy,add_sub_add_left_eq_sub] at hxy; exact hxy)
  let y' := y+(0,n*(2*Real.pi))
  have hn : half = true → n = 0 := by
    intro hh
    have h₁ := hx.1
    have h₂ := hy.1
    rw [ite_eq_left hh] at h₁ h₂
    have h₃ : |(n:ℝ)*(2*Real.pi)| < 2*Real.pi := by
      have : (n:ℝ)*(2*Real.pi) = x.2-y.2-(x.2-y.2-n*(2*Real.pi)) := by ring
      rw [this]
      have e₁ := abs_sub (x.2-y.2) (x.2-y.2-n*(2*Real.pi))
      have e₂ := abs_sub x.2 y.2
      linarith [Real.pi_gt_three]
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at h₃
    have h₄ : |(n:ℝ)| < 1 := by
      by_contra hh
      nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast h₄)
  have per : Y y' = Y y ∧ fderiv ℝ Y y' = fderiv ℝ Y y := by
    cases half
    · have p (z : ℝ × ℝ) : Y (z+(0,n*(2*Real.pi))) = Y z :=
        forcedBridge_periodic χ a k b c B n z
      refine ⟨p y,?_⟩
      have h := fderiv_comp_add_right (𝕜 := ℝ) (f := Y) (x := y) ((0:ℝ),n*(2*Real.pi))
      rw [show (fun z => Y (z+(0,n*(2*Real.pi)))) = Y from funext p] at h
      exact h.symm
    · have : y' = y := by
        simp only [y',hn rfl]
        ext <;> simp
      rw [this]
      exact ⟨rfl,rfl⟩
  have mem : y' ∈ ball x θ := by
    rw [mem_ball',Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    refine ⟨by simpa [y'] using n₁,?_⟩
    have : x.2-y'.2 = x.2-y.2-n*(2*Real.pi) := by simp only [y',Prod.snd_add]; ring
    rw [this]
    exact n₂
  obtain ⟨g₁,g₂⟩ := (patch half hB hk ht apos hbc x (four hx) (small hx).1 hx.2.2.1).2 x
    (mem_ball_self hθ) y' mem
  change _ ≤ ‖Y x-Y y'‖ at g₁
  change tubeCondition _ (Y x) (Y y') (unitCross (fderiv ℝ Y x)) (unitCross (fderiv ℝ Y y')) at g₂
  rw [per.1] at g₁ g₂
  rw [per.2] at g₂
  have ar : a ≤ a*Real.cosh x.1 := le_mul_of_one_le_right apos.le (Real.one_le_cosh _)
  refine ⟨g₂.mono (by gcongr),n,hn,le_trans ?_ g₁⟩
  gcongr

end SteklovLean.Realization.Embedding
