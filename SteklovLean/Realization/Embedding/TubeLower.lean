module

public import SteklovLean.Realization.Embedding.NormalTube
public import SteklovLean.Realization.Embedding.SheetNear
public import SteklovLean.Realization.Finite.ArticleFullSheetProjection

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! A quantitative form of the tube around the base annulus. Two points of the tube, over base points `x`, `y` and
with heights `v`, `w`, that are close relative to `λ(x)` satisfy `λ |x-y| ≤ 26 ‖X-Y‖` and `|v-w| ≤ 4 ‖X-Y‖`, after a change of the
angle of `y` by a period. The ends are included. -/
noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter

private abbrev Plane := ℝ × ℝ

theorem normal_norm (t θ : ℝ) : ‖annulusNormal t θ‖ = 1 := by
  have h := annulusNormal_unit t θ
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The base annulus lies quadratically close to its tangent planes. -/
theorem base_normal_part {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {t t' θ θ' r : ℝ} (ht : |t'-t| ≤ r) (hθ : |θ'-θ| ≤ r)
    (hr : r ≤ 1) : |⟪annulusPosition c t' θ'-annulusPosition c t θ,annulusNormal t θ⟫| ≤ 3*neckScale c*r^2 := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans ht
  have C0 := Real.cosh_pos t
  have hn := neckScale_pos hc hc1
  let δ := t'-t
  let Δ := θ'-θ
  let T := Real.tanh t
  have e : ⟪annulusPosition c t' θ'-annulusPosition c t θ,annulusNormal t θ⟫ =
      neckScale c*((1-Real.cos Δ)-Real.cos Δ*(Real.cosh δ-1)-T*Real.cos Δ*(Real.sinh δ-δ)+T*δ*(1-Real.cos Δ)) := by
    have h₁ : Real.cosh t' = Real.cosh t*Real.cosh δ+Real.sinh t*Real.sinh δ := by
      rw [← Real.cosh_add]; congr 1; change t' = t+(t'-t); ring
    have h₂ : Real.cos Δ = Real.cos θ'*Real.cos θ+Real.sin θ'*Real.sin θ := Real.cos_sub _ _
    have h₃ := Real.sin_sq_add_cos_sq θ
    have h₄ : ⟪annulusPosition c t' θ'-annulusPosition c t θ,annulusNormal t θ⟫ =
        neckScale c*(-(Real.cosh t'/Real.cosh t)*(Real.cos θ'*Real.cos θ+Real.sin θ'*Real.sin θ)+
          (Real.sin θ^2+Real.cos θ^2)+Real.tanh t*(t'-t)) := by
      rw [PiLp.inner_apply,Fin.sum_univ_three]
      simp [annulusPosition,annulusCoordinates,annulusNormal,annulusRadius,annulusHeight]
      field_simp
      linear_combination Real.cosh t*h₃
    rw [h₄,← h₂,h₃,h₁]
    unfold T
    rw [Real.tanh_eq_sinh_div_cosh]
    change _ = neckScale c*((1-Real.cos Δ)-Real.cos Δ*(Real.cosh δ-1)-Real.sinh t/Real.cosh t*Real.cos Δ*(Real.sinh δ-δ)+
      Real.sinh t/Real.cosh t*δ*(1-Real.cos Δ))
    rw [show t'-t = δ from rfl]
    field_simp
    ring
  have d1 : |δ| ≤ 1 := ht.trans hr
  have hT : |T| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have δ2 : δ^2 ≤ r^2 := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  have Δ2 : Δ^2 ≤ r^2 := sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2
  have p₁ := abs_le.mp (Real.abs_exp_sub_one_sub_id_le d1)
  have p₂ := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (show |-δ| ≤ 1 by rwa [abs_neg]))
  rw [neg_sq] at p₂
  have ch : |Real.cosh δ-1| ≤ r^2 := by rw [Real.cosh_eq,abs_le]; constructor <;> linarith
  have sh : |Real.sinh δ-δ| ≤ r^2 := by rw [Real.sinh_eq,abs_le]; constructor <;> linarith
  have co : |1-Real.cos Δ| ≤ r^2/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := Δ)]
  have cc := Real.abs_cos_le_one Δ
  have q₁ : |Real.cos Δ*(Real.cosh δ-1)| ≤ r^2 := by
    rw [abs_mul]; exact (mul_le_mul cc ch (abs_nonneg _) one_pos.le).trans_eq (one_mul _)
  have q₂ : |T*Real.cos Δ*(Real.sinh δ-δ)| ≤ r^2 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul ((mul_le_mul hT cc (abs_nonneg _) one_pos.le).trans_eq (one_mul _)) sh (abs_nonneg _) one_pos.le).trans_eq (one_mul _)
  have q₃ : |T*δ*(1-Real.cos Δ)| ≤ r^2/2 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul ((mul_le_mul hT d1 (abs_nonneg _) one_pos.le).trans_eq (one_mul _)) co (abs_nonneg _) one_pos.le).trans_eq (one_mul _)
  rw [e,abs_mul,abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ 3*r^2) hn.le).trans_eq (by ring)
  rw [abs_le] at co q₁ q₂ q₃ ⊢
  constructor <;> linarith [co.1,co.2,q₁.1,q₁.2,q₂.1,q₂.2,q₃.1,q₃.2]

/-- **Lower bound for distances in the tube around the base.** -/
theorem tube_lower : ∃ η : ℝ, 0 < η ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 → ∀ {x y : Plane} {v w : ℝ},
    Real.artanh c ≤ x.1 → Real.artanh c ≤ y.1 → |v| ≤ η*annulusRadius c x.1 → |w| ≤ η*annulusRadius c y.1 →
    ‖endpoint (normalPhase c x,v)-endpoint (normalPhase c y,w)‖ ≤ η*annulusRadius c x.1 →
    ‖annulusPosition c x.1 x.2-annulusPosition c y.1 y.2‖ ≤
        5*‖endpoint (normalPhase c x,v)-endpoint (normalPhase c y,w)‖ ∧
    ∃ θ : ℝ, (θ : Real.Angle) = (y.2 : Real.Angle) ∧ dist x (y.1,θ) ≤ 1 ∧
      annulusRadius c x.1*dist x (y.1,θ) ≤ 26*‖endpoint (normalPhase c x,v)-endpoint (normalPhase c y,w)‖ ∧
      |v-w| ≤ 4*‖endpoint (normalPhase c x,v)-endpoint (normalPhase c y,w)‖ := by
  obtain ⟨η₁,B,hη₁,hB,shift⟩ := sheet_shift
  obtain ⟨δ,K,hδ,hK,rem⟩ := expRemainder_lipschitz
  let η := min (min η₁ (δ/48)) (1/(8192*B*(1+K)))
  have B0 : 0 < B := by linarith
  have hη : 0 < η := by unfold η; positivity
  have η1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have η2 : 48*η ≤ δ := by
    have : η ≤ δ/48 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have η3 : η*(8192*B*(1+K)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ηB : η*B ≤ 1/8192 := by
    have : 0 ≤ η*B*K := by positivity
    linarith
  have ηK : η*(1+K) ≤ 1/8192 := by
    have : 1*(η*(1+K)) ≤ B*(η*(1+K)) := mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  have η4 : η ≤ 1/8192 := by
    have : 0 ≤ η*K := by positivity
    linarith
  refine ⟨η,hη,?_⟩
  intro c hc hc1 x y v w hx hy hv hw near
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  set R := annulusRadius c x.1
  set R' := annulusRadius c y.1
  have hR : 0 < R := annulusRadius_pos c0 c1 _
  have hR' : 0 < R' := annulusRadius_pos c0 c1 _
  have R2 : 1/2 ≤ R := hc.trans (annulusRadius_ge_boundary_radius c0 c1 hx)
  let P := annulusPosition c x.1 x.2
  let Q := annulusPosition c y.1 y.2
  set X := endpoint (normalPhase c x,v)
  set Y := endpoint (normalPhase c y,w)
  let D := ‖P-Q‖
  have hD : 0 ≤ D := norm_nonneg _
  have s₁ : ‖X-P‖ ≤ B*|v| := shift hc hc1 (f := fun _ => v) hx (hv.trans (mul_le_mul_of_nonneg_right η1 hR.le))
  have s₂ : ‖Y-Q‖ ≤ B*|w| := shift hc hc1 (f := fun _ => w) hy (hw.trans (mul_le_mul_of_nonneg_right η1 hR'.le))
  have rr : |R-R'| ≤ D := radius_sub_le hc hc1 x y
  have rr' := abs_le.mp rr
  have tri : D ≤ ‖X-P‖+‖X-Y‖+‖Y-Q‖ := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub P X Q
    have h₂ := norm_sub_le_norm_sub_add_norm_sub X Y Q
    rw [norm_sub_rev P X] at h₁
    change D ≤ _ at h₁
    linarith
  have D6 : D ≤ 8*(η*B)*R := by
    have q₁ : B*|v| ≤ η*B*R := by
      calc B*|v| ≤ B*(η*R) := mul_le_mul_of_nonneg_left hv B0.le
        _ = _ := by ring
    have q₂ : B*|w| ≤ η*B*(R+D) := by
      calc B*|w| ≤ B*(η*(R+D)) := mul_le_mul_of_nonneg_left
            (hw.trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)) B0.le
        _ = _ := by ring
    have q₃ : η*B*D ≤ 1/8192*D := mul_le_mul_of_nonneg_right ηB hD
    have q₄ : η*R ≤ η*B*R := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hη.le hB) hR.le
    have q₅ : 0 ≤ η*B*R := by positivity
    linarith
  have DR : D ≤ 1/512*R := D6.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  obtain ⟨θ,hθ,dist₁⟩ := base_near hc hc1 (ε := D/R) (by rw [div_le_iff₀ hR]; linarith) (a0.trans hx) (a0.trans hy)
    (by rw [div_mul_cancel₀ _ hR.ne'])
  let r := dist x ((y.1,θ) : Plane)
  have r0 : 0 ≤ r := dist_nonneg
  have rR : R*r ≤ 6*D := by
    have := mul_le_mul_of_nonneg_left dist₁ hR.le
    calc R*r ≤ R*(6*(D/R)) := this
      _ = 6*D := by field_simp
  have r1 : r ≤ 6/512 := by
    have : r ≤ 6*(D/R) := dist₁
    have h : D/R ≤ 1/512 := (div_le_iff₀ hR).mpr DR
    linarith
  have e₁ : Real.cos θ = Real.cos y.2 := by rw [← Real.Angle.cos_coe,hθ,Real.Angle.cos_coe]
  have e₂ : Real.sin θ = Real.sin y.2 := by rw [← Real.Angle.sin_coe,hθ,Real.Angle.sin_coe]
  have eQ : annulusPosition c y.1 θ = Q := by
    unfold Q annulusPosition annulusCoordinates; rw [e₁,e₂]
  have eM : annulusNormal y.1 θ = annulusNormal y.1 y.2 := by unfold annulusNormal; rw [e₁,e₂]
  let N := annulusNormal x.1 x.2
  let M := annulusNormal y.1 y.2
  have hN : ‖N‖ = 1 := normal_norm _ _
  have hM : ‖M‖ = 1 := normal_norm _ _
  have d₁ : |y.1-x.1| ≤ r := by
    rw [← Real.dist_eq,dist_comm]; exact le_max_left _ _
  have d₂ : |θ-x.2| ≤ r := by
    rw [← Real.dist_eq,dist_comm]; exact le_max_right _ _
  have NM : ‖N-M‖ ≤ 2*r := by
    have h := fullNormal_lip c0 c1 x.1 y.1 x.2 θ
    rw [eM,abs_sub_comm x.1,abs_sub_comm x.2] at h
    exact h.trans (by linarith)
  let g := |v-w|
  have g0 : 0 ≤ g := abs_nonneg _
  have nr : neckScale c ≤ R := le_mul_of_one_le_right (neckScale_pos c0 c1).le (Real.one_le_cosh _)
  have inn : |⟪P-Q,N⟫| ≤ 1/2*D := by
    have h := base_normal_part c0 c1 d₁ d₂ (by linarith)
    rw [eQ] at h
    rw [← neg_sub Q P,inner_neg_left,abs_neg]
    refine h.trans ?_
    have h₁ : neckScale c*r ≤ 6*D := (mul_le_mul_of_nonneg_right nr r0).trans rR
    have h₂ := mul_le_mul h₁ r1 r0 (by positivity)
    calc 3*neckScale c*r^2 = 3*(neckScale c*r*r) := by ring
      _ ≤ 3*(6*D*(6/512)) := by linarith
      _ ≤ _ := by linarith
  have main : (D+g)/2 ≤ ‖(P-Q)+(v-w) • N‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_add_sq_real,norm_smul,hN,mul_one,Real.norm_eq_abs,real_inner_smul_right]
    change _ ≤ D^2+2*((v-w)*⟪P-Q,N⟫)+g^2
    have h : |(v-w)*⟪P-Q,N⟫| ≤ g*(1/2*D) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left inn g0
    linarith [(abs_le.mp h).1,sq_nonneg (D-g)]
  have wR : |w| ≤ 2*η*R := by
    calc |w| ≤ η*R' := hw
      _ ≤ η*(2*R) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = _ := by ring
  have t₁ : ‖w • (N-M)‖ ≤ 1/64*D := by
    rw [norm_smul,Real.norm_eq_abs]
    have h := mul_le_mul wR NM (norm_nonneg _) (by positivity)
    calc _ ≤ 2*η*R*(2*r) := h
      _ = 4*η*(R*r) := by ring
      _ ≤ 4*(1/8192)*(6*D) := mul_le_mul (by linarith) rR (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  have t₂ : ‖expRemainder ((P,N),v)-expRemainder ((Q,M),w)‖ ≤ 1/4*(D+g) := by
    rcases le_total R 24 with h | h
    · have rD : r ≤ 12*D := by
        have := mul_le_mul_of_nonneg_right R2 r0
        linarith
      have h' := rem P Q N M v w (48*η) (annulusPosition_norm_ge_one_of_boundary c0 c1 hx)
        (annulusPosition_norm_ge_one_of_boundary c0 c1 hy) hN hM (by change D ≤ _; linarith) η2
        (hv.trans (by have := mul_le_mul_of_nonneg_left h hη.le; linarith))
        (wR.trans (by have := mul_le_mul_of_nonneg_left h hη.le; linarith))
      refine h'.trans ?_
      change K*(48*η)*(D+‖N-M‖+g) ≤ _
      have h₁ : K*(48*η) ≤ 48/8192 := by linarith
      have h₂ : D+‖N-M‖+g ≤ 25*(D+g) := by linarith
      calc _ ≤ 48/8192*(25*(D+g)) := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
        _ ≤ _ := by linarith
    · have f₁ : expRemainder ((P,N),v) = 0 := by
        have hp : R ≤ ‖P‖ := radius_le_position _ _
        have hv' : |v| ≤ 1/8192*R := hv.trans (mul_le_mul_of_nonneg_right η4 hR.le)
        unfold expRemainder
        rw [(relative_flat (by rw [hN,mul_one]; linarith)).1]
        simp
      have f₂ : expRemainder ((Q,M),w) = 0 := by
        have hp : R' ≤ ‖Q‖ := radius_le_position _ _
        have hw' : |w| ≤ 1/8192*R' := hw.trans (mul_le_mul_of_nonneg_right η4 hR'.le)
        unfold expRemainder
        rw [(relative_flat (by rw [hM,mul_one]; linarith)).1]
        simp
      rw [f₁,f₂,sub_zero,norm_zero]
      positivity
  have dec : (P-Q)+(v-w) • N = (X-Y)-(w • (N-M)+(expRemainder ((P,N),v)-expRemainder ((Q,M),w))) := by
    change _ = (endpoint ((P,N),v)-endpoint ((Q,M),w))-(w • (N-M)+
      ((endpoint ((P,N),v)-P-v • N)-(endpoint ((Q,M),w)-Q-w • M)))
    rw [sub_smul,smul_sub]
    abel
  have fin : (D+g)/2 ≤ ‖X-Y‖+(1/64*D+1/4*(D+g)) := by
    refine main.trans ?_
    rw [dec]
    exact (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add t₁ t₂)) _)
  refine ⟨by change D ≤ _; linarith,θ,hθ,by change r ≤ 1; linarith,?_,?_⟩
  · change R*r ≤ _
    linarith
  · change g ≤ _
    linarith

end SteklovLean.Realization.Embedding
