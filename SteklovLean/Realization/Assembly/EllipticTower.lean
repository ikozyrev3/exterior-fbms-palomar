module

public import SteklovLean.Realization.Assembly.EllipticStep
public import SteklovLean.Realization.Assembly.RegularityTower

@[expose] public section

/-!
# All derivatives in one direction

`a·D²w=f`, and `a`, `f` have Hölder derivatives in the direction `e` up to the order `k`. Then `D²w` has them too, in a smaller ball, with a
smaller exponent, and with bounds which depend only on the bounds of the data.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation "Coef" => ℝ × ℝ × ℝ
local notation "Form" => Plane →L[ℝ] Plane →L[ℝ] ℝ
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

theorem form_smooth : ContDiff ℝ ∞ fun p : Coef × Form => form p.1 p.2 := by
  have b (u v : Plane) : ContDiff ℝ ∞ fun p : Coef × Form => p.2 u v := (contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const
  have h₁ : ContDiff ℝ ∞ fun p : Coef × Form => p.1.1 := contDiff_fst.fst
  have h₂ : ContDiff ℝ ∞ fun p : Coef × Form => p.1.2.1 := contDiff_fst.snd.fst
  have h₃ : ContDiff ℝ ∞ fun p : Coef × Form => p.1.2.2 := contDiff_fst.snd.snd
  exact ((h₁.mul (b _ _)).add ((contDiff_const.mul h₂).mul (b _ _))).add (h₃.mul (b _ _))

/-- A smaller exponent on a set of diameter at most `2`. -/
theorem power_le {β β' t : ℝ} (h₀ : 0 < β') (h : β' ≤ β) (h1 : β ≤ 1) (t0 : 0 ≤ t) (t2 : t ≤ 2) : t^β ≤ 2*t^β' := by
  rcases eq_or_lt_of_le t0 with z | pos
  · rw [← z,Real.zero_rpow (by linarith),Real.zero_rpow h₀.ne',mul_zero]
  · have e : t^β = t^(β-β')*t^β' := by rw [← Real.rpow_add pos]; ring_nf
    rw [e]
    gcongr
    calc t^(β-β') ≤ 2^(β-β') := Real.rpow_le_rpow t0 t2 (by linarith)
      _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2

theorem holderClass_change {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β β' K R r : ℝ} {x : Plane} (h₀ : 0 < β') (h : β' ≤ β)
    (h1 : β ≤ 1) (hr : r ≤ R) (hr1 : r ≤ 1) (g : Plane → F) (hg : (holderClass β).P (ball x R) F K g) :
    (holderClass β').P (ball x r) F (2*K) g := by
  obtain ⟨K0,a,b⟩ := hg
  have s := ball_subset_ball (x := x) hr
  refine ⟨by positivity,fun y hy => (a y (s hy)).trans (by linarith),fun y hy z hz => ?_⟩
  have d : ‖y-z‖ ≤ 2 := by
    rw [mem_ball] at hy hz
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y z x]
  calc _ ≤ K*‖y-z‖^β := b y (s hy) z (s hz)
    _ ≤ K*(2*‖y-z‖^β') := by gcongr; exact power_le h₀ h h1 (norm_nonneg _) d
    _ = _ := by ring

theorem tower_change {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β β' K R r : ℝ} {e x : Plane} (h₀ : 0 < β') (h : β' ≤ β)
    (h1 : β ≤ 1) (hr : r ≤ R) (hr1 : r ≤ 1) {k : ℕ} {g : Plane → F} (hg : tower (holderClass β) e (ball x R) k K g) :
    tower (holderClass β') e (ball x r) k (2*K) g :=
  hg.change (ball_subset_ball hr) fun g => holderClass_change h₀ h h1 hr hr1 g

theorem c2Bound.change {β β' K K' R r : ℝ} {x : Plane} (h₀ : 0 < β') (h : β' ≤ β) (h1 : β ≤ 1) (hr : r ≤ R) (hr1 : r ≤ 1) (K0 : 0 ≤ K)
    (hK : 2*K ≤ K') {w : Plane → ℝ} (hw : c2Bound β K (ball x R) w) : c2Bound β' K' (ball x r) w := by
  have s := ball_subset_ball (x := x) hr
  obtain ⟨-,a,b⟩ := holderClass_change (F := Form) h₀ h h1 hr hr1 (D2 w) ⟨K0,hw.second,hw.osc⟩
  exact ⟨hw.smooth.mono s,fun y hy => (hw.value y (s hy)).trans (by linarith),fun y hy => (hw.first y (s hy)).trans (by linarith),
    fun y hy => (a y hy).trans hK,fun y hy z hz => (b y hy z hz).trans (by gcongr)⟩

/-- **All derivatives in the direction `e`.** -/
theorem linear_tower {l L : ℝ} (hl : 0 < l) (hL : 0 < L) (k : ℕ) : ∀ β K R : ℝ, 0 < β → β ≤ 1 → 0 ≤ K → 0 < R → R ≤ 1 →
    ∃ β' C r : ℝ, 0 < β' ∧ β' ≤ β ∧ K ≤ C ∧ 0 < r ∧ r ≤ R ∧ ∀ (e x : Plane) (a : Plane → Coef) (f w : Plane → ℝ), ‖e‖ = 1 →
      (∀ y ∈ ball x R, elliptic l L (a y)) → tower (holderClass β) e (ball x R) k K a →
      tower (holderClass β) e (ball x R) k K f → ContDiffOn ℝ 2 w (ball x R) → (∀ y ∈ ball x R, |w y| ≤ K) →
      (∀ y ∈ ball x R, form (a y) (D2 w y) = f y) →
      c2Bound β' C (ball x r) w ∧ tower (holderClass β') e (ball x r) k C (D2 w) := by
  have base : ∀ β K R : ℝ, 0 < β → β ≤ 1 → 0 ≤ K → 0 < R → R ≤ 1 → ∃ C, K ≤ C ∧ ∀ (x : Plane) (a : Plane → Coef) (f w : Plane → ℝ),
      (∀ y ∈ ball x R, elliptic l L (a y)) → holderOn β K (ball x R) a → holderOn β K (ball x R) f → ContDiffOn ℝ 2 w (ball x R) →
      (∀ y ∈ ball x R, |w y| ≤ K) → (∀ y ∈ ball x R, form (a y) (D2 w y) = f y) → c2Bound (β/4) C (ball x (R/16)) w := by
    intro β K R hβ hβ1 hK hR hR1
    obtain ⟨C,hC,main⟩ := interior_estimate_scaled hl hL hβ hβ1 hK hR hR1
    exact ⟨C*(K+K),by nlinarith,fun x a f w he ha hf cw hw eq => main K K x a f w hK ⟨cw,he,ha.2,hf.2,eq⟩ hw⟩
  induction k with
  | zero =>
    intro β K R hβ hβ1 hK hR hR1
    obtain ⟨C,hC,main⟩ := base β K R hβ hβ1 hK hR hR1
    refine ⟨β/4,C,R/16,by positivity,by linarith,hC,by positivity,by linarith,fun e x a f w _ he ha hf cw hw eq => ?_⟩
    have b := main x a f w he ha.2 hf.2 cw hw eq
    exact ⟨b,hK.trans hC,b.second,b.osc⟩
  | succ k ih =>
    intro β K R hβ hβ1 hK hR hR1
    obtain ⟨C₀,hC₀,h₀⟩ := base β K R hβ hβ1 hK hR hR1
    have C₀0 := hK.trans hC₀
    obtain ⟨C₁,hC₁,h₁⟩ := tangential_step (β := β/4) (K := 2*K+C₀) (R := R/16) hl hL (by positivity) (by linarith) (by positivity)
      (by positivity) (by linarith)
    obtain ⟨β₃,C₃,r₃,hβ₃,hβ₃',hC₃,hr₃,hr₃',h₃⟩ := ih β K R hβ hβ1 hK hR hR1
    let β₄ := min (β/4/4) β₃
    let r₄ := min (R/16/64) r₃
    have hβ₄ : 0 < β₄ := lt_min (by positivity) hβ₃
    have hr₄ : 0 < r₄ := lt_min (by positivity) hr₃
    have b₁ : β₄ ≤ β/4/4 := min_le_left _ _
    have b₂ : β₄ ≤ β₃ := min_le_right _ _
    have q₁ : r₄ ≤ R/16/64 := min_le_left _ _
    have q₂ : r₄ ≤ r₃ := min_le_right _ _
    -- the bound of the new right side
    obtain ⟨P₂,l₂,t₂⟩ := tower_map₂ (E := Coef) (F := Form) (holderClass β₄) k _ form_smooth (2*C₃)
    obtain ⟨P₄,l₄,t₄⟩ := tower_map₂ (E := ℝ) (F := ℝ) (holderClass β₄) k (fun p : ℝ × ℝ => p.1-p.2) (contDiff_fst.sub contDiff_snd) P₂
    have C₃0 : 0 ≤ C₃ := hK.trans hC₃
    let K₄ := P₄+C₁
    have K₄0 : 0 ≤ K₄ := by simp only [K₄]; linarith
    have k₁ : 2*C₃ ≤ K₄ := by simp only [K₄]; linarith
    obtain ⟨β₅,C₅,r₅,hβ₅,hβ₅',hC₅,hr₅,hr₅',h₅⟩ := ih β₄ K₄ r₄ hβ₄ (by linarith) K₄0 hr₄ (by linarith)
    refine ⟨β₅,2*C₀+2*C₃+C₅,r₅,hβ₅,by linarith,by linarith,hr₅,by linarith,fun e x a f w he ell ha hf cw hw eq => ?_⟩
    have c₀ := h₀ x a f w ell ha.base.2 hf.base.2 cw hw eq
    have c₃ := (h₃ e x a f w he ell ha.lower hf.lower cw hw eq).2
    obtain ⟨a',da,ta⟩ := ha.2
    obtain ⟨f',df,tf⟩ := hf.2
    have sR : ball x (R/16) ⊆ ball x R := ball_subset_ball (by linarith)
    -- the exponent β/4 on the ball of radius R/16
    have ch {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Plane → F} (hg : (holderClass β).P (ball x R) F K g) :
        holderOn (β/4) (2*K+C₀) (ball x (R/16)) g :=
      ((holderClass (β/4)).mono (by linarith) (holderClass_change (by positivity) (by linarith) hβ1 (by linarith) (by linarith) g hg)).2
    have c₀' : c2Bound (β/4) (2*K+C₀) (ball x (R/16)) w :=
      ⟨c₀.smooth,fun y hy => (c₀.value y hy).trans (by linarith),fun y hy => (c₀.first y hy).trans (by linarith),
        fun y hy => (c₀.second y hy).trans (by linarith),fun y hy z hz => (c₀.osc y hy z hz).trans (by gcongr; linarith)⟩
    obtain ⟨cw',dd,-,eq'⟩ := h₁ e x a a' f f' w he ⟨fun y hy => ell y (sR hy),ch ha.base,ch ta.base,ch hf.base,ch tf.base,
      fun y hy => da y (sR hy),fun y hy => df y (sR hy),c₀',fun y hy => eq y (sR hy)⟩
    -- the data on the ball of radius r₄
    have ex {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Plane → F} (hg : tower (holderClass β) e (ball x R) k K g) :
        tower (holderClass β₄) e (ball x r₄) k (2*C₃) g :=
      (tower_change hβ₄ (by linarith) hβ1 (by linarith) (by linarith) hg).mono (by linarith)
    have TB : tower (holderClass β₄) e (ball x r₄) k (2*C₃) (D2 w) := tower_change hβ₄ b₂ (by linarith) q₂ (by linarith) c₃
    have T₂ := t₂ e _ _ _ (ex ta) TB
    have T₄ := t₄ e _ _ _ ((ex tf).mono l₂) T₂
    have s₄ : ball x r₄ ⊆ ball x (R/16/64) := ball_subset_ball q₁
    obtain ⟨-,T₅⟩ := h₅ e x a _ _ he (fun y hy => ell y (sR (ball_subset_ball (by linarith) (s₄ hy)))) ((ex ha.lower).mono k₁)
      (T₄.mono (by simp only [K₄]; linarith)) (cw'.smooth.mono s₄) (fun y hy => (cw'.value y (s₄ hy)).trans (by simp only [K₄]; linarith))
      fun y hy => eq' y (s₄ hy)
    refine ⟨c₀.change hβ₅ (by linarith) (by linarith) (by linarith) (by linarith) C₀0 (by linarith),?_,D2 (fun y => fderiv ℝ w y e),
      fun y hy => dd y (s₄ (ball_subset_ball hr₅' hy)),T₅.mono (by linarith)⟩
    exact (holderClass β₅).mono (by linarith)
      (holderClass_change hβ₅ (hβ₅'.trans b₂) (by linarith) (by linarith) (by linarith) _ c₃.base)


end SteklovLean.Realization.Assembly
