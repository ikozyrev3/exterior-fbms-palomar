module

public import SteklovLean.Realization.Assembly.EllipticEstimate
public import SteklovLean.Realization.Assembly.EllipticTangential

@[expose] public section

/-!
# One derivative in a fixed direction

`a·D²w=f` where `a`, `f` have Hölder derivatives `a'`, `f'` in the direction `e`: then `w'=∂_e w` is `C²` with bounds which depend only on the
bounds of the data, and `a·D²w' = f'-a'·D²w`.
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


theorem form_smul_left (t : ℝ) (q : Coef) (B : Form) : form (t • q) B = t*form q B := by
  simp only [form,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem form_hasDerivAt {a : ℝ → Coef} {a' : Coef} {B : ℝ → Form} {B' : Form} {t : ℝ} (ha : HasDerivAt a a' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => form (a s) (B s)) (form a' (B t)+form (a t) B') t := by
  have b (u v : Plane) : HasDerivAt (fun s => B s u v) (B' u v) t := by
    have h₁ : HasDerivAt (fun s => B s u) (B' u) t := by simpa using hB.clm_apply (hasDerivAt_const t u)
    simpa using h₁.clm_apply (hasDerivAt_const t v)
  have h₁ : HasDerivAt (fun s => (a s).1) a'.1 t := ha.fst
  have h₂ : HasDerivAt (fun s => (a s).2.1) a'.2.1 t := ha.snd.fst
  have h₃ : HasDerivAt (fun s => (a s).2.2) a'.2.2 t := ha.snd.snd
  refine (((h₁.mul (b (1,0) (1,0))).add ((h₂.const_mul 2).mul (b (1,0) (0,1)))).add (h₃.mul (b (0,1) (0,1)))).congr_deriv ?_
  simp only [form]; ring

/-- The trace of Hölder functions. -/
theorem form_holder {β K : ℝ} (hK : 0 ≤ K) {U : Set Plane} {a : Plane → Coef} {B : Plane → Form} (ha : holderOn β K U a) (hB : holderOn β K U B) :
    holderOn β (8*K^2) U (fun y => form (a y) (B y)) := by
  refine ⟨fun y hy => ?_,fun y hy z hz => ?_⟩
  · rw [Real.norm_eq_abs]
    calc _ ≤ 4*(‖a y‖*‖B y‖) := form_le _ _
      _ ≤ 4*(K*K) := by gcongr; exacts [ha.1 y hy,hB.1 y hy]
      _ ≤ _ := by nlinarith
  · have e : form (a y) (B y)-form (a z) (B z) = form (a y-a z) (B y)+form (a z) (B y-B z) := by
      rw [form_sub_left,form_sub_right]; ring
    have p : 0 ≤ ‖y-z‖^β := by positivity
    rw [Real.norm_eq_abs,e]
    calc _ ≤ 4*(‖a y-a z‖*‖B y‖)+4*(‖a z‖*‖B y-B z‖) := (abs_add_le _ _).trans (add_le_add (form_le _ _) (form_le _ _))
      _ ≤ 4*(K*‖y-z‖^β*K)+4*(K*(K*‖y-z‖^β)) := by
        gcongr
        exacts [ha.2 y hy z hz,hB.1 y hy,ha.1 z hz,hB.2 y hy z hz]
      _ = _ := by ring

/-- The equation, its data and their derivatives in the direction `e`, with one bound `K`. -/
structure dirData (l L β K : ℝ) (e : Plane) (U : Set Plane) (a a' : Plane → Coef) (f f' w : Plane → ℝ) : Prop where
  ell : ∀ y ∈ U, elliptic l L (a y)
  coef : holderOn β K U a
  coef' : holderOn β K U a'
  right : holderOn β K U f
  right' : holderOn β K U f'
  dcoef : dirDeriv e U a a'
  dright : dirDeriv e U f f'
  sol : c2Bound β K U w
  eq : ∀ y ∈ U, form (a y) (D2 w y) = f y

/-- **One derivative in the direction `e`.** -/
theorem tangential_step {l L β K R : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (e x : Plane) (a a' : Plane → Coef) (f f' w : Plane → ℝ), ‖e‖ = 1 → dirData l L β K e (ball x R) a a' f f' w →
      c2Bound (β/4) C (ball x (R/64)) (fun y => fderiv ℝ w y e) ∧
      dirDeriv e (ball x (R/64)) (D2 w) (D2 (fun y => fderiv ℝ w y e)) ∧
      (∀ y ∈ ball x (R/64), fderiv ℝ (fun y => fderiv ℝ w y e) y = D2 w y e) ∧
      ∀ y ∈ ball x (R/64), form (a y) (D2 (fun y => fderiv ℝ w y e) y) = f' y-form (a' y) (D2 w y) := by
  obtain ⟨C,hC,main⟩ := interior_estimate_scaled hl hL hβ hβ1 hK (by positivity : 0 < R/2) (by linarith : R/2 ≤ 1)
  have P0 : 0 ≤ C*(K+(K+8*K^2)) := by positivity
  refine ⟨C*(K+(K+8*K^2))+K+1,by linarith,fun e x a a' f f' w he H => ?_⟩
  set B := C*(K+(K+8*K^2)) with hB
  have B0 : 0 ≤ B := by positivity
  have shift {h : ℝ} (hh : |h| < R/2) {y : Plane} (hy : y ∈ ball x (R/2)) : y+h • e ∈ ball x R :=
    shift_mem (h := h) he hy (by linarith) le_rfl
  have half : ball x (R/2) ⊆ ball x R := ball_subset_ball (by linarith)
  -- the quotients
  have Q : ∀ h, h ≠ 0 → |h| < R/2 → c2Bound (β/4) B (ball x (R/32)) (quot e h w) := fun h h0 hh => by
    have hh' : |h| < R-R/2 := by linarith
    have qa := quot_holder he h0 hh' H.dcoef H.coef'
    have qf := quot_holder he h0 hh' H.dright H.right'
    have sB : holderOn β K (ball x (R/2)) (fun y => D2 w (y+h • e)) :=
      ⟨fun y hy => H.sol.second _ (shift hh hy),fun y hy z hz => by
        have := H.sol.osc _ (shift hh hy) _ (shift hh hz)
        rwa [add_sub_add_right_eq_sub] at this⟩
    have pr := form_holder hK qa sB
    have s : solves l L β K (K+8*K^2) (ball x (R/2)) a (fun y => quot e h f y-form (quot e h a y) (D2 w (y+h • e))) (quot e h w) := by
      refine ⟨fun y hy => ((second_quot he H.sol.smooth hh' hy).2.2).contDiffWithinAt,fun y hy => H.ell y (half hy),
        fun y hy z hz => H.coef.2 y (half hy) z (half hz),fun y hy z hz => ?_,fun y hy => ?_⟩
      · have k₁ := qf.2 y hy z hz
        have k₂ := pr.2 y hy z hz
        rw [Real.norm_eq_abs] at k₁ k₂
        calc _ = |(quot e h f y-quot e h f z)-(form (quot e h a y) (D2 w (y+h • e))-form (quot e h a z) (D2 w (z+h • e)))| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
          _ ≤ _ := by rw [add_mul]; exact add_le_add k₁ k₂
      · rw [(second_quot he H.sol.smooth hh' hy).1]
        have e₁ := H.eq y (half hy)
        have e₂ := H.eq _ (shift hh hy)
        unfold quot
        rw [form_smul_right,form_smul_left,form_sub_right,form_sub_left,e₁,e₂,smul_eq_mul]
        ring
    have v : ∀ y ∈ ball x (R/2), |quot e h w y| ≤ K := fun y hy => by
      have d : dirDeriv e (ball x R) w (fun z => fderiv ℝ w z e) := fun z hz =>
        (((H.sol.smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt).hasLineDerivAt e
      have := line_quot (φ := fun t => w (y+t • e)) (φ' := fun t => fderiv ℝ w (y+t • e) e) (C := K) h0
        (fun t ht => d.at (shift_mem he hy hh' ht)) fun t ht => by
          have := (fderiv ℝ w (y+t • e)).le_opNorm e
          rw [he,mul_one] at this
          exact this.trans (H.sol.first _ (shift_mem he hy hh' ht))
      simpa [quot] using this
    have := main (K+8*K^2) K x _ _ _ (by positivity) s v
    rwa [show R/2/16 = R/32 by ring] at this
  obtain ⟨c₁,c₂,c₃,c₄⟩ := c2_of_quotients (r := R/64) he (by positivity : 0 < β/4) (by positivity) (by linarith) H.sol.smooth H.sol.second
    (by positivity : 0 < R/2) fun h h0 hh => by
      rw [show 2*(R/64) = R/32 by ring]
      exact ⟨(Q h h0 hh).second,(Q h h0 hh).osc⟩
  have sub : ball x (R/64) ⊆ ball x R := ball_subset_ball (by linarith)
  refine ⟨⟨c₁,fun y hy => ?_,fun y hy => ?_,fun y hy => ?_,fun y hy z hz => ?_⟩,c₃,c₄,fun y hy => ?_⟩
  · have := (fderiv ℝ w y).le_opNorm e
    rw [he,mul_one,Real.norm_eq_abs] at this
    linarith [H.sol.first y (sub hy)]
  · rw [c₄ y hy]
    have := (D2 w y).le_opNorm e
    rw [he,mul_one] at this
    exact this.trans ((H.sol.second y (sub hy)).trans (by linarith))
  · exact (c₂.1 y hy).trans (by linarith)
  · exact (c₂.2 y hy z hz).trans (by gcongr; linarith)
  · have k := form_hasDerivAt (H.dcoef y (sub hy)) (c₃ y hy)
    have k' := H.dright y (sub hy)
    have ev : (fun t : ℝ => form (a (y+t • e)) (D2 w (y+t • e))) =ᶠ[𝓝 0] fun t => f (y+t • e) := by
      have c : Tendsto (fun t : ℝ => y+t • e) (𝓝 0) (𝓝 y) := by
        have : Continuous fun t : ℝ => y+t • e := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [c.eventually (isOpen_ball.mem_nhds (sub hy))] with t ht using H.eq _ ht
    have u := k.unique (k'.congr_of_eventuallyEq ev)
    simp only [zero_smul,add_zero] at u
    linarith

end SteklovLean.Realization.Assembly
