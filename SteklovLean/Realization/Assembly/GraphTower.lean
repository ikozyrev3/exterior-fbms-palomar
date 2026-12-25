module

public import SteklovLean.Realization.Assembly.EllipticTower

@[expose] public section

/-!
# The equation of a graph: all derivatives in one direction

`(1+p₂²)W₁₁-2p₁p₂W₁₂+(1+p₁²)W₂₂ = G(y,W,DW)∘σ` with `p=DW`, `G` smooth, and `σ` the identity (interior) or the reflection `y ↦ (|y₁|,y₂)` (an
even function at the boundary). If `W ∈ C²`, all derivatives of `D²W` in the direction `e` exist and are Hölder continuous. The bounds depend
only on `G` and the `C²` bound of `W`.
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
local notation "Dual" => Plane →L[ℝ] ℝ
local notation "Jet" => Plane × ℝ × (Plane →L[ℝ] ℝ)
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The coefficients of the equation of a graph. -/
def graphCoef (p : Dual) : Coef := (1+p (0,1)^2,-(p (1,0)*p (0,1)),1+p (1,0)^2)

theorem graphCoef_smooth : ContDiff ℝ ∞ graphCoef := by
  have b (u : Plane) : ContDiff ℝ ∞ fun p : Dual => p u := contDiff_id.clm_apply contDiff_const
  exact (contDiff_const.add ((b _).pow 2)).prodMk (((b _).mul (b _)).neg.prodMk (contDiff_const.add ((b _).pow 2)))

theorem graphCoef_elliptic {K : ℝ} {p : Dual} (hp : ‖p‖ ≤ K) : elliptic 1 (1+K^2) (graphCoef p) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans hp
  have b {u : Plane} (hu : ‖u‖ = 1) : |p u| ≤ K := by
    have := p.le_opNorm u
    rw [hu,mul_one] at this
    exact this.trans hp
  have b₁ := abs_le.mp (b (u := (1,0)) (by simp))
  have b₂ := abs_le.mp (b (u := (0,1)) (by simp))
  have s₁ : p (1,0)^2 ≤ K^2 := by nlinarith
  have s₂ : p (0,1)^2 ≤ K^2 := by nlinarith
  refine ⟨?_,?_,max_le ?_ (max_le ?_ ?_)⟩
  · simp only [graphCoef]; nlinarith [sq_nonneg (p (0,1))]
  · simp only [graphCoef]; nlinarith [sq_nonneg (p (0,1)),sq_nonneg (p (1,0))]
  · simp only [graphCoef]; rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; linarith
  · simp only [graphCoef]; rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (p (1,0)-p (0,1)),sq_nonneg (p (1,0)+p (0,1))]
  · simp only [graphCoef]; rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; linarith

/-- The identity and the reflection `y ↦ (|y₁|,y₂)` at a point of its axis: distances do not grow, `x` is fixed, and `σ` commutes with the
translations in the direction `e`. -/
structure tame (e x : Plane) (σ : Plane → Plane) : Prop where
  fix : σ x = x
  near : ∀ y z, ‖σ y-σ z‖ ≤ ‖y-z‖
  move : ∀ y (t : ℝ), σ (y+t • e) = σ y+t • e

theorem tame.mem {e x : Plane} {σ : Plane → Plane} (h : tame e x σ) {r : ℝ} {y : Plane} (hy : y ∈ ball x r) : σ y ∈ ball x r := by
  rw [mem_ball,dist_eq_norm] at hy ⊢
  have := h.near y x
  rw [h.fix] at this
  exact this.trans_lt hy

theorem tame_id (e x : Plane) : tame e x id := ⟨rfl,fun _ _ => le_rfl,fun _ _ => rfl⟩

theorem tame_reflect {x : Plane} (hx : x.1 = 0) : tame (0,1) x (fun y => (|y.1|,y.2)) := by
  refine ⟨by ext <;> simp [hx],fun y z => max_le_max ?_ le_rfl,fun y t => by ext <;> simp⟩
  exact abs_abs_sub_abs_le_abs_sub y.1 z.1

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tower.pull {β : ℝ} (hβ : 0 ≤ β) {e x : Plane} {σ : Plane → Plane} (hσ : tame e x σ) {R K : ℝ} {k : ℕ} {g : Plane → F}
    (h : tower (holderClass β) e (ball x R) k K g) : tower (holderClass β) e (ball x R) k K (fun y => g (σ y)) := by
  have base {g : Plane → F} (h : (holderClass β).P (ball x R) F K g) : (holderClass β).P (ball x R) F K (fun y => g (σ y)) := by
    obtain ⟨K0,a,b⟩ := h
    exact ⟨K0,fun y hy => a _ (hσ.mem hy),fun y hy z hz => (b _ (hσ.mem hy) _ (hσ.mem hz)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hσ.near y z) hβ) K0)⟩
  induction k generalizing g with
  | zero => exact base h
  | succ k ih =>
    obtain ⟨a,g',d,b⟩ := h
    refine ⟨base a,fun y => g' (σ y),fun y hy => ?_,ih b⟩
    have := d _ (hσ.mem hy)
    simp only [hσ.move]
    exact this

theorem tower_const (β : ℝ) (e : Plane) (U : Set Plane) (k : ℕ) {K : ℝ} (hK : 0 ≤ K) (c : F) (hc : ‖c‖ ≤ K) :
    tower (holderClass β) e U k K (fun _ => c) := by
  have base (c : F) (hc : ‖c‖ ≤ K) : (holderClass β).P U F K (fun _ => c) :=
    ⟨hK,fun _ _ => hc,fun y _ z _ => by rw [sub_self,norm_zero]; positivity⟩
  induction k generalizing c with
  | zero => exact base c hc
  | succ k ih => exact ⟨base c hc,fun _ => 0,fun _ _ => hasDerivAt_const _ _,ih 0 (by rw [norm_zero]; exact hK)⟩

theorem tower_id {β : ℝ} (h₀ : 0 < β) (h1 : β ≤ 1) {e x : Plane} (he : ‖e‖ = 1) {R K : ℝ} (hR1 : R ≤ 1) (hx : ‖x‖ ≤ K) (k : ℕ) :
    tower (holderClass β) e (ball x R) k (K+2) (fun y => y) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans hx
  have base : (holderClass β).P (ball x R) Plane (K+2) (fun y => y) := by
    refine ⟨by positivity,fun y hy => ?_,fun y hy z hz => ?_⟩
    · rw [mem_ball,dist_eq_norm] at hy
      have := norm_add_le (y-x) x
      rw [sub_add_cancel] at this
      linarith
    · rw [mem_ball] at hy hz
      have d : ‖y-z‖ ≤ 2 := by rw [← dist_eq_norm]; linarith [dist_triangle_right y z x]
      have := power_le h₀ h1 le_rfl (norm_nonneg (y-z)) d
      rw [Real.rpow_one] at this
      have p : 0 ≤ ‖y-z‖^β := by positivity
      nlinarith
  cases k with
  | zero => exact base
  | succ k =>
    refine ⟨base,fun _ => e,fun y _ => ?_,tower_const β e _ k (by positivity) e (by linarith)⟩
    have := ((hasDerivAt_id (0:ℝ)).smul_const e).const_add y
    simpa using this

/-- A differentiable function with bounded derivative is Hölder. -/
theorem holder_of_deriv {β : ℝ} (h₀ : 0 < β) (h1 : β ≤ 1) {x : Plane} {R K : ℝ} (hR1 : R ≤ 1) (hK : 0 ≤ K) {g : Plane → F}
    (d : ∀ y ∈ ball x R, DifferentiableAt ℝ g y) (b : ∀ y ∈ ball x R, ‖g y‖ ≤ K) (b' : ∀ y ∈ ball x R, ‖fderiv ℝ g y‖ ≤ K) :
    (holderClass β).P (ball x R) F (2*K) g := by
  refine ⟨by positivity,fun y hy => (b y hy).trans (by linarith),fun y hy z hz => ?_⟩
  have l := (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) d b' hz hy
  rw [mem_ball] at hy hz
  have d : ‖y-z‖ ≤ 2 := by rw [← dist_eq_norm]; linarith [dist_triangle_right y z x]
  have := power_le h₀ h1 le_rfl (norm_nonneg (y-z)) d
  rw [Real.rpow_one] at this
  calc _ ≤ K*‖y-z‖ := l
    _ ≤ K*(2*‖y-z‖^β) := by gcongr
    _ = _ := by ring
end

/-- The equation of a graph with the right side `G(y,W,DW)`, evaluated at `σ y`. -/
def graphEq (G : Jet → ℝ) (σ : Plane → Plane) (U : Set Plane) (W : Plane → ℝ) : Prop :=
  ∀ y ∈ U, form (graphCoef (fderiv ℝ W y)) (D2 W y) = G (σ y,W (σ y),fderiv ℝ W (σ y))

/-- `W ∈ C²(U)` with the bound `K`. -/
structure c2On (K : ℝ) (U : Set Plane) (W : Plane → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 W U
  value : ∀ y ∈ U, |W y| ≤ K
  first : ∀ y ∈ U, ‖fderiv ℝ W y‖ ≤ K
  second : ∀ y ∈ U, ‖D2 W y‖ ≤ K

/-- The first jet has one more derivative than the second derivative. -/
theorem jet_tower {β K C : ℝ} (h₀ : 0 < β) (h1 : β ≤ 1) (hK : 0 ≤ K) (hKC : 2*K ≤ C) (k : ℕ) : ∃ C', C ≤ C' ∧
    ∀ (e x : Plane) (R : ℝ) (W : Plane → ℝ), R ≤ 1 → ‖e‖ = 1 → c2On K (ball x R) W → tower (holderClass β) e (ball x R) k C (D2 W) →
      tower (holderClass β) e (ball x R) (k+1) C' (fderiv ℝ W) ∧ tower (holderClass β) e (ball x R) (k+1) C' W := by
  obtain ⟨C₁,l₁,t₁⟩ := tower_map₂ (E := Form) (F := Plane) (holderClass β) k (fun p : Form × Plane => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd) (C+1)
  obtain ⟨C₂,l₂,t₂⟩ := tower_map₂ (E := Dual) (F := Plane) (holderClass β) k (fun p : Dual × Plane => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd) (C₁+1)
  refine ⟨C₂,by linarith,fun e x R W hR1 he H T => ?_⟩
  have at' {y : Plane} (hy : y ∈ ball x R) : ContDiffAt ℝ 2 W y := H.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  have d₁ {y : Plane} (hy : y ∈ ball x R) : DifferentiableAt ℝ W y := (at' hy).differentiableAt (by norm_num)
  have d₂ {y : Plane} (hy : y ∈ ball x R) : DifferentiableAt ℝ (fderiv ℝ W) y :=
    ((at' hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have T₁ : tower (holderClass β) e (ball x R) (k+1) C₁ (fderiv ℝ W) :=
    ⟨(holderClass β).mono (by linarith) (holder_of_deriv h₀ h1 hR1 hK (fun y hy => d₂ hy) H.first H.second),fun y => D2 W y e,
      fun y hy => (d₂ hy).hasFDerivAt.hasLineDerivAt e,
      t₁ e _ _ _ (T.mono (by linarith)) (tower_const β e _ k (by linarith) e (by linarith))⟩
  refine ⟨T₁.mono (by linarith),(holderClass β).mono (by linarith) (holder_of_deriv h₀ h1 hR1 hK (fun y hy => d₁ hy) H.value H.first),
    fun y => fderiv ℝ W y e,fun y hy => (d₁ hy).hasFDerivAt.hasLineDerivAt e,
    t₂ e _ _ _ (T₁.lower.mono (by linarith)) (tower_const β e _ k (by linarith) e (by linarith))⟩

/-- **All derivatives in the direction `e` of a solution of the equation of a graph.** -/
theorem graph_tower {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hR1 : R ≤ 1) (k : ℕ) :
    ∃ β C r : ℝ, 0 < β ∧ β ≤ 1 ∧ 2*K ≤ C ∧ 0 < r ∧ r ≤ R ∧ ∀ (e x : Plane) (σ : Plane → Plane) (W : Plane → ℝ), ‖e‖ = 1 → ‖x‖ ≤ K →
      tame e x σ → c2On K (ball x R) W → graphEq G σ (ball x R) W → tower (holderClass β) e (ball x r) k C (D2 W) := by
  -- the linear theorem for the tower of the first jet
  have key (k : ℕ) (β C r : ℝ) (h₀ : 0 < β) (h1 : β ≤ 1) (hC : 0 ≤ C) (hKC : K ≤ C) (hr : 0 < r) (hrR : r ≤ R) :
      ∃ β' C' r' : ℝ, 0 < β' ∧ β' ≤ 1 ∧ 2*K ≤ C' ∧ 0 < r' ∧ r' ≤ R ∧ ∀ (e x : Plane) (σ : Plane → Plane) (W : Plane → ℝ), ‖e‖ = 1 → ‖x‖ ≤ K →
        tame e x σ → c2On K (ball x R) W → graphEq G σ (ball x R) W → tower (holderClass β) e (ball x r) k C (fderiv ℝ W) →
          tower (holderClass β) e (ball x r) k C W → tower (holderClass β') e (ball x r') k C' (D2 W) := by
    obtain ⟨C₁,l₁,t₁⟩ := tower_comp (holderClass β) k graphCoef graphCoef_smooth C
    obtain ⟨C₂,l₂,t₂⟩ := tower_prod (E := ℝ) (F := Dual) (holderClass β) k (C+2)
    obtain ⟨C₃,l₃,t₃⟩ := tower_map₂ (E := Plane) (F := ℝ × Dual) (holderClass β) k G hG C₂
    obtain ⟨β',C',r',a₁,a₂,a₃,a₄,a₅,main⟩ := linear_tower (l := 1) (L := 1+K^2) one_pos (by positivity) k β (C₁+C₃) r h₀ h1 (by linarith) hr
      (hrR.trans hR1)
    refine ⟨β',C'+2*K,r',a₁,a₂.trans h1,by linarith,a₄,a₅.trans hrR,fun e x σ W he hx hσ H eq T₁ T₀ => ?_⟩
    have s := ball_subset_ball (x := x) hrR
    have TA := t₁ e _ _ T₁
    have TG := (t₃ e _ _ _ ((tower_id h₀ h1 he (hrR.trans hR1) hx k).mono (by linarith))
      (t₂ e _ _ _ (T₀.mono (by linarith)) (T₁.mono (by linarith)))).pull h₀.le hσ
    exact ((main e x _ _ W he (fun y hy => graphCoef_elliptic (H.first y (s hy))) (TA.mono (by linarith)) (TG.mono (by linarith))
      (H.smooth.mono s) (fun y hy => (H.value y (s hy)).trans (by linarith)) fun y hy => eq y (s hy)).2).mono (by linarith)
  induction k with
  | zero =>
    obtain ⟨β',C',r',a₁,a₂,a₃,a₄,a₅,main⟩ := key 0 1 (2*K) R one_pos le_rfl (by positivity) (by linarith) hR le_rfl
    refine ⟨β',C',r',a₁,a₂,a₃,a₄,a₅,fun e x σ W he hx hσ H eq => main e x σ W he hx hσ H eq ?_ ?_⟩
    · exact holder_of_deriv one_pos le_rfl hR1 hK (fun y hy =>
        ((H.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) H.first H.second
    · exact holder_of_deriv one_pos le_rfl hR1 hK (fun y hy =>
        (H.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)) H.value H.first
  | succ k ih =>
    obtain ⟨β,C,r,h₀,h1,hKC,hr,hrR,T⟩ := ih
    obtain ⟨C',l,J⟩ := jet_tower h₀ h1 hK hKC k
    obtain ⟨β',C'',r',a₁,a₂,a₃,a₄,a₅,main⟩ := key (k+1) β C' r h₀ h1 (by linarith) (by linarith) hr hrR
    refine ⟨β',C'',r',a₁,a₂,a₃,a₄,a₅,fun e x σ W he hx hσ H eq => ?_⟩
    have s := ball_subset_ball (x := x) hrR
    obtain ⟨j₁,j₂⟩ := J e x r W (hrR.trans hR1) he ⟨H.smooth.mono s,fun y hy => H.value y (s hy),fun y hy => H.first y (s hy),fun y hy => H.second y (s hy)⟩
      (T e x σ W he hx hσ H eq)
    exact main e x σ W he hx hσ H eq j₁ j₂


end SteklovLean.Realization.Assembly
