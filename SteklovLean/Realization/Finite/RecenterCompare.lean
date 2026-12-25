module

public import SteklovLean.Realization.Finite.RecenterPatch

@[expose] public section

/-!
# Recentered graphs over the new horizontal coordinates

On a patch the recentered graphs of `B+m` and of `B+m+v` are written over the new horizontal
coordinates, and their difference is `v` up to a quadratic error.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.Recenter
open AuxGraph ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

namespace Arith
theorem small {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (h : ε ≤ ρ) :
    ε*ρ^2+ε^2 ≤ 2*ε*ρ := by nlinarith [mul_pos hε hρ]

theorem small' {ε ρ δ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (h1 : ρ ≤ δ) (h : ε ≤ δ*ρ) :
    ε*ρ^2+ε^2 ≤ 2*ε*(δ*ρ) := by nlinarith [mul_pos hε hρ]

theorem prod_le {c ε δ : ℝ} (hc : 0 ≤ c) (h : ε ≤ δ) (hs : c*δ ≤ 1/1000) : c*ε ≤ 1/1000 :=
  (mul_le_mul_of_nonneg_left h hc).trans hs

theorem beta {c ε ρ t : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (h : t ≤ 2*ε*ρ) (hs : c*ε ≤ 1/1000) :
    c*t ≤ ρ/400 := by
  have := mul_le_mul_of_nonneg_left h hc
  nlinarith

theorem square {c ε ρ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ρ) (hs : c*ε ≤ 1/1000) :
    c*ε^2 ≤ ρ/1000 := by nlinarith

theorem quarter {c ε ρ : ℝ} (hρ : 0 < ρ) (hs : c*ε ≤ 1/1000) : c*ε*ρ ≤ ρ/4 := by nlinarith

theorem first {ε ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (h : ε ≤ ρ) :
    (ρ^2+ε)*(ε^2/ρ) ≤ 2*ε^2 := by
  rw [← mul_div_assoc,div_le_iff₀ hρ]
  have : ρ^2+ε ≤ 2*ρ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ε)]

theorem second {ε ρ : ℝ} (hρ : 0 < ρ) (h : ε ≤ ρ) : ε*(ε^2/ρ) ≤ ε^2 := by
  rw [← mul_div_assoc,div_le_iff₀ hρ]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ε)]

theorem sum₁ {a b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) : a*t ≤ (a+b+c)*t :=
  mul_le_mul_of_nonneg_right (by linarith) ht

theorem sum₂ {a b c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) : b*t ≤ (a+b+c)*t :=
  mul_le_mul_of_nonneg_right (by linarith) ht

theorem sum₃ {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : c*t ≤ (a+b+c)*t :=
  mul_le_mul_of_nonneg_right (by linarith) ht
end Arith

/-- A scaled bound on a displacement gives its size and its Lipschitz constant. -/
theorem small_displacement {α ρ β : ℝ} {k : ℕ} (hk : 1 ≤ k) {S : Set Plane} (cS : Convex ℝ S)
    (hS : IsOpen S) {d : Plane → Plane} (hd : MemScaledHolder S k α ρ d)
    (hn : scaledHolderNorm S k α ρ d ≤ β) (hβ : β ≤ ρ/100) :
    (∀ s ∈ S, ‖d s‖ ≤ β) ∧ LipschitzOnWith (1/100) d S := by
  have hρ := hd.2.2.1
  refine ⟨fun s hs => ?_,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  · have := scaled_field_iteratedFDeriv_bound hS hd hn (j := 0) (by omega) s hs
    rwa [norm_iteratedFDeriv_zero,pow_zero,div_one] at this
  · rw [dist_eq_norm,dist_eq_norm]
    refine cS.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd.2.2.2.1.contDiffAt (hS.mem_nhds hz)).differentiableAt
        (by exact_mod_cast (show k ≠ 0 by omega))) (fun z hz => ?_) hy hx
    have := scaled_field_iteratedFDeriv_bound hS hd hn (j := 1) hk z hz
    rw [norm_iteratedFDeriv_one,pow_one] at this
    refine this.trans ?_
    rw [div_le_iff₀ hρ]; push_cast; linarith

/-- The inverse of `id+d` on a ball covers a slightly smaller ball. -/
theorem displaced_inverse {ρ R c : ℝ} (hR : 0 < R) (hRρ : R < ρ) {d : Plane → Plane}
    (hd : ∀ s ∈ ball (0:Plane) ρ, ‖d s‖ ≤ c) (hl : LipschitzOnWith (1/100) d (ball 0 ρ)) :
    ball (0:Plane) (99/100*R-c) ⊆ ball (d 0) ((1-((1/100 : ℝ≥0) : ℝ))*R) ∧
      ∀ y ∈ ball (0:Plane) (99/100*R-c), invFunOn (fun x => x+d x) (ball 0 ρ) y ∈ ball (0:Plane) ρ ∧
        invFunOn (fun x => x+d x) (ball 0 ρ) y+d (invFunOn (fun x => x+d x) (ball 0 ρ) y) = y := by
  have e : (1-((1/100 : ℝ≥0) : ℝ))*R = 99/100*R := by push_cast; ring
  have sub : ball (0:Plane) (99/100*R-c) ⊆ ball (d 0) ((1-((1/100 : ℝ≥0) : ℝ))*R) := by
    intro y hy
    have h₁ := hd 0 (mem_ball_self (hR.trans hRρ))
    have h₂ := norm_sub_le y (d 0)
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball,dist_eq_norm,e]; linarith
  have cl : closedBall (0:Plane) R ⊆ ball 0 ρ := closedBall_subset_ball hRρ
  have hs := displacement_target_ball d (0:Plane) hR (q := 1/100)
    (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num) (hl.mono cl)
  rw [zero_add] at hs
  refine ⟨sub,fun y hy => ?_⟩
  have h := image_mono cl (hs (sub hy))
  exact ⟨invFunOn_mem h,invFunOn_eq h⟩

set_option maxHeartbeats 6000000 in
/-- **Comparison on a patch.** -/
theorem patch_compare_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (B m v : Plane → ℝ) (x₀ : Plane) (ρ ε : ℝ), BaseJets (k+5) K r₀ B →
      0 < ρ → ρ ≤ δ → 0 < ε → ε ≤ δ*ρ → SmallOrder k α r₀ ε half m → ‖x₀‖ ≤ 8*ρ →
      MemScaledHolder (ball x₀ ρ) (k+3) α ρ v → scaledHolderNorm (ball x₀ ρ) (k+3) α ρ v ≤ ε →
      let h₁ := moved half (shiftOf m) (fun x => B x+m x+v x)
      let h₀ := moved half (shiftOf m) (fun x => B x+m x)
      (MemScaledHolder (ball x₀ ρ) (k+3) α ρ (fun x => (h₁ x).1-x) ∧
        scaledHolderNorm (ball x₀ ρ) (k+3) α ρ (fun x => (h₁ x).1-x) ≤ C*(ε*ρ^2+ε^2)) ∧
      (∀ x ∈ ball x₀ ρ, ‖(h₁ x).1-x‖ ≤ ρ/40 ∧ ‖(h₀ x).1-x‖ ≤ ρ/40) ∧
      LipschitzOnWith (1/100) (fun x => (h₁ x).1-x) (ball x₀ ρ) ∧
      LipschitzOnWith (1/100) (fun x => (h₀ x).1-x) (ball x₀ ρ) ∧
      ∃ b w : Plane → ℝ, (MemScaledHolder (ball x₀ (ρ/4)) (k+2) α ρ b ∧
          scaledHolderNorm (ball x₀ (ρ/4)) (k+2) α ρ b ≤ C*(ρ^2+ε)) ∧
        (MemScaledHolder (ball x₀ (ρ/4)) (k+1) α ρ w ∧
          scaledHolderNorm (ball x₀ (ρ/4)) (k+1) α ρ w ≤ C*ε^2) ∧
        ∀ y ∈ ball x₀ (ρ/4), (∃ x ∈ ball x₀ ρ, h₀ x = (y,b y)) ∧
          ∃ x ∈ ball x₀ ρ, h₁ x = (y,b y+v y+w y) := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hexp⟩ := patch_expansion_order k hk half ha ha1 hK hr₀
  have q1 : (1/100 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  obtain ⟨P₁,hP₁,pull₁⟩ := uniform_covered_residual_pullback (E := Plane) (G := Plane) (k+1) (M := 1)
    ha ha1 (by norm_num) q1
  obtain ⟨P₂,hP₂,pull₂⟩ := uniform_covered_residual_pullback (E := Plane) (G := Plane × ℝ) (k+1) (M := 1)
    ha ha1 (by norm_num) q1
  obtain ⟨P₃,hP₃,pull₃⟩ := uniform_covered_residual_pullback (E := Plane) (G := ℝ) (k+1) (M := 1)
    ha ha1 (by norm_num) q1
  obtain ⟨P₄,hP₄,pull₄⟩ := uniform_covered_residual_pullback (E := Plane) (G := ℝ) k (M := 1)
    ha ha1 (by norm_num) q1
  obtain ⟨A,hA,shift⟩ := scaled_field_shift_norm (k+1) α 2 (by norm_num)
  -- the constants of the successive steps
  let L₁ := 6*P₁*C₁
  let L₂ := 3*P₂*C₁
  let L₃ := 3*P₃*C₁
  have hL₁ : 0 ≤ L₁ := by unfold L₁; positivity
  have hL₂ : 0 ≤ L₂ := by unfold L₂; positivity
  have hL₃ : 0 ≤ L₃ := by unfold L₃; positivity
  let G := 2*A*L₃*L₂+3*A*L₁+3*A*L₂+3*L₂
  have hG : 0 ≤ G := by unfold G; positivity
  let δ := min (min δ₁ 1) (1/(1000*(C₁+L₁+L₂+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have l₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : δ*(1000*(C₁+L₁+L₂+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have c₁ : C₁*δ ≤ 1/1000 := by nlinarith [mul_nonneg hδ.le hL₁,mul_nonneg hδ.le hL₂]
  have c₂ : L₁*δ ≤ 1/1000 := by nlinarith [mul_nonneg hδ.le hC₁,mul_nonneg hδ.le hL₂]
  have c₃ : L₂*δ ≤ 1/1000 := by nlinarith [mul_nonneg hδ.le hC₁,mul_nonneg hδ.le hL₁]
  have c₄ : δ ≤ 1/1000 := by
    nlinarith [mul_nonneg hδ.le hC₁,mul_nonneg hδ.le hL₁,mul_nonneg hδ.le hL₂]
  refine ⟨δ,C₁+L₃+P₄*G,hδ,by positivity,?_⟩
  intro B m v x₀ ρ ε hB hρ hρδ hε hεδ hm hx hv hvn h₁ h₀
  have hρ1 : ρ ≤ 1 := by linarith
  have ερ : ε ≤ ρ/1000 := hεδ.trans (by nlinarith)
  have εδ : ε ≤ δ := hεδ.trans (by nlinarith)
  let T := ball (0:Plane) ρ
  have hT : IsOpen T := isOpen_ball
  have cT : Convex ℝ T := convex_ball _ _
  let u := fun s => v (x₀+s)
  have hu : MemScaledHolder T (k+3) α ρ u := by
    have := (memScaledHolder_translation_iff (ball x₀ ρ) v x₀ (k+3) α ρ).mpr hv
    rwa [translate_ball] at this
  have hun : scaledHolderNorm T (k+3) α ρ u ≤ ε := by
    have := scaledHolderNorm_translation (ball x₀ ρ) v x₀ (k+3) α ρ hv
    rw [translate_ball] at this
    exact this.trans_le hvn
  obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨e₁,e₂⟩,z₁,z₂⟩ := hexp B m v x₀ ρ ε hB hρ (hρδ.trans l₁) hε
    (εδ.trans l₁) hm hx hu hun
  let β := C₁*(ε*ρ^2+ε^2)
  have ε2 : 0 ≤ ε^2 := sq_nonneg ε
  have ερ' : ε ≤ ρ := ερ.trans (by linarith)
  have small : ε*ρ^2+ε^2 ≤ 2*ε*ρ := Arith.small hε hρ hρ1 ερ'
  have small' : ε*ρ^2+ε^2 ≤ 2*ε*(δ*ρ) := Arith.small' hε hρ hρδ hεδ
  have β0 : 0 ≤ β := by unfold β; positivity
  have βρ : β ≤ ρ/400 := Arith.beta hC₁ hρ small (Arith.prod_le hC₁ εδ c₁)
  let d₁ : Plane → Plane := fun s => (h₁ (x₀+s)).1-(x₀+s)
  let d₀ : Plane → Plane := fun s => (h₀ (x₀+s)).1-(x₀+s)
  let e : Plane → Plane × ℝ := fun s => h₁ (x₀+s)-h₀ (x₀+s)-(0,v (x₀+s))
  let z : Plane → ℝ := fun s => (h₀ (x₀+s)).2
  change MemScaledHolder T (k+3) α ρ d₁ at a₁
  change scaledHolderNorm T (k+3) α ρ d₁ ≤ β at a₂
  change MemScaledHolder T (k+3) α ρ d₀ at b₁
  change scaledHolderNorm T (k+3) α ρ d₀ ≤ β at b₂
  change MemScaledHolder T (k+3) α ρ e at e₁
  change scaledHolderNorm T (k+3) α ρ e ≤ C₁*ε^2 at e₂
  change MemScaledHolder T (k+3) α ρ z at z₁
  change scaledHolderNorm T (k+3) α ρ z ≤ C₁*(ρ^2+ε) at z₂
  obtain ⟨s₁,lip₁⟩ := small_displacement (by omega) cT hT a₁ a₂ (by linarith)
  obtain ⟨s₀,lip₀⟩ := small_displacement (by omega) cT hT b₁ b₂ (by linarith)
  have mv {x : Plane} {q : ℝ} (hx' : x ∈ ball x₀ q) : x-x₀ ∈ ball (0:Plane) q ∧ x₀+(x-x₀) = x := by
    refine ⟨?_,by abel⟩
    rw [mem_ball_zero_iff,← dist_eq_norm]; exact hx'
  have vm {s : Plane} {q : ℝ} (hs : s ∈ ball (0:Plane) q) : x₀+s ∈ ball x₀ q := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; simpa using hs
  -- the first inverse
  let p : Plane → Plane := invFunOn (fun x => x+d₀ x) T
  let R := 9*ρ/10
  have hR : 0 < R := by unfold R; positivity
  have hRρ : R < ρ := by unfold R; linarith
  let W := ball (0:Plane) (3*ρ/4)
  have hW : IsOpen W := isOpen_ball
  have cW : Convex ℝ W := convex_ball _ _
  have WT : W ⊆ T := ball_subset_ball (by linarith)
  obtain ⟨cov,inv⟩ := displaced_inverse hR hRρ s₀ lip₀
  have Wb : W ⊆ ball (0:Plane) (99/100*R-β) := ball_subset_ball (by unfold R; linarith)
  have cl : closedBall (0:Plane) R ⊆ T := closedBall_subset_ball hRρ
  have sm₀ : ∀ x ∈ T, ContDiffAt ℝ (k+3) d₀ x := fun x hx => by
    exact_mod_cast b₁.2.2.2.1.contDiffAt (hT.mem_nhds hx)
  have b₅ := scaledHolder_open_lower cT hT b₁ (by omega : k+2 ≤ k+3) ball_diam
  have e₅ := scaledHolder_open_lower cT hT e₁ (by omega : k+2 ≤ k+3) ball_diam
  have z₅ := scaledHolder_open_lower cT hT z₁ (by omega : k+2 ≤ k+3) ball_diam
  have u₅ := scaledHolder_open_lower cT hT hu (by omega : k+2 ≤ k+3) ball_diam
  have dN : scaledHolderNorm T (k+3) α ρ d₀ ≤ 1*ρ := b₂.trans (by linarith)
  have res {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {c : ℝ}
      (h : MemScaledHolder (ball (d₀ 0) ((1-((1/100 : ℝ≥0) : ℝ))*R)) (k+2) α ρ f ∧
        scaledHolderNorm (ball (d₀ 0) ((1-((1/100 : ℝ≥0) : ℝ))*R)) (k+2) α ρ f ≤ c) :
      MemScaledHolder W (k+2) α ρ f ∧ scaledHolderNorm W (k+2) α ρ f ≤ c :=
    ⟨h.1.restrict_open hW isOpen_ball (Wb.trans cov),
      (scaledHolderNorm_restrict_le hW isOpen_ball (Wb.trans cov) h.1).trans h.2⟩
  obtain ⟨i₁,i₂⟩ := res (pull₁ hT d₀ d₀ hR hRρ.le cl b₁ dN lip₀ sm₀ b₅.1)
  obtain ⟨j₁,j₂⟩ := res (pull₂ hT d₀ e hR hRρ.le cl b₁ dN lip₀ sm₀ e₅.1)
  obtain ⟨k₁,k₂⟩ := res (pull₃ hT d₀ z hR hRρ.le cl b₁ dN lip₀ sm₀ z₅.1)
  change MemScaledHolder W (k+2) α ρ (d₀ ∘ p) at i₁
  change scaledHolderNorm W (k+2) α ρ (d₀ ∘ p) ≤ _ at i₂
  change MemScaledHolder W (k+2) α ρ (e ∘ p) at j₁
  change scaledHolderNorm W (k+2) α ρ (e ∘ p) ≤ _ at j₂
  change MemScaledHolder W (k+2) α ρ (z ∘ p) at k₁
  change scaledHolderNorm W (k+2) α ρ (z ∘ p) ≤ _ at k₂
  have pT (y) (hy : y ∈ W) : p y ∈ T ∧ p y+d₀ (p y) = y := inv y (Wb hy)
  have hi : scaledHolderNorm W (k+2) α ρ (d₀ ∘ p) ≤ L₁*ε*(ρ*δ) := by
    refine i₂.trans ((mul_le_mul_of_nonneg_left b₅.2 hP₁).trans ?_)
    have : β ≤ C₁*(2*ε*(δ*ρ)) := mul_le_mul_of_nonneg_left small' hC₁
    calc P₁*(3*scaledHolderNorm T (k+3) α ρ d₀) ≤ P₁*(3*(C₁*(2*ε*(δ*ρ)))) := by
          gcongr; exact b₂.trans this
      _ = _ := by unfold L₁; ring
  -- sharper form of the same bound
  have hi' : scaledHolderNorm W (k+2) α ρ (d₀ ∘ p) ≤ 3*P₁*β := by
    refine i₂.trans ((mul_le_mul_of_nonneg_left b₅.2 hP₁).trans ?_)
    calc P₁*(3*scaledHolderNorm T (k+3) α ρ d₀) ≤ P₁*(3*β) := by gcongr
      _ = _ := by ring
  have hj : scaledHolderNorm W (k+2) α ρ (e ∘ p) ≤ L₂*ε^2 := by
    refine j₂.trans ((mul_le_mul_of_nonneg_left e₅.2 hP₂).trans ?_)
    calc P₂*(3*scaledHolderNorm T (k+3) α ρ e) ≤ P₂*(3*(C₁*ε^2)) := by gcongr
      _ = _ := by unfold L₂; ring
  have hk : scaledHolderNorm W (k+2) α ρ (z ∘ p) ≤ L₃*(ρ^2+ε) := by
    refine k₂.trans ((mul_le_mul_of_nonneg_left z₅.2 hP₃).trans ?_)
    calc P₃*(3*scaledHolderNorm T (k+3) α ρ z) ≤ P₃*(3*(C₁*(ρ^2+ε))) := by gcongr
      _ = _ := by unfold L₃; ring
  -- the second displacement
  let g : Plane → Plane := fun y => (e (p y)).1
  have g₁ : MemScaledHolder W (k+2) α ρ g :=
    memScaledHolder_linear_post hW.uniqueDiffOn (ContinuousLinearMap.fst ℝ Plane ℝ) j₁
  have g₂ : scaledHolderNorm W (k+2) α ρ g ≤ L₂*ε^2 := by
    refine (scaledHolderNorm_linear_post_le hW.uniqueDiffOn (ContinuousLinearMap.fst ℝ Plane ℝ)
      j₁).trans (le_trans ?_ hj)
    exact mul_le_of_le_one_left (scaledHolderNorm_nonneg _ _ _ _ _)
      (ContinuousLinearMap.norm_fst_le ℝ Plane ℝ)
  have t₁ : MemScaledHolder W (k+2) α ρ (fun y => (e (p y)).2) :=
    memScaledHolder_linear_post hW.uniqueDiffOn (ContinuousLinearMap.snd ℝ Plane ℝ) j₁
  have t₂ : scaledHolderNorm W (k+2) α ρ (fun y => (e (p y)).2) ≤ L₂*ε^2 := by
    refine (scaledHolderNorm_linear_post_le hW.uniqueDiffOn (ContinuousLinearMap.snd ℝ Plane ℝ)
      j₁).trans (le_trans ?_ hj)
    exact mul_le_of_le_one_left (scaledHolderNorm_nonneg _ _ _ _ _)
      (ContinuousLinearMap.norm_snd_le ℝ Plane ℝ)
  have Lε : L₂*ε ≤ 1/1000 := (mul_le_mul_of_nonneg_left εδ hL₂).trans c₃
  have Lε2 : L₂*ε^2 ≤ ρ/1000 := Arith.square hε.le ερ' Lε
  let V := ball (0:Plane) (ρ/2)
  have hV : IsOpen V := isOpen_ball
  have cV : Convex ℝ V := convex_ball _ _
  have VW : V ⊆ W := ball_subset_ball (by linarith)
  have dV : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ 2*ρ := fun x hx y hy =>
    ball_diam x (WT (VW hx)) y (WT (VW hy))
  have dW : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ 2*ρ := fun x hx y hy => ball_diam x (WT hx) y (WT hy)
  have idV := scaledHolder_id_bound hV (k+2) ha ha1 hρ hρ.le (fun x hx => by
    have : ‖x‖ < ρ/2 := by simpa [V] using hx
    linarith)
  have idn : scaledHolderNorm V (k+2) α ρ (id : Plane → Plane) ≤ 2*ρ := by
    have := idV.2; norm_num at this; linarith
  have rV {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {c : ℝ}
      (m : MemScaledHolder W (k+2) α ρ f) (n : scaledHolderNorm W (k+2) α ρ f ≤ c) :
      MemScaledHolder V (k+2) α ρ f ∧ scaledHolderNorm V (k+2) α ρ f ≤ c :=
    ⟨m.restrict_open hV hW VW,(scaledHolderNorm_restrict_le hV hW VW m).trans n⟩
  have ptw {f : Plane → Plane} {c : ℝ} (m : MemScaledHolder W (k+2) α ρ f)
      (n : scaledHolderNorm W (k+2) α ρ f ≤ c) (y) (hy : y ∈ W) : ‖f y‖ ≤ c := by
    have := scaled_field_iteratedFDeriv_bound hW m n (j := 0) (by omega) y hy
    rwa [norm_iteratedFDeriv_zero,pow_zero,div_one] at this
  have stay {f : Plane → Plane} {c : ℝ} (m : MemScaledHolder W (k+2) α ρ f)
      (n : scaledHolderNorm W (k+2) α ρ f ≤ c) (hc : c ≤ ρ/4) : ∀ x ∈ V, ∀ y ∈ V, x+f y ∈ W := by
    intro x hx y hy
    have h₁ := ptw m n y (VW hy)
    have h₂ := norm_add_le x (f y)
    have h₃ : ‖x‖ < ρ/2 := by simpa [V] using hx
    exact mem_ball_zero_iff.mpr (by linarith)
  -- the three differences
  have ηg : L₂*ε^2/ρ*ρ = L₂*ε^2 := by field_simp
  have ηg1 : L₂*ε^2/ρ ≤ 1/3 := by rw [div_le_iff₀ hρ]; linarith
  have ηg0 : 0 ≤ L₂*ε^2/ρ := by positivity
  have r₁ := rV g₁ g₂
  have D₁ := shift (z ∘ p) g (ε := L₃*(ρ^2+ε)) (η := L₂*ε^2/ρ) cV hV cW hW k₁ hk r₁.1
    (by rw [ηg]; exact r₁.2) idV.1 idn (by positivity) ηg0 ηg1 VW
    (stay g₁ g₂ (by linarith)) dV dW
  have uW := u₅.1.restrict_open hW hT WT
  have uWn : scaledHolderNorm W (k+2) α ρ u ≤ 3*ε :=
    (scaledHolderNorm_restrict_le hW hT WT u₅.1).trans (u₅.2.trans (by linarith))
  have D₂ := shift u g (ε := 3*ε) (η := L₂*ε^2/ρ) cV hV cW hW uW uWn r₁.1
    (by rw [ηg]; exact r₁.2) idV.1 idn (by positivity) ηg0 ηg1 VW
    (stay g₁ g₂ (by linarith)) dV dW
  let f₀ : Plane → Plane := (-1:ℝ) • (d₀ ∘ p)
  have f₁ : MemScaledHolder W (k+2) α ρ f₀ := i₁.const_smul hW.uniqueDiffOn (-1)
  have f₂ : scaledHolderNorm W (k+2) α ρ f₀ ≤ 3*P₁*β := by
    unfold f₀
    rw [scaledHolderNorm_smul W hW.uniqueDiffOn i₁]
    norm_num; exact hi'
  have P₁β : 3*P₁*β ≤ L₁*ε*ρ := by
    have : β ≤ C₁*(2*ε*ρ) := mul_le_mul_of_nonneg_left small hC₁
    calc 3*P₁*β ≤ 3*P₁*(C₁*(2*ε*ρ)) := by gcongr
      _ = _ := by unfold L₁; ring
  have L₁ε : L₁*ε ≤ 1/1000 := (mul_le_mul_of_nonneg_left εδ hL₁).trans c₂
  have f₃ : 3*P₁*β ≤ ρ/4 := P₁β.trans (Arith.quarter hρ L₁ε)
  have r₂ := rV f₁ f₂
  -- the displacement of the old coordinates over `ρ`
  have βε : 3*P₁*β/ρ*ε ≤ L₁*ε^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hρ]
    calc 3*P₁*β*ε ≤ L₁*ε*ρ*ε := mul_le_mul_of_nonneg_right P₁β hε.le
      _ = _ := by ring
  have D₃ := shift u f₀ (ε := 3*ε) (η := 3*P₁*β/ρ) cV hV cW hW uW uWn r₂.1
    (by rw [div_mul_cancel₀ _ hρ.ne']; exact r₂.2) idV.1 idn (by positivity) (by positivity)
    (by rw [div_le_iff₀ hρ]; linarith) VW (stay f₁ f₂ f₃) dV dW
  have r₃ := rV t₁ t₂
  have D₄ := scaledHolder_open_lower cV hV r₃.1 (by omega : k+1 ≤ k+2) dV
  -- the residual before the second change of variables
  let f : Plane → ℝ := fun y => ((-1:ℝ) • fun y => (z ∘ p) (y+g y)-(z ∘ p) y) y+
    ((-1:ℝ) • fun y => u (y+g y)-u y) y+((fun y => u (y+f₀ y)-u y) y+(e (p y)).2)
  have uV := hV.uniqueDiffOn (𝕜 := ℝ)
  have q₁ := D₁.1.const_smul uV (-1)
  have q₂ := D₂.1.const_smul uV (-1)
  have q₃ := q₁.add q₂ uV
  have q₄ := D₃.1.add D₄.1 uV
  have hf : MemScaledHolder V (k+1) α ρ f := q₃.add q₄ uV
  have hfn : scaledHolderNorm V (k+1) α ρ f ≤ G*ε^2 := by
    refine (scaledHolderNorm_add_le uV q₃ q₄).trans ((add_le_add (scaledHolderNorm_add_le uV q₁ q₂)
      (scaledHolderNorm_add_le uV D₃.1 D₄.1)).trans ?_)
    rw [scaledHolderNorm_smul V uV D₁.1,scaledHolderNorm_smul V uV D₂.1]
    norm_num only [norm_neg,norm_one,one_mul]
    have w₁ : A*(L₃*(ρ^2+ε))*(L₂*ε^2/ρ) ≤ 2*A*L₃*L₂*ε^2 := by
      have : (ρ^2+ε)*(ε^2/ρ) ≤ 2*ε^2 := Arith.first hρ hρ1 ερ'
      calc _ = A*L₃*L₂*((ρ^2+ε)*(ε^2/ρ)) := by ring
        _ ≤ A*L₃*L₂*(2*ε^2) := by gcongr
        _ = _ := by ring
    have w₂ : A*(3*ε)*(L₂*ε^2/ρ) ≤ 3*A*L₂*ε^2 := by
      have : ε*(ε^2/ρ) ≤ ε^2 := Arith.second hρ ερ'
      calc _ = 3*A*L₂*(ε*(ε^2/ρ)) := by ring
        _ ≤ _ := by gcongr
    have w₃ : A*(3*ε)*(3*P₁*β/ρ) ≤ 3*A*L₁*ε^2 := by
      calc _ = 3*A*(3*P₁*β/ρ*ε) := by ring
        _ ≤ 3*A*(L₁*ε^2) := by gcongr
        _ = _ := by ring
    have w₄ := D₄.2.trans (mul_le_mul_of_nonneg_left r₃.2 (by norm_num : (0:ℝ) ≤ 3))
    unfold G
    linarith [D₁.2,D₂.2,D₃.2]
  -- the second inverse
  obtain ⟨sg,lipg⟩ := small_displacement (by omega) cV hV r₁.1 r₁.2 (by linarith)
  let R' := 9*ρ/20
  have hR' : 0 < R' := by unfold R'; positivity
  have hRρ' : R' < ρ/2 := by unfold R'; linarith
  obtain ⟨cov',inv'⟩ := displaced_inverse hR' hRρ' sg lipg
  let p' : Plane → Plane := invFunOn (fun x => x+g x) V
  have fin := pull₄ hV g f hR' (by unfold R'; linarith : R' ≤ ρ) (closedBall_subset_ball hRρ') r₁.1
    (by linarith [r₁.2]) lipg (fun x hx => by
      exact_mod_cast r₁.1.2.2.2.1.contDiffAt (hV.mem_nhds hx)) hf
  let Q := ball (0:Plane) (ρ/4)
  have hQ : IsOpen Q := isOpen_ball
  have Qb : Q ⊆ ball (0:Plane) (99/100*R'-L₂*ε^2) := ball_subset_ball (by unfold R'; linarith)
  have QW : Q ⊆ W := ball_subset_ball (by linarith)
  have back {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : Plane → F}
      (m : MemScaledHolder Q k α ρ f) :
      MemScaledHolder (ball x₀ (ρ/4)) k α ρ (fun y => f (y-x₀)) ∧
        scaledHolderNorm (ball x₀ (ρ/4)) k α ρ (fun y => f (y-x₀)) = scaledHolderNorm Q k α ρ f := by
    have e₁ : (fun s => (fun y => f (y-x₀)) (x₀+s)) = f := by funext s; simp
    have t₁ := memScaledHolder_translation_iff (ball x₀ (ρ/4)) (fun y => f (y-x₀)) x₀ k α ρ
    rw [translate_ball,e₁] at t₁
    have m' := t₁.mp m
    have t₂ := scaledHolderNorm_translation (ball x₀ (ρ/4)) (fun y => f (y-x₀)) x₀ k α ρ m'
    rw [translate_ball,e₁] at t₂
    exact ⟨m',t₂.symm⟩
  have bk := back (k₁.restrict_open hQ hW QW)
  have fk := back (fin.1.restrict_open hQ isOpen_ball (Qb.trans cov'))
  have C0 : 0 ≤ P₄*G := by positivity
  have tr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
      (m : MemScaledHolder T (k+3) α ρ (fun s => f (x₀+s))) : MemScaledHolder (ball x₀ ρ) (k+3) α ρ f ∧
        scaledHolderNorm T (k+3) α ρ (fun s => f (x₀+s)) = scaledHolderNorm (ball x₀ ρ) (k+3) α ρ f := by
    have t := memScaledHolder_translation_iff (ball x₀ ρ) f x₀ (k+3) α ρ
    rw [translate_ball] at t
    have t₂ := scaledHolderNorm_translation (ball x₀ ρ) f x₀ (k+3) α ρ (t.mp m)
    rw [translate_ball] at t₂
    exact ⟨t.mp m,t₂⟩
  have lipT {f : Plane → Plane} (h : LipschitzOnWith (1/100) (fun s => f (x₀+s)) T) :
      LipschitzOnWith (1/100) f (ball x₀ ρ) := by
    intro x hx y hy
    have := h (mv hx).1 (mv hy).1
    simp only [(mv hx).2,(mv hy).2] at this
    simpa [edist_dist,dist_eq_norm] using this
  have tr₁ := tr (f := fun x => (h₁ x).1-x) a₁
  refine ⟨⟨tr₁.1,?_⟩,fun x hx => ?_,lipT (f := fun x => (h₁ x).1-x) lip₁,
    lipT (f := fun x => (h₀ x).1-x) lip₀,fun y => (z ∘ p) (y-x₀),fun y => (f ∘ p') (y-x₀),
    ⟨bk.1,?_⟩,⟨fk.1,?_⟩,fun y hy => ⟨?_,?_⟩⟩
  · rw [← tr₁.2]
    exact a₂.trans (Arith.sum₁ hL₃ C0 (by positivity))
  · have h₁ := s₁ _ (mv hx).1
    have h₂ := s₀ _ (mv hx).1
    simp only [d₁,d₀,(mv hx).2] at h₁ h₂
    exact ⟨h₁.trans (by linarith),h₂.trans (by linarith)⟩
  · rw [bk.2]
    exact ((scaledHolderNorm_restrict_le hQ hW QW k₁).trans hk).trans
      (Arith.sum₂ hC₁ C0 (by positivity))
  · rw [fk.2]
    refine ((scaledHolderNorm_restrict_le hQ isOpen_ball (Qb.trans cov') fin.1).trans fin.2).trans ?_
    calc _ ≤ P₄*(G*ε^2) := mul_le_mul_of_nonneg_left hfn hP₄
      _ = P₄*G*ε^2 := by ring
      _ ≤ _ := Arith.sum₃ hC₁ hL₃ ε2
  · have yQ := (mv hy).1
    obtain ⟨h₂,h₃⟩ := pT _ (QW yQ)
    refine ⟨x₀+p (y-x₀),vm h₂,Prod.ext ?_ rfl⟩
    have : (h₀ (x₀+p (y-x₀))).1 = x₀+(p (y-x₀)+d₀ (p (y-x₀))) := by simp only [d₀]; abel
    rw [this,h₃,(mv hy).2]
  · have yQ := (mv hy).1
    obtain ⟨h₂,h₃⟩ := inv' _ (Qb yQ)
    change p' (y-x₀) ∈ V at h₂
    change p' (y-x₀)+g (p' (y-x₀)) = y-x₀ at h₃
    set y' := p' (y-x₀) with hy'
    obtain ⟨h₄,h₅⟩ := pT _ (VW h₂)
    refine ⟨x₀+p y',vm h₄,?_⟩
    have split : h₁ (x₀+p y') = h₀ (x₀+p y')+(0,u (p y'))+e (p y') := by simp only [e,u]; abel
    have hor : (h₀ (x₀+p y')).1 = x₀+y' := by
      have : (h₀ (x₀+p y')).1 = x₀+(p y'+d₀ (p y')) := by simp only [d₀]; abel
      rw [this,h₅]
    have pf : y'+f₀ y' = p y' := by
      have : f₀ y' = -d₀ (p y') := by simp [f₀]
      rw [this]; nth_rewrite 1 [← h₅]; abel
    refine Prod.ext ?_ ?_
    · rw [split,Prod.fst_add,Prod.fst_add,hor,add_zero]
      change x₀+y'+g y' = y
      rw [add_assoc,h₃,(mv hy).2]
    · rw [split,Prod.snd_add,Prod.snd_add]
      change z (p y')+u (p y')+(e (p y')).2 = (z ∘ p) (y-x₀)+v y+f y'
      have vy : v y = u (y-x₀) := by simp only [u,(mv hy).2]
      simp only [f,Pi.smul_apply,smul_eq_mul]
      rw [h₃,pf,vy]
      simp only [Function.comp_apply]
      ring


end SteklovLean.Realization.Finite.Recenter
