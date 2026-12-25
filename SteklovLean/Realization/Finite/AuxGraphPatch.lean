module

public import SteklovLean.Realization.Finite.AuxGraphChart
public import SteklovLean.Realization.Finite.ExactGraphCoordinates
public import SteklovLean.Realization.Finite.ExactGraphCovered
public import SteklovLean.Realization.Finite.ScaledHolderTranslation
public import SteklovLean.Realization.Finite.ScaledIdentityNorm
public import SteklovLean.Realization.Finite.ScaledOpenRestriction

@[expose] public section

/-!
# Vertical and auxiliary normal graphs on one patch

Over a smooth base with vanishing value and slope at the centre, the auxiliary normal graph of the
normal scalar of `v` is, over the horizontal coordinates, the vertical graph of `v+w` with `w`
quadratically small in the scaled norm.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.AuxGraph
open ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A base graph with `n` bounded derivatives on the disc of radius `r₀`, flat at the centre. -/
structure BaseJets (n : ℕ) (K r₀ : ℝ) (B : Plane → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ B (ball 0 r₀)
  bound : ∀ j ≤ n, ∀ x ∈ ball (0:Plane) r₀, ‖iteratedFDeriv ℝ j B x‖ ≤ K
  value : B 0 = 0
  slope : fderiv ℝ B 0 = 0


/-- The gradient of a function on the plane. -/
def grad (B : Plane → ℝ) (x : Plane) : Plane := (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ B x)

theorem grad_spec (B : Plane → ℝ) (x : Plane) : fderiv ℝ B x = innerSL ℝ (grad B x) :=
  ((InnerProductSpace.toDual ℝ Plane).apply_symm_apply (fderiv ℝ B x)).symm

/-- The gradient as a real linear isometry. -/
def gradL : (Plane →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Plane where
  toFun f := (InnerProductSpace.toDual ℝ Plane).symm f
  invFun x := InnerProductSpace.toDual ℝ Plane x
  map_add' := by simp
  map_smul' := by simp
  left_inv f := by simp
  right_inv x := by simp
  norm_map' f := by simp

namespace BaseJets
variable {n : ℕ} {K r₀ : ℝ} {B : Plane → ℝ}

theorem nonneg (h : BaseJets n K r₀ B) (hr : 0 < r₀) : 0 ≤ K :=
  (norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) 0 (mem_ball_self hr))

theorem first (h : BaseJets n K r₀ B) {x : Plane} (hx : x ∈ ball (0:Plane) r₀)
    (hn : 2 ≤ n := by omega) : ‖fderiv ℝ B x‖ ≤ K*‖x‖ := by
  have hr : 0 < r₀ := (norm_nonneg x).trans_lt (by simpa using hx)
  have := (convex_ball (0:Plane) r₀).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ B)
    (fun y hy => ((h.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 1)
      (by simp)).differentiableAt (by simp))
    (fun y hy => by
      have := h.bound 2 hn y hy
      rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at this) (mem_ball_self hr) hx
  rwa [h.slope,sub_zero,sub_zero] at this

theorem zeroth (h : BaseJets n K r₀ B) {x : Plane} (hx : x ∈ ball (0:Plane) r₀)
    (hn : 2 ≤ n := by omega) : |B x| ≤ K*‖x‖^2 := by
  have hr : 0 < r₀ := (norm_nonneg x).trans_lt (by simpa using hx)
  have hx' : ‖x‖ < r₀ := by simpa using hx
  have := (convex_closedBall (0:Plane) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (f := B)
    (C := K*‖x‖) (fun y hy => (h.smooth.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball hx' hy))).differentiableAt (by simp))
    (fun y hy => (h.first (closedBall_subset_ball hx' hy)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hy) (h.nonneg hr)))
    (mem_closedBall_self (norm_nonneg x)) (by simp : x ∈ closedBall (0:Plane) ‖x‖)
  rw [h.value,sub_zero,sub_zero,Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by ring))
end BaseJets

/-- A base graph whose value and slope at the centre are at most `σ`. -/
structure NearJets (n : ℕ) (K r₀ σ : ℝ) (B : Plane → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ B (ball 0 r₀)
  bound : ∀ j ≤ n, ∀ x ∈ ball (0:Plane) r₀, ‖iteratedFDeriv ℝ j B x‖ ≤ K
  value : |B 0| ≤ σ
  slope : ‖fderiv ℝ B 0‖ ≤ σ

theorem BaseJets.near {n : ℕ} {K r₀ : ℝ} {B : Plane → ℝ} (h : BaseJets n K r₀ B) :
    NearJets n K r₀ 0 B :=
  ⟨h.smooth,h.bound,by rw [h.value,abs_zero],by rw [h.slope,norm_zero]⟩

namespace NearJets
variable {n : ℕ} {K r₀ σ : ℝ} {B : Plane → ℝ}

theorem nonneg (h : NearJets n K r₀ σ B) (hr : 0 < r₀) : 0 ≤ K :=
  (norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) 0 (mem_ball_self hr))

theorem size (h : NearJets n K r₀ σ B) : 0 ≤ σ := (abs_nonneg _).trans h.value

theorem first (h : NearJets n K r₀ σ B) {x : Plane} (hx : x ∈ ball (0:Plane) r₀)
    (hn : 2 ≤ n := by omega) : ‖fderiv ℝ B x‖ ≤ K*‖x‖+σ := by
  have hr : 0 < r₀ := (norm_nonneg x).trans_lt (by simpa using hx)
  have := (convex_ball (0:Plane) r₀).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ B)
    (fun y hy => ((h.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 1)
      (by simp)).differentiableAt (by simp))
    (fun y hy => by
      have := h.bound 2 hn y hy
      rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at this) (mem_ball_self hr) hx
  rw [sub_zero] at this
  have t := norm_add_le (fderiv ℝ B x-fderiv ℝ B 0) (fderiv ℝ B 0)
  rw [sub_add_cancel] at t
  linarith [h.slope]

theorem zeroth (h : NearJets n K r₀ σ B) {x : Plane} (hx : x ∈ ball (0:Plane) r₀)
    (hn : 2 ≤ n := by omega) : |B x| ≤ K*‖x‖^2+σ*(1+‖x‖) := by
  have hr : 0 < r₀ := (norm_nonneg x).trans_lt (by simpa using hx)
  have hx' : ‖x‖ < r₀ := by simpa using hx
  have := (convex_closedBall (0:Plane) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (f := B)
    (C := K*‖x‖+σ) (fun y hy => (h.smooth.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball hx' hy))).differentiableAt (by simp))
    (fun y hy => (h.first (closedBall_subset_ball hx' hy)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (by simpa using hy) (h.nonneg hr)) σ))
    (mem_closedBall_self (norm_nonneg x)) (by simp : x ∈ closedBall (0:Plane) ‖x‖)
  rw [sub_zero,Real.norm_eq_abs] at this
  have t := abs_add_le (B x-B 0) (B 0)
  rw [sub_add_cancel] at t
  nlinarith [h.value]
end NearJets

theorem ball_diam {ρ : ℝ} {x₀ : Plane} : ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ, dist x y ≤ 2*ρ :=
  fun x hx y hy => (dist_triangle_right x y x₀).trans (by linarith [mem_ball.mp hx,mem_ball.mp hy])

/-- The scaled norms of the translated base and of its gradient on a patch. -/
theorem base_norms_order (k : ℕ) (hk : k ≤ 3) {α K r₀ ρ : ℝ} (ha : 0 < α) (ha1 : α < 1) {B : Plane → ℝ} (h : BaseJets (k+5) K r₀ B)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {x₀ : Plane} (hx : ‖x₀‖ ≤ 8*ρ) (hr : 9*ρ ≤ r₀) :
    (MemScaledHolder (ball 0 ρ) (k+4) α ρ (fun s => B (x₀+s)) ∧
      scaledHolderNorm (ball 0 ρ) (k+4) α ρ (fun s => B (x₀+s)) ≤ 810*K*ρ^2) ∧
    MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => grad B (x₀+s)) ∧
      scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => grad B (x₀+s)) ≤ 81*K*ρ := by
  have K0 := h.nonneg (by linarith)
  have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
  have hn (s) (hs : s ∈ ball (0:Plane) ρ) : ‖x₀+s‖ ≤ 9*ρ ∧ x₀+s ∈ ball (0:Plane) r₀ := by
    have h₁ := norm_add_le x₀ s
    have h₂ : ‖s‖ < ρ := by simpa using hs
    exact ⟨by linarith,by rw [mem_ball_zero_iff]; linarith⟩
  have sm (s) (hs : s ∈ ball (0:Plane) ρ) : ContDiffAt ℝ ∞ B (x₀+s) :=
    h.smooth.contDiffAt (isOpen_ball.mem_nhds (hn s hs).2)
  have two : (2:ℝ)^(1-α) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-α ≤ 1 by linarith)
  have pw {j : ℕ} (hj : 2 ≤ j) : ρ^j ≤ ρ^2 := pow_le_pow_of_le_one hρ.le hρ1 hj
  have hρ2 : ρ^2 ≤ ρ := by nlinarith
  constructor
  · obtain ⟨m,n⟩ := scaled_holder_from_jets_uniform (k := k+4) (convex_ball (0:Plane) ρ) isOpen_ball
      (u := fun s => B (x₀+s)) (B := 81*K*ρ^2) ha ha1 hρ (by positivity) ball_diam
      (fun s hs => by
        have := (sm s hs).comp s (by fun_prop : ContDiffAt ℝ ∞ (fun s => x₀+s) s)
        exact_mod_cast (contDiffAt_infty.mp this (k+4+1)).contDiffWithinAt) (by
      intro j hj s hs
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hs,iteratedFDeriv_comp_add_left]
      obtain ⟨l,m⟩ := hn s hs
      rcases j with _|_|j
      · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        exact (h.zeroth m).trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) l 2) K0).trans (le_of_eq (by ring)))
      · rw [zero_add,pow_one,norm_iteratedFDeriv_one]
        have := (h.first m).trans (mul_le_mul_of_nonneg_left l K0)
        nlinarith [mul_le_mul_of_nonneg_left this hρ.le,mul_nonneg K0 (sq_nonneg ρ)]
      · have := mul_le_mul (pw (j := j+1+1) (by omega)) (h.bound (j+1+1) (by omega) _ m)
          (norm_nonneg _) (sq_nonneg ρ)
        nlinarith [mul_nonneg K0 (sq_nonneg ρ)])
    refine ⟨m,n.trans ?_⟩
    have : ((k+4:ℕ):ℝ)+1+(2:ℝ)^(1-α) ≤ 10 := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_right this (show 0 ≤ 81*K*ρ^2 by positivity)).trans
      (le_of_eq (by ring))
  · obtain ⟨m,n⟩ := scaled_holder_from_jets_uniform (k := k+3) (convex_ball (0:Plane) ρ) isOpen_ball
      (u := fun s => grad B (x₀+s)) (B := 9*K*ρ) ha ha1 hρ (by positivity) ball_diam
      (fun s hs => by
        have : ContDiffAt ℝ ∞ (fun s => gradL (fderiv ℝ B (x₀+s))) s :=
          gradL.contDiff.contDiffAt.comp s (((sm s hs).fderiv_right (m := ∞) (by simp)).comp s
            (by fun_prop : ContDiffAt ℝ ∞ (fun s => x₀+s) s))
        exact_mod_cast (contDiffAt_infty.mp this (k+3+1)).contDiffWithinAt) (by
      intro j hj s hs
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hs]
      have e : (fun s => grad B (x₀+s)) = gradL ∘ fun s => fderiv ℝ B (x₀+s) := rfl
      rw [e,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,iteratedFDeriv_comp_add_left]
      obtain ⟨l,m⟩ := hn s hs
      rcases j with _|j
      · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
        exact (h.first m).trans ((mul_le_mul_of_nonneg_left l K0).trans (le_of_eq (by ring)))
      · rw [norm_iteratedFDeriv_fderiv]
        have p : ρ^(j+1) ≤ ρ := by
          simpa using pow_le_pow_of_le_one hρ.le hρ1 (show 1 ≤ j+1 by omega)
        have := mul_le_mul p (h.bound (j+1+1) (by omega) _ m) (norm_nonneg _) hρ.le
        nlinarith [mul_nonneg K0 hρ.le])
    refine ⟨m,n.trans ?_⟩
    have : ((k+3:ℕ):ℝ)+1+(2:ℝ)^(1-α) ≤ 9 := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_right this (show 0 ≤ 9*K*ρ by positivity)).trans
      (le_of_eq (by ring))

/-- The same for a base which is nearly tangent at the centre. -/
theorem base_norms_near (k : ℕ) (hk : k ≤ 3) {α K r₀ σ ρ : ℝ} (ha : 0 < α) (ha1 : α < 1) {B : Plane → ℝ} (h : NearJets (k+5) K r₀ σ B)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/9) {x₀ : Plane} (hx : ‖x₀‖ ≤ 8*ρ) (hr : 9*ρ ≤ r₀) :
    (MemScaledHolder (ball 0 ρ) (k+4) α ρ (fun s => B (x₀+s)) ∧
      scaledHolderNorm (ball 0 ρ) (k+4) α ρ (fun s => B (x₀+s)) ≤ 810*K*ρ^2+20*σ) ∧
    MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => grad B (x₀+s)) ∧
      scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => grad B (x₀+s)) ≤ 81*K*ρ+9*σ := by
  have K0 := h.nonneg (by linarith)
  have σ0 := h.size
  have hρ1' : ρ ≤ 1 := by linarith
  have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
  have hn (s) (hs : s ∈ ball (0:Plane) ρ) : ‖x₀+s‖ ≤ 9*ρ ∧ x₀+s ∈ ball (0:Plane) r₀ := by
    have h₁ := norm_add_le x₀ s
    have h₂ : ‖s‖ < ρ := by simpa using hs
    exact ⟨by linarith,by rw [mem_ball_zero_iff]; linarith⟩
  have sm (s) (hs : s ∈ ball (0:Plane) ρ) : ContDiffAt ℝ ∞ B (x₀+s) :=
    h.smooth.contDiffAt (isOpen_ball.mem_nhds (hn s hs).2)
  have two : (2:ℝ)^(1-α) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-α ≤ 1 by linarith)
  have pw {j : ℕ} (hj : 2 ≤ j) : ρ^j ≤ ρ^2 := pow_le_pow_of_le_one hρ.le hρ1' hj
  have hρ2 : ρ^2 ≤ ρ := by nlinarith
  constructor
  · obtain ⟨m,n⟩ := scaled_holder_from_jets_uniform (k := k+4) (convex_ball (0:Plane) ρ) isOpen_ball
      (u := fun s => B (x₀+s)) (B := 81*K*ρ^2+2*σ) ha ha1 hρ (by positivity) ball_diam
      (fun s hs => by
        have := (sm s hs).comp s (by fun_prop : ContDiffAt ℝ ∞ (fun s => x₀+s) s)
        exact_mod_cast (contDiffAt_infty.mp this (k+4+1)).contDiffWithinAt) (by
      intro j hj s hs
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hs,iteratedFDeriv_comp_add_left]
      obtain ⟨l,m⟩ := hn s hs
      rcases j with _|_|j
      · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
        have t₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) l 2) K0
        have t₂ := mul_le_mul_of_nonneg_left (show 1+‖x₀+s‖ ≤ 2 by linarith) σ0
        linarith [h.zeroth m]
      · rw [zero_add,pow_one,norm_iteratedFDeriv_one]
        have := (h.first m).trans (add_le_add_left (mul_le_mul_of_nonneg_left l K0) σ)
        nlinarith [mul_le_mul_of_nonneg_left this hρ.le,mul_nonneg K0 (sq_nonneg ρ),
          mul_le_mul_of_nonneg_right hρ1' σ0]
      · have := mul_le_mul (pw (j := j+1+1) (by omega)) (h.bound (j+1+1) (by omega) _ m)
          (norm_nonneg _) (sq_nonneg ρ)
        nlinarith [mul_nonneg K0 (sq_nonneg ρ)])
    refine ⟨m,n.trans ?_⟩
    have : ((k+4:ℕ):ℝ)+1+(2:ℝ)^(1-α) ≤ 10 := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_right this (show 0 ≤ 81*K*ρ^2+2*σ by positivity)).trans
      (le_of_eq (by ring))
  · obtain ⟨m,n⟩ := scaled_holder_from_jets_uniform (k := k+3) (convex_ball (0:Plane) ρ) isOpen_ball
      (u := fun s => grad B (x₀+s)) (B := 9*K*ρ+σ) ha ha1 hρ (by positivity) ball_diam
      (fun s hs => by
        have : ContDiffAt ℝ ∞ (fun s => gradL (fderiv ℝ B (x₀+s))) s :=
          gradL.contDiff.contDiffAt.comp s (((sm s hs).fderiv_right (m := ∞) (by simp)).comp s
            (by fun_prop : ContDiffAt ℝ ∞ (fun s => x₀+s) s))
        exact_mod_cast (contDiffAt_infty.mp this (k+3+1)).contDiffWithinAt) (by
      intro j hj s hs
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hs]
      have e : (fun s => grad B (x₀+s)) = gradL ∘ fun s => fderiv ℝ B (x₀+s) := rfl
      rw [e,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,iteratedFDeriv_comp_add_left]
      obtain ⟨l,m⟩ := hn s hs
      rcases j with _|j
      · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
        linarith [h.first m,mul_le_mul_of_nonneg_left l K0]
      · rw [norm_iteratedFDeriv_fderiv]
        have p : ρ^(j+1) ≤ ρ := by
          simpa using pow_le_pow_of_le_one hρ.le hρ1' (show 1 ≤ j+1 by omega)
        have := mul_le_mul p (h.bound (j+1+1) (by omega) _ m) (norm_nonneg _) hρ.le
        nlinarith [mul_nonneg K0 hρ.le])
    refine ⟨m,n.trans ?_⟩
    have : ((k+3:ℕ):ℝ)+1+(2:ℝ)^(1-α) ≤ 9 := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_right this (show 0 ≤ 9*K*ρ+σ by positivity)).trans
      (le_of_eq (by ring))

/-- The facts at one point of the base: the exponential point is unique, and the chart recovers it
from its coordinates. -/
def Exact (half : Bool) (c : Frame) (B v : Plane → ℝ) (x : Plane) : Prop :=
  (∀ y, ExpEndpoint (chart half c (emb x (B x))) (normal half c (emb x (B x)) (grad B x))
      (scalar half (emb x (B x)) (grad B x) (v x)) y ↔ auxPoint half c x (B x) (grad B x) (v x) = y) ∧
    chart half c (emb (coords half c x (B x) (grad B x) (v x)).1
      (coords half c x (B x) (grad B x) (v x)).2) = auxPoint half c x (B x) (grad B x) (v x)

/-- The horizontal and vertical coordinates of the auxiliary graph over the base point `x`. -/
def auxCoords (half : Bool) (c : Frame) (B v : Plane → ℝ) (x : Plane) : Plane × ℝ :=
  coords half c x (B x) (grad B x) (v x)

/-- The quadratic error on a patch, uniformly in the position of the centre. -/
theorem patch_quadratic_near (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : Frame), Centre half c → ∀ (B v : Plane → ℝ) (σ : ℝ), NearJets (k+5) K r₀ σ B →
      ∀ (x₀ : Plane) (ρ ε : ℝ), 0 < ρ → ρ ≤ δ → σ ≤ δ*ρ → ε ≤ δ → ‖x₀‖ ≤ 8*ρ →
      MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => v (x₀+s)) →
      scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => v (x₀+s)) ≤ ε →
      (∀ s ∈ ball (0:Plane) ρ, Exact half c B v (x₀+s) ∧ (ContDiffAt ℝ ∞ v (x₀+s) →
        ContDiffAt ℝ ∞ (auxCoords half c B v) (x₀+s))) ∧
      MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => coords half c (x₀+s) (B (x₀+s)) (grad B (x₀+s))
        (v (x₀+s))-(x₀+s,B (x₀+s))-articleGraphChangeFirstVariation (grad B (x₀+s)) (v (x₀+s))) ∧
      scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => coords half c (x₀+s) (B (x₀+s)) (grad B (x₀+s))
        (v (x₀+s))-(x₀+s,B (x₀+s))-articleGraphChangeFirstVariation (grad B (x₀+s)) (v (x₀+s))) ≤
          C*ε^2 := by
  obtain ⟨δ₁,C,hδ₁,hC,h⟩ := chart_quadratic half (k+2) (a := α) (M := 891*K+19) ha ha1 (by positivity)
  let δ := min (min (1/(100*(K+1))) (r₀/9)) (δ₁/(100*(K+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have d₀ : δ*(100*(K+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_left _ _).trans (min_le_left _ _))
  have d₁ : δ ≤ 1/100 := by nlinarith [mul_nonneg hδ.le hK]
  have d₂ : δ ≤ r₀/9 := (min_le_left _ _).trans (min_le_right _ _)
  have d₃ : δ*(100*(K+1)) ≤ δ₁ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro c hc B v σ hB x₀ ρ ε hρ hρδ hσδ hεδ hx hv hvn
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans hvn
  have hρ1 : ρ ≤ 1 := by linarith
  have σ0 := hB.size
  have hσρ : σ ≤ ρ/100 := hσδ.trans (by nlinarith)
  have hσ : σ ≤ δ/100 := by linarith
  have hS := (isOpen_ball : IsOpen (ball (0:Plane) ρ))
  obtain ⟨⟨b₁,b₂⟩,g₁,g₂⟩ := base_norms_near k hk ha ha1 hB hρ (by linarith) hx (by linarith)
  have hn (s) (hs : s ∈ ball (0:Plane) ρ) : ‖x₀+s‖ ≤ 9*ρ ∧ x₀+s ∈ ball (0:Plane) r₀ := by
    have h₁ := norm_add_le x₀ s
    have h₂ : ‖s‖ < ρ := by simpa using hs
    exact ⟨by linarith,by rw [mem_ball_zero_iff]; linarith⟩
  have vb (s) (hs : s ∈ ball (0:Plane) ρ) : |v (x₀+s)| ≤ ε := by
    have := scaled_field_iteratedFDeriv_bound hS hv hvn (j := 0) (by norm_num) s hs
    rwa [norm_iteratedFDeriv_zero,pow_zero,div_one,Real.norm_eq_abs] at this
  have sizes (s) (hs : s ∈ ball (0:Plane) ρ) : ‖x₀+s‖ ≤ 9*δ ∧ |B (x₀+s)| ≤ K*δ+δ ∧
      ‖grad B (x₀+s)‖ ≤ 9*K*δ+δ := by
    obtain ⟨l,m⟩ := hn s hs
    refine ⟨by linarith,(hB.zeroth m).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hK) ?_),?_⟩
    · have := pow_le_pow_left₀ (norm_nonneg _) l 2
      nlinarith
    · have := mul_le_mul_of_nonneg_left (show 1+‖x₀+s‖ ≤ 2 by linarith) σ0
      linarith
    · have e : ‖grad B (x₀+s)‖ = ‖fderiv ℝ B (x₀+s)‖ := gradL.norm_map _
      rw [e]
      have := (hB.first m).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (l.trans (by linarith : 9*ρ ≤ 9*δ)) hK) σ)
      linarith
  have Kδ : 0 ≤ K*δ := by positivity
  have yb (s) (hs : s ∈ ball (0:Plane) ρ) : ‖emb (x₀+s) (B (x₀+s))‖ ≤ 9*δ+(K*δ+δ) := by
    obtain ⟨s₁,s₂,_⟩ := sizes s hs
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
    exact add_le_add s₁ s₂
  have near (h5 : ‖c.1‖ ≤ 5) := by
    have c₀ := scaledHolder_const_bound (ball (0:Plane) ρ) hS.uniqueDiffOn (k+3) ha ha1 hρ x₀
    have i₀ := scaledHolder_id_bound hS (k+3) ha ha1 hρ hρ.le (fun x hx => by
      simpa using (mem_ball_zero_iff.mp hx).le)
    have p₁ : MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s : Plane => x₀+s) ∧
        scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s : Plane => x₀+s) ≤ 10*ρ :=
      ⟨c₀.1.add i₀.1 hS.uniqueDiffOn,(scaledHolderNorm_add_le hS.uniqueDiffOn c₀.1 i₀.1).trans (by
        have := i₀.2; rw [ite_eq_right (by omega)] at this; linarith [c₀.2])⟩
    have b₆ := scaledHolder_open_lower (convex_ball _ _) hS b₁ (by omega : k+3 ≤ k+4) ball_diam
    have p₂ := scaledHolder_pair hS.uniqueDiffOn p₁.1 b₆.1
    have cf := scaledHolder_const_bound (ball (0:Plane) ρ) hS.uniqueDiffOn (k+3) ha ha1 hρ c
    have cn : ‖c‖ ≤ 5 := by
      have h₁ : ‖c.2.1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Y => by
        rw [hc.norm,one_mul]
      have h₂ : ‖c.2.2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Y => by
        rw [← hc.norm,hc.right,one_mul]
      exact max_le h5 (max_le (by linarith) (by linarith))
    have p₃ := scaledHolder_pair hS.uniqueDiffOn g₁ cf.1
    have p₄ := scaledHolder_pair hS.uniqueDiffOn p₂.1 p₃.1
    have p₅ := scaledHolder_pair hS.uniqueDiffOn p₄.1 hv
    refine h c hc h5 (fun s => x₀+s) (fun s => grad B (x₀+s)) (fun s => B (x₀+s))
      (fun s => v (x₀+s)) (convex_ball _ _) hS hρ hρ1 ball_diam p₅.1 ?_ ?_ hv hvn
    · have hρ2 : K*ρ^2 ≤ K*(1/100*ρ) := mul_le_mul_of_nonneg_left (by nlinarith) hK
      have hρ3 : K*ρ ≤ K*(1/100) := mul_le_mul_of_nonneg_left (by linarith) hK
      linarith [p₅.2,p₄.2,p₃.2,p₂.2,p₁.2,b₆.2,cf.2]
    · intro s hs
      obtain ⟨s₁,s₂,s₃⟩ := sizes s hs
      have := vb s hs
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  by_cases h5 : ‖c.1‖ ≤ 5
  · obtain ⟨g,m,n⟩ := near h5
    refine ⟨fun s hs => ⟨⟨(g s hs).germ,by
      rw [coords,emb_coords]; exact chart_unchart hc (g s hs).regular⟩,fun sv => ?_⟩,m,n⟩
    have sB : ContDiffAt ℝ ∞ B (x₀+s) := hB.smooth.contDiffAt (isOpen_ball.mem_nhds (hn s hs).2)
    have sg : ContDiffAt ℝ ∞ (grad B) (x₀+s) :=
      gradL.contDiff.contDiffAt.comp _ (sB.fderiv_right (m := ∞) (by simp))
    exact ContDiffAt.comp (g := read half) (f := fun x : Plane => ((((x,B x),grad B x,c),v x) : Var))
      (x₀+s) (g s hs).smooth (((contDiffAt_id.prodMk sB).prodMk (sg.prodMk contDiffAt_const)).prodMk sv)
  cases half
  · have far (s) (hs : s ∈ ball (0:Plane) ρ) := far_exact hc (le_of_not_ge h5)
      (x := x₀+s) (g := grad B (x₀+s)) (b := B (x₀+s)) (v := v (x₀+s))
      ((yb s hs).trans (by nlinarith)) ((vb s hs).trans (by linarith))
    have e : EqOn (0 : Plane → Plane × ℝ) (fun s => coords false c (x₀+s) (B (x₀+s))
        (grad B (x₀+s)) (v (x₀+s))-(x₀+s,B (x₀+s))-
          articleGraphChangeFirstVariation (grad B (x₀+s)) (v (x₀+s))) (ball 0 ρ) :=
      fun s hs => (far s hs).2.symm
    refine ⟨fun s hs => ⟨⟨(far s hs).1,by
      rw [coords,emb_coords]; exact chart_unchart hc (by simp [Regular])⟩,fun sv => ?_⟩,
      (memScaledHolder_zero _ hS.uniqueDiffOn (k+3) ha ha1 hρ).congr e,?_⟩
    · have sB : ContDiffAt ℝ ∞ B (x₀+s) := hB.smooth.contDiffAt (isOpen_ball.mem_nhds (hn s hs).2)
      have sg : ContDiffAt ℝ ∞ (grad B) (x₀+s) :=
        gradL.contDiff.contDiffAt.comp _ (sB.fderiv_right (m := ∞) (by simp))
      have sq : ContDiffAt ℝ ∞ (fun x => v x/(1+‖grad B x‖^2)) (x₀+s) :=
        sv.div (contDiffAt_const.add (sg.norm_sq ℝ)) (by positivity)
      have model : ContDiffAt ℝ ∞ (fun x => ((x,B x) : Plane × ℝ)+
          articleGraphChangeFirstVariation (grad B x) (v x)) (x₀+s) :=
        (contDiffAt_id.prodMk sB).add ((sq.neg.smul sg).prodMk sq)
      refine model.congr_of_eventuallyEq ?_
      have near : ball x₀ ρ ∈ 𝓝 (x₀+s) := isOpen_ball.mem_nhds (by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; exact mem_ball_zero_iff.mp hs)
      filter_upwards [near] with x hx'
      have hs' : x-x₀ ∈ ball (0:Plane) ρ := by
        rw [mem_ball_zero_iff,← dist_eq_norm]; exact hx'
      have h₂ := (far (x-x₀) hs').2
      rw [add_sub_cancel] at h₂
      rw [sub_sub,sub_eq_zero] at h₂
      exact h₂
    unfold scaledHolderNorm
    rw [← eScaledHolderNorm_congr _ (k+3) α ρ e,eScaledHolderNorm_zero _ hS.uniqueDiffOn]
    simpa using mul_nonneg hC (sq_nonneg ε)
  · exfalso
    apply h5
    rw [hc.edge rfl,hc.norm]
    simp [sphereChartXAxis]


/-- **Comparison on a patch.** -/
theorem patch_compare_near (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : Frame), Centre half c → ∀ (B v : Plane → ℝ) (σ : ℝ), NearJets (k+5) K r₀ σ B →
      ∀ (x₀ : Plane) (ρ ε : ℝ), 0 < ρ → ρ ≤ δ → σ ≤ δ*ρ → ε ≤ δ*ρ → ‖x₀‖ ≤ 8*ρ →
      MemScaledHolder (ball x₀ ρ) (k+3) α ρ v → scaledHolderNorm (ball x₀ ρ) (k+3) α ρ v ≤ ε →
      (∀ x ∈ ball x₀ ρ, Exact half c B v x ∧ (ContDiffAt ℝ ∞ v x →
        ContDiffAt ℝ ∞ (auxCoords half c B v) x)) ∧
      (∀ x ∈ ball x₀ (3*ρ/4), ‖(auxCoords half c B v x).1-x‖ ≤ C*ε*ρ ∧
        ‖(auxCoords half c B v x).1-x‖ ≤ ρ/40 ∧ ContDiffAt ℝ (k+3) (auxCoords half c B v) x) ∧
      LipschitzOnWith (1/2) (fun x => (auxCoords half c B v x).1-x) (ball x₀ (3*ρ/4)) ∧
      ∃ w : Plane → ℝ, MemScaledHolder (ball x₀ (ρ/4)) (k+1) α ρ w ∧
        scaledHolderNorm (ball x₀ (ρ/4)) (k+1) α ρ w ≤ C*ε^2 ∧
        ∀ y ∈ ball x₀ (ρ/4), ∃ x ∈ ball x₀ (3*ρ/4), auxCoords half c B v x = (y,B y+v y+w y) := by
  obtain ⟨δ₁,E₁,hδ₁,hE₁,hq⟩ := patch_quadratic_near k hk half ha ha1 hK hr₀
  obtain ⟨D,hD,hd⟩ := exactGraph_horizontal_displacement_norm (k+2) (K := 729*K+1) (E := 9*E₁)
    ha ha1 (by positivity) (by positivity)
  obtain ⟨C,hC,hw⟩ := exact_graph_residual_on_covered_ball k (I := 18) (K := 2187*K+3) (D := D+1)
    (E := 27*E₁) ha ha1 (by norm_num) (by positivity) (by positivity) (by positivity)
  let δ := min (min δ₁ (r₀/9)) (min (1/(900*(K+1))) (1/(1000*(D+1))))
  have hδ : 0 < δ := by unfold δ; positivity
  have l₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : δ ≤ r₀/9 := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : δ*(900*(K+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have l₄ : δ*(1000*(D+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have l₅ : δ ≤ 1/1000 := by nlinarith [mul_nonneg hδ.le hD]
  refine ⟨δ,9*C+3*D,hδ,by positivity,?_⟩
  intro c hc B v σ hB x₀ ρ ε hρ hρδ hσδ hεδ hx hv hvn
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans hvn
  have hρ1 : ρ ≤ 1 := by linarith
  have σ0 := hB.size
  have hσρ : σ ≤ ρ/1000 := hσδ.trans (by nlinarith)
  have hερ : ε ≤ ρ/1000 := hεδ.trans (by nlinarith)
  let T := ball (0:Plane) ρ
  let S := ball (0:Plane) (3*ρ/4)
  have hT : IsOpen T := isOpen_ball
  have hS : IsOpen S := isOpen_ball
  have cT : Convex ℝ T := convex_ball _ _
  have cS : Convex ℝ S := convex_ball _ _
  have hST : S ⊆ T := ball_subset_ball (by linarith)
  have dT : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*ρ := ball_diam
  have dS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*ρ := fun x hx y hy => dT x (hST hx) y (hST hy)
  let b := fun s => B (x₀+s)
  let u := fun s => v (x₀+s)
  let g := fun s => grad B (x₀+s)
  have eT : (fun s : Plane => x₀+s) ⁻¹' ball x₀ ρ = T := by
    ext s; simp [T,mem_ball,dist_eq_norm]
  have hu : MemScaledHolder T (k+3) α ρ u := by
    have := (memScaledHolder_translation_iff (ball x₀ ρ) v x₀ (k+3) α ρ).mpr hv
    rwa [eT] at this
  have hun : scaledHolderNorm T (k+3) α ρ u ≤ ε := by
    have := scaledHolderNorm_translation (ball x₀ ρ) v x₀ (k+3) α ρ hv
    rw [eT] at this
    exact this.trans_le hvn
  obtain ⟨⟨b₁,b₂⟩,g₁,g₂⟩ := base_norms_near k hk ha ha1 hB hρ (by linarith) hx (by linarith)
  obtain ⟨ex,e₁,e₂⟩ := hq c hc B v σ hB x₀ ρ ε hρ (hρδ.trans l₁)
    (hσδ.trans (mul_le_mul_of_nonneg_right l₁ hρ.le)) (by linarith) hx hu hun
  let z := fun s => auxCoords half c B v (x₀+s)-(x₀,0)
  let e := fun s => z s-(s,b s)-articleGraphChangeFirstVariation (g s) (u s)
  have ee : EqOn (fun s => coords half c (x₀+s) (B (x₀+s)) (grad B (x₀+s))
        (v (x₀+s))-(x₀+s,B (x₀+s))-articleGraphChangeFirstVariation (grad B (x₀+s)) (v (x₀+s)))
      e T := by
    intro s _
    change _ = auxCoords half c B v (x₀+s)-(x₀,0)-(s,B (x₀+s))-_
    have : ((x₀+s,B (x₀+s)) : Plane × ℝ) = (x₀,0)+(s,B (x₀+s)) := by simp
    simp only [this,auxCoords]
    rw [← sub_sub (coords _ _ _ _ _ _) ((x₀,0) : Plane × ℝ)]
  have me : MemScaledHolder T (k+3) α ρ e := e₁.congr ee
  have ne : scaledHolderNorm T (k+3) α ρ e ≤ E₁*ε^2 :=
    (congrArg ENNReal.toReal (eScaledHolderNorm_congr T (k+3) α ρ ee)).symm.trans_le e₂
  have meS := me.restrict_open hS hT hST
  have neS := (scaledHolderNorm_restrict_le hS hT hST me).trans ne
  have uS := hu.restrict_open hS hT hST
  have uSn := (scaledHolderNorm_restrict_le hS hT hST hu).trans hun
  have gS := g₁.restrict_open hS hT hST
  have gSn := (scaledHolderNorm_restrict_le hS hT hST g₁).trans g₂
  let d := fun s => articleGraphChangeHorizontalShift (g s) (u s)+(e s).1
  have dz (s) : d s = (z s).1-s := exactGraph_displacement_eq b u g z s
  have dx (s) : d s = (auxCoords half c B v (x₀+s)).1-(x₀+s) := by
    rw [dz]; change (auxCoords half c B v (x₀+s)).1-x₀-s = _; abel
  have kρ : 0 ≤ K*ρ := by positivity
  have ε2 : 0 ≤ E₁*ε^2 := by positivity
  obtain ⟨md,nd⟩ := hd g u e cS hS hρ hρ1 hε (by linarith) dS gS (by linarith) uS uSn meS
    (by linarith)
  have small : D*ε ≤ 1/1000 := by
    have : D*ε ≤ D*(δ*1) := mul_le_mul_of_nonneg_left
      (hεδ.trans (mul_le_mul_of_nonneg_left hρ1 hδ.le)) hD
    nlinarith
  have small' : D*ε*ρ ≤ ρ/1000 := by nlinarith
  have hd0 (s) (hs : s ∈ S) : ‖d s‖ ≤ D*ε*ρ := by
    have := scaled_field_iteratedFDeriv_bound hS md nd (j := 0) (by omega) s hs
    rwa [norm_iteratedFDeriv_zero,pow_zero,div_one] at this
  have hd1 (s) (hs : s ∈ S) : ‖fderiv ℝ d s‖ ≤ (1/2:ℝ) := by
    have := scaled_field_iteratedFDeriv_bound hS md nd (j := 1) (by omega) s hs
    rw [norm_iteratedFDeriv_one,pow_one,mul_div_cancel_right₀ _ hρ.ne'] at this
    linarith
  have lip : LipschitzOnWith (1/2 : ℝ≥0) d S := LipschitzOnWith.of_dist_le_mul (by
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact cS.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (md.2.2.2.1.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp))
      hd1 hy hx)
  have mv {x : Plane} {q : ℝ} (hx' : x ∈ ball x₀ q) : x-x₀ ∈ ball (0:Plane) q ∧ x₀+(x-x₀) = x := by
    refine ⟨?_,by abel⟩
    rw [mem_ball_zero_iff,← dist_eq_norm]; exact hx'
  have sma : ContDiffOn ℝ (k+3) (fun s => auxCoords half c B v (x₀+s)) S := by
    have hs : ContDiffOn ℝ (k+3) (fun s => d s) S := by exact_mod_cast md.2.2.2.1
    have hb : ContDiffOn ℝ (k+3) b S := (b₁.2.2.2.1.mono hST).of_le (by exact_mod_cast (by omega : k+3 ≤ k+4))
    have he : ContDiffOn ℝ (k+3) e S := by exact_mod_cast meS.2.2.2.1
    have hg' : ContDiffOn ℝ (k+3) g S := by exact_mod_cast gS.2.2.2.1
    have hu' : ContDiffOn ℝ (k+3) u S := by exact_mod_cast uS.2.2.2.1
    have hq' : ContDiffOn ℝ (k+3) (fun s => u s/(1+‖g s‖^2)) S :=
      hu'.div (contDiffOn_const.add (hg'.norm_sq ℝ)) fun s _ => by positivity
    have : (fun s => auxCoords half c B v (x₀+s)) =
        fun s => (d s+(x₀+s),(e s).2+b s+u s/(1+‖g s‖^2)) := by
      funext s
      refine Prod.ext (by rw [dx]; simp) ?_
      change _ = ((auxCoords half c B v (x₀+s)).2-0-b s-u s/(1+‖g s‖^2))+b s+u s/(1+‖g s‖^2)
      ring
    rw [this]
    exact (hs.add (contDiffOn_const.add contDiffOn_id)).prodMk ((he.snd.add hb).add hq')
  refine ⟨fun x hx' => ?_,fun x hx' => ?_,?_,?_⟩
  · have := ex _ (mv hx').1
    rwa [(mv hx').2] at this
  · obtain ⟨m,eq⟩ := mv hx'
    have h₁ := hd0 _ m
    rw [dx,eq] at h₁
    refine ⟨h₁.trans ?_,by linarith,?_⟩
    · have : 0 ≤ ε*ρ := by positivity
      nlinarith [mul_nonneg hC this,mul_nonneg hD this]
    · have h₂ := ContDiffAt.comp x (f := fun y : Plane => y-x₀) (sma.contDiffAt (hS.mem_nhds m))
        (by fun_prop : ContDiffAt ℝ (k+3) (fun y : Plane => y-x₀) x)
      refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp
  · intro x hx' y hy'
    have := lip (mv hx').1 (mv hy').1
    simp only [dx,(mv hx').2,(mv hy').2] at this
    simpa [edist_dist,dist_eq_norm] using this
  let R := 7*ρ/10
  have hR : 0 < R := by unfold R; positivity
  have hball : closedBall (0:Plane) R ⊆ S := closedBall_subset_ball (by unfold R; linarith)
  have u5 := scaledHolder_open_lower cT hT hu (by omega : k+2 ≤ k+3) dT
  have g5 := scaledHolder_open_lower cS hS gS (by omega : k+2 ≤ k+3) dS
  have e4 := scaledHolder_open_lower cS hS meS (by omega : k+1 ≤ k+3) dS
  have i₀ := scaledHolder_id_bound hS (k+3) ha ha1 hρ hρ.le (fun x hx => by
    have : ‖x‖ < 3*ρ/4 := mem_ball_zero_iff.mp hx
    linarith)
  obtain ⟨mw,nw⟩ := hw b u g d e (ε := 3*ε) cS hS cT hT hST hR (by unfold R; linarith) hρ1 hball
    (by positivity) (by linarith) (by nlinarith) dS dT b₁
    (b₂.trans (by
      have : K*ρ^2 ≤ K*(δ*1) := mul_le_mul_of_nonneg_left (by nlinarith) hK
      nlinarith)) u5.1 (by linarith [u5.2]) g5.1 (by linarith [g5.2]) i₀.1
    (by have := i₀.2; rw [ite_eq_right (by omega)] at this; linarith) md
    (nd.trans (by have : 0 ≤ ε*ρ := by positivity
                  nlinarith [mul_nonneg hD this])) e4.1 (by nlinarith [e4.2]) lip
    (fun s hs => by
      have : fderiv ℝ b s = fderiv ℝ B (x₀+s) := fderiv_comp_add_left x₀
      rw [this]; exact grad_spec B (x₀+s)) (fun _ _ => rfl)
    (fun x hx' y hy' => by
      have h₁ := hd0 y hy'
      have h₂ : ‖x‖ < 3*ρ/4 := mem_ball_zero_iff.mp hx'
      rw [mem_ball_zero_iff]
      exact (norm_add_le _ _).trans_lt (by linarith))
  let p := invFunOn (fun x => x+d x) S
  let w := fun x => b x+(articleGraphChangeFirstVariation (g x) (u x)).2+(e x).2-b (x+d x)-u (x+d x)
  change MemScaledHolder (ball (d 0) (R/2)) (k+1) α ρ (w ∘ p) at mw
  have h00 := hd0 0 (mem_ball_self (by positivity))
  have sub : ball (0:Plane) (ρ/4) ⊆ ball (d 0) (R/2) := by
    apply ball_subset_ball'
    rw [dist_zero_left]
    unfold R; linarith
  have eq4 : (fun s : Plane => x₀+s) ⁻¹' ball x₀ (ρ/4) = ball 0 (ρ/4) := by
    ext s; simp [mem_ball,dist_eq_norm]
  have mw' := mw.restrict_open isOpen_ball isOpen_ball sub
  have nw' := (scaledHolderNorm_restrict_le isOpen_ball isOpen_ball sub mw).trans nw
  let W := fun y => (w ∘ p) (y-x₀)
  have eW : (fun s => W (x₀+s)) = w ∘ p := by funext s; simp [W]
  have mW : MemScaledHolder (ball x₀ (ρ/4)) (k+1) α ρ W := by
    rw [← memScaledHolder_translation_iff _ W x₀,eq4,eW]; exact mw'
  refine ⟨W,mW,?_,fun y hy' => ?_⟩
  · rw [← scaledHolderNorm_translation _ W x₀ (k+1) α ρ mW,eq4,eW]
    exact nw'.trans (by nlinarith [mul_nonneg hD (sq_nonneg ε)])
  obtain ⟨m,eq⟩ := mv hy'
  have hsub := displacement_target_ball d (0:Plane) hR (by norm_num : (1/2:ℝ≥0) < 1)
    (lip.mono hball)
  have hsub' : ball (d 0) (R/2) ⊆ (fun x => x+d x) '' S := by
    have he : (1-(↑(1/2 : ℝ≥0) : ℝ))*R = R/2 := by norm_num; ring
    simpa only [zero_add,he] using hsub.trans (image_mono hball)
  have hp : p (y-x₀) ∈ S := invFunOn_mem (hsub' (sub m))
  obtain ⟨z₁,z₂⟩ := exactGraph_actual_mismatch b u g z hR hball (d := d) (fun s _ => dz s) lip
    (y-x₀) (sub m)
  refine ⟨x₀+p (y-x₀),?_,?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; exact mem_ball_zero_iff.mp hp
  · refine Prod.ext ?_ ?_
    · have : (auxCoords half c B v (x₀+p (y-x₀))).1-x₀ = y-x₀ := z₁
      exact sub_left_injective this
    · have h₂ : (auxCoords half c B v (x₀+p (y-x₀))).2-0-b (y-x₀)-u (y-x₀) = W y := z₂
      simp only [b,u,eq] at h₂
      change (auxCoords half c B v (x₀+p (y-x₀))).2 = B y+v y+W y
      linarith


end SteklovLean.Realization.Finite.AuxGraph
