module

public import SteklovLean.Realization.Finite.AuxGraphExtension
public import SteklovLean.Realization.Finite.RecenterCompare

@[expose] public section

/-!
# A height read after a small horizontal change

A function of size `ε` on a ring is composed with a map that differs from the identity by `η` times
the radius, and multiplied by a factor `1+O(η)`. The result stays of size `ε`, and it differs from
the given function by `C ε η` with one derivative less.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.Recenter
open BridgeScale ScaledHolder AuxGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The estimate on one ball. -/
theorem height_patch (k : ℕ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {N : ℝ} (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : Plane) (s ε η : ℝ) (H ν : Plane → ℝ) (d : Plane → Plane), 0 < s →
      ‖x₀‖ ≤ N*s → 0 ≤ η → η ≤ 1/100 →
      MemScaledHolder (ball x₀ s) (k+1) α s H → scaledHolderNorm (ball x₀ s) (k+1) α s H ≤ ε →
      MemScaledHolder (ball x₀ (s/2)) (k+1) α s d →
      scaledHolderNorm (ball x₀ (s/2)) (k+1) α s d ≤ η*s →
      MemScaledHolder (ball x₀ (s/2)) (k+1) α s ν →
      scaledHolderNorm (ball x₀ (s/2)) (k+1) α s ν ≤ η →
      let f := fun x => (1+ν x)*H (x+d x)
      (MemScaledHolder (ball x₀ (s/2)) (k+1) α s f ∧
        scaledHolderNorm (ball x₀ (s/2)) (k+1) α s f ≤ C*ε) ∧
      MemScaledHolder (ball x₀ (s/2)) k α s (fun x => f x-H x) ∧
        scaledHolderNorm (ball x₀ (s/2)) k α s (fun x => f x-H x) ≤ C*ε*η := by
  obtain ⟨A,hA,shift⟩ := scaled_field_shift_norm k α (N+2) (by positivity)
  let P := compositionConstant α (k+1) (N+3) 2
  have hP : 1 ≤ P := compositionConstant_ge_one α (k+1) (by positivity) (by norm_num)
  let Q := (productConstant (k+1) : ℝ)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨P+Q*P+(A+3*(Q*P)),by positivity,?_⟩
  intro x₀ s ε η H ν d hs hx₀ hη hη1 H₁ H₂ d₁ d₂ ν₁ ν₂ f
  have hε : 0 ≤ ε := (scaledHolderNorm_nonneg _ _ _ _ _).trans H₂
  let S := ball x₀ (s/2)
  let T := ball x₀ s
  have hS : IsOpen S := isOpen_ball
  have hT : IsOpen T := isOpen_ball
  have cS : Convex ℝ S := convex_ball _ _
  have cT : Convex ℝ T := convex_ball _ _
  have ST : S ⊆ T := ball_subset_ball (by linarith)
  have dT : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*s := by
    intro x hx y hy
    have := dist_triangle_right x y x₀
    rw [mem_ball] at hx hy; linarith
  have dS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*s := fun x hx y hy => dT x (ST hx) y (ST hy)
  obtain ⟨sz,lp⟩ := small_displacement (β := η*s) (by omega : 1 ≤ k+1) cS hS d₁ d₂ (by nlinarith)
  have stay : ∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T := by
    intro x hx y hy
    have h₁ := sz y hy
    have h₂ : dist (x+d y) x = ‖d y‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    have h₃ := dist_triangle (x+d y) x x₀
    rw [mem_ball] at hx ⊢
    nlinarith
  obtain ⟨i₁,i₂⟩ := scaledHolder_id_bound hS (k+1) ha ha1 hs (by positivity : 0 ≤ (N+1)*s)
    (fun x hx => by
      have := norm_sub_norm_le x x₀
      have h : dist x x₀ < s/2 := hx
      rw [dist_eq_norm] at h; linarith)
  rw [ite_eq_right (Nat.succ_ne_zero k)] at i₂
  have i₃ : scaledHolderNorm S (k+1) α s (id : Plane → Plane) ≤ (N+2)*s := by linarith
  -- the composition
  let g : Plane → Plane := fun x => x+d x
  have g₁ : MemScaledHolder S (k+1) α s g := i₁.add d₁ hS.uniqueDiffOn
  have g₂ : scaledHolderNorm S (k+1) α s g ≤ (N+3)*s :=
    (scaledHolderNorm_add_le hS.uniqueDiffOn i₁ d₁).trans (by
      change scaledHolderNorm S (k+1) α s (id : Plane → Plane)+scaledHolderNorm S (k+1) α s d ≤ _
      nlinarith)
  have gl : LipschitzOnWith 2 g S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h₁ := lp.dist_le_mul x hx y hy
    have h₂ := dist_add_add_le x (d x) y (d y)
    have : (((1/100 : ℝ≥0)) : ℝ) = 1/100 := by norm_num
    rw [this] at h₁
    push_cast
    linarith [dist_nonneg (x := x) (y := y)]
  have gm : MapsTo g S T := fun x hx => stay x hx x hx
  have c₁ : MemScaledHolder S (k+1) α s (H ∘ g) :=
    memScaledHolder_comp cS hS.uniqueDiffOn hT.uniqueDiffOn (by positivity) dS (k+1) H₁ g₁ gl gm
  have c₂ : scaledHolderNorm S (k+1) α s (H ∘ g) ≤ P*ε := by
    have h := scaledHolderNorm_comp_le cS hS.uniqueDiffOn hT.uniqueDiffOn (k+1) ((N+3)*s) H₁ g₁ gl gm dS
      (by positivity) g₂
    have e₁ : (N+3)*s/s = N+3 := by field_simp
    have e₂ : s*((2:ℝ≥0):ℝ)/s = 2 := by push_cast; field_simp
    rw [e₁,e₂] at h
    exact h.trans (mul_le_mul_of_nonneg_left H₂ (by linarith))
  -- the product
  have m₁ : MemScaledHolder S (k+1) α s (fun x => ν x*(H ∘ g) x) :=
    ν₁.mul cS hS.uniqueDiffOn (by positivity) dS c₁
  have m₂ : scaledHolderNorm S (k+1) α s (fun x => ν x*(H ∘ g) x) ≤ Q*P*ε*η := by
    refine (scaledHolderNorm_mul_le cS hS.uniqueDiffOn (k+1) ν₁ c₁ dS).trans ?_
    calc _ ≤ Q*η*(P*ε) := mul_le_mul (mul_le_mul_of_nonneg_left ν₂ hQ) c₂
          (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity)
      _ = _ := by ring
  have ef : f = fun x => (H ∘ g) x+ν x*(H ∘ g) x := by
    funext x; simp only [f,g,comp_apply]; ring
  have QP : 0 ≤ Q*P*ε := by positivity
  refine ⟨⟨by rw [ef]; exact c₁.add m₁ hS.uniqueDiffOn,?_⟩,?_⟩
  · rw [ef]
    refine (scaledHolderNorm_add_le hS.uniqueDiffOn c₁ m₁).trans ((add_le_add c₂ m₂).trans ?_)
    have h₁ : Q*P*ε*η ≤ Q*P*ε := mul_le_of_le_one_right QP (by linarith)
    have h₂ : 0 ≤ (A+3*(Q*P))*ε := by positivity
    linarith
  obtain ⟨q₁,q₂⟩ := shift H d cS hS cT hT H₁ H₂ d₁ d₂ i₁ i₃ hε hη (by linarith) ST stay dS dT
  have l := scaledHolder_open_lower cS hS m₁ (by omega : k ≤ k+1) dS
  have ed : (fun x => f x-H x) = fun x => (H (x+d x)-H x)+ν x*(H ∘ g) x := by
    funext x; simp only [f,g,comp_apply]; ring
  rw [ed]
  refine ⟨q₁.add l.1 hS.uniqueDiffOn,(scaledHolderNorm_add_le hS.uniqueDiffOn q₁ l.1).trans ?_⟩
  have h₁ := l.2.trans (mul_le_mul_of_nonneg_left m₂ (by norm_num : (0:ℝ) ≤ 3))
  have h₂ : 0 ≤ (P+Q*P)*ε*η := by positivity
  linarith

/-- The even-type extension across the edge, used only at half centres. -/
def widen (half : Bool) (H : Plane → ℝ) : Plane → ℝ := if half then extend H else H

theorem widen_right (half : Bool) (H : Plane → ℝ) {x : Plane} (h : half = true → 0 ≤ x.ofLp 0) :
    widen half H x = H x := by
  cases half
  · rfl
  · exact extend_right H (h rfl)

theorem widen_norm (k : ℕ) (hk : k ≤ 3) (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (v : Plane → ℝ) (R ε : ℝ), MemScaledHolder (domain half R) (k+3) α R v →
      scaledHolderNorm (domain half R) (k+3) α R v ≤ ε →
        MemScaledHolder {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R (widen half v) ∧
        scaledHolderNorm {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R (widen half v) ≤ L*ε := by
  cases half
  · refine ⟨1,le_rfl,fun v R ε hv hn => ?_⟩
    have hR := hv.2.2.1
    have hA : IsOpen {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hD : IsOpen (domain false R) := by
      have : domain false R = {x : Plane | R/8 < ‖x‖ ∧ ‖x‖ < 16*R} := by ext; simp [domain]
      rw [this]
      exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have sub : {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} ⊆ domain false R := fun x hx =>
      ⟨by linarith [hx.1],by linarith [hx.2],by simp⟩
    exact ⟨hv.restrict_open hA hD sub,
      by rw [one_mul]; exact (scaledHolderNorm_restrict_le hA hD sub hv).trans hn⟩
  · exact extension_order (k+3) (by omega) ha ha1

/-- **A height read after a small horizontal change, on rings.** The displacement `d` has jets of size
`K ε` and value `K ε²` at the centre, and the factor differs from one by `K ε` in all jets. A height
`H` of size `ε` on all rings around `R` becomes a height of size `C ε`, and on the ring itself it
changes by `C ε²`. -/
theorem height_shift (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (H ν : Plane → ℝ) (d : Plane → Plane) (R ε : ℝ), 0 < R → R ≤ δ →
      0 ≤ ε → ε ≤ δ*R → ‖d 0‖ ≤ K*ε^2 →
      (∀ y ∈ ball (0:Plane) r₀, ContDiffAt ℝ 5 d y ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j d y‖ ≤ K*ε) →
      (∀ y ∈ ball (0:Plane) r₀, ContDiffAt ℝ 5 ν y ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j ν y‖ ≤ K*ε) →
      (half = true → ∀ y ∈ ball (0:Plane) r₀, 0 ≤ y.ofLp 0 → 0 ≤ (y+d y).ofLp 0) →
      (∀ R' ∈ Icc (R/16) (8*R), MemScaledHolder (domain half R') 4 α R' H ∧
        scaledHolderNorm (domain half R') 4 α R' H ≤ ε) →
      let f := fun x => (1+ν x)*H (x+d x)
      (MemScaledHolder (domain half R) 4 α R f ∧ scaledHolderNorm (domain half R) 4 α R f ≤ C*ε) ∧
      MemScaledHolder (ring half R) 2 α R (fun x => f x-H x) ∧
        scaledHolderNorm (ring half R) 2 α R (fun x => f x-H x) ≤ C*ε^2 := by
  obtain ⟨L,hL,ext⟩ := widen_norm 1 (by norm_num) half ha ha1
  obtain ⟨P,hP,pat⟩ := height_patch 3 ha ha1 (show (0:ℝ) ≤ 512 by norm_num)
  let E := 4032*K
  have hE : 0 ≤ E := by unfold E; positivity
  let δ := min (min 1 (r₀/17)) (1/(100*(E+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have δ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have δr : δ ≤ r₀/17 := (min_le_left _ _).trans (min_le_right _ _)
  have δE : δ*(100*(E+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,32^5*13*(P*L)+32^5*13*(3*(P*L*E)),hδ,by positivity,?_⟩
  intro H ν d R ε hR hRδ hε hεδ hd0 hd hν side hH f
  have R1 : R ≤ 1 := hRδ.trans δ1
  have εR : ε ≤ R := by nlinarith
  have εδ : ε ≤ δ := by nlinarith
  let s := R/32
  have hs : 0 < s := by unfold s; positivity
  have s1 : s ≤ 1 := by unfold s; linarith
  let η := E*ε
  have hη : 0 ≤ η := by positivity
  have hη1 : η ≤ 1/100 := by
    have h₁ := mul_le_mul_of_nonneg_left εδ hE
    have h₂ : 0 ≤ δ := hδ.le
    unfold η; linarith
  let G := widen half H
  let f' : Plane → ℝ := fun x => (1+ν x)*G (x+d x)
  have Kε : 0 ≤ K*ε := by positivity
  have pw (j : ℕ) : s^j ≤ 1 := pow_le_one₀ hs.le s1
  have pow2 : (2:ℝ)^(1-α) ≤ 2 := by
    calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  have c7 : ((4:ℕ):ℝ)+1+(2:ℝ)^(1-α) ≤ 7 := by push_cast; linarith
  have big (x : Plane) (hx : ‖x‖ < 17*R) : x ∈ ball (0:Plane) r₀ := by
    rw [mem_ball_zero_iff]; linarith
  have val (x : Plane) (hx : ‖x‖ < 17*R) : ‖d x‖ ≤ 18*(K*ε)*R := by
    have h := (convex_ball (0:Plane) r₀).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := d) (C := K*ε)
      (fun z hz => (hd z hz).1.differentiableAt (by norm_num))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hd z hz).2 1 (by norm_num))
      (mem_ball_self hr₀) (big x hx)
    rw [sub_zero] at h
    have h₁ := norm_sub_norm_le (d x) (d 0)
    have h₂ : K*ε^2 ≤ K*ε*R := by
      rw [show K*ε^2 = K*ε*ε by ring]; exact mul_le_mul_of_nonneg_left εR Kε
    have h₃ : K*ε*‖x‖ ≤ K*ε*(17*R) := mul_le_mul_of_nonneg_left hx.le Kε
    linarith
  -- one patch
  have patch (x₀ : Plane) (h₁ : R/8 < ‖x₀‖) (h₂ : ‖x₀‖ < 16*R) :
      (MemScaledHolder (ball x₀ (s/2)) 4 α s f' ∧
        scaledHolderNorm (ball x₀ (s/2)) 4 α s f' ≤ P*(L*ε)) ∧
      MemScaledHolder (ball x₀ (s/2)) 3 α s (fun x => f' x-G x) ∧
        scaledHolderNorm (ball x₀ (s/2)) 3 α s (fun x => f' x-G x) ≤ P*(L*ε)*η := by
    let R' := ‖x₀‖/2
    have hR' : 0 < R' := by unfold R'; linarith
    obtain ⟨m,n⟩ := hH R' ⟨by unfold R'; linarith,by unfold R'; linarith⟩
    obtain ⟨m,n⟩ := ext H R' ε m n
    have oA : IsOpen {x : Plane | R'/2 < ‖x‖ ∧ ‖x‖ < 8*R'} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have sub : ball x₀ s ⊆ {x : Plane | R'/2 < ‖x‖ ∧ ‖x‖ < 8*R'} := by
      intro x hx
      rw [mem_ball,dist_eq_norm] at hx
      have h₃ := norm_sub_norm_le x x₀
      have h₄ := norm_sub_norm_le x₀ x
      rw [norm_sub_rev] at h₄
      unfold s at hx
      exact ⟨by unfold R'; linarith,by unfold R'; linarith⟩
    have m' := m.restrict_open isOpen_ball oA sub
    have n' := (scaledHolderNorm_restrict_le isOpen_ball oA sub m).trans n
    have n'' := scaledHolderNorm_radius_le m' hs (le_refl (1:ℝ)) (by unfold s R'; linarith : s ≤ 1*R')
    rw [one_pow,one_mul] at n''
    have ins (x : Plane) (hx : x ∈ ball x₀ (s/2)) : ‖x‖ < 17*R := by
      rw [mem_ball,dist_eq_norm] at hx
      have := norm_sub_norm_le x x₀
      unfold s at hx; linarith
    have dm : ∀ x ∈ ball x₀ (s/2), ∀ y ∈ ball x₀ (s/2), dist x y ≤ 2*s := by
      intro x hx y hy
      have := dist_triangle_right x y x₀
      rw [mem_ball] at hx hy; linarith
    obtain ⟨d₁,d₂⟩ := scaled_holder_from_jets_uniform (k := 4) (a := α) (r := s) (B := 576*(K*ε)*s)
      (convex_ball x₀ (s/2)) isOpen_ball ha ha1 hs (by positivity) dm
      (fun x hx => (hd x (big x (ins x hx))).1.contDiffWithinAt) (fun j hj x hx => by
        rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
        rcases j with _|j
        · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
          refine (val x (ins x hx)).trans (le_of_eq ?_)
          unfold s; ring
        · have h₃ := (hd x (big x (ins x hx))).2 (j+1) hj
          calc s^(j+1)*_ ≤ s^(j+1)*(K*ε) := mul_le_mul_of_nonneg_left h₃ (by positivity)
            _ = s^j*((K*ε)*s) := by ring
            _ ≤ 1*((K*ε)*s) := mul_le_mul_of_nonneg_right (pw j) (by positivity)
            _ ≤ _ := by nlinarith [mul_nonneg Kε hs.le])
    obtain ⟨ν₁,ν₂⟩ := scaled_holder_from_jets_uniform (k := 4) (a := α) (r := s) (B := K*ε)
      (convex_ball x₀ (s/2)) isOpen_ball ha ha1 hs Kε dm
      (fun x hx => (hν x (big x (ins x hx))).1.contDiffWithinAt) (fun j hj x hx => by
        rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pw j)).trans ((hν x (big x (ins x hx))).2 j hj))
    refine pat x₀ s (L*ε) η G ν d hs (by unfold s; linarith) hη hη1 (m'.change_radius hs)
      (n''.trans n') d₁ (d₂.trans ?_) ν₁ (ν₂.trans ?_)
    · refine (mul_le_mul_of_nonneg_right c7 (by positivity)).trans (le_of_eq ?_)
      unfold η E; ring
    · refine (mul_le_mul_of_nonneg_right c7 Kε).trans ?_
      unfold η E; nlinarith
  have small (x₀ : Plane) : ball x₀ (s/4) ⊆ ball x₀ (s/2) := ball_subset_ball (by linarith)
  have ds (x₀ : Plane) : ∀ x ∈ ball x₀ (s/2), ∀ y ∈ ball x₀ (s/2), dist x y ≤ 2*s := by
    intro x hx y hy
    have := dist_triangle_right x y x₀
    rw [mem_ball] at hx hy; linarith
  -- equality on the closed side
  have eG (x : Plane) (h : half = true → 0 ≤ x.ofLp 0) : G x = H x := widen_right half H h
  have ef (x : Plane) (hx : ‖x‖ < 17*R) (h : half = true → 0 ≤ x.ofLp 0) : f' x = f x := by
    simp only [f',f]
    rw [eG _ fun hh => side hh x (big x hx) (h hh)]
  have RL : R ≤ 32*s := by unfold s; linarith
  have PL : 0 ≤ P*L := by positivity
  refine ⟨?_,?_⟩
  · obtain ⟨a,b⟩ := scaledHolder_local_to_global (domain_unique half R) (u := f') ha ha1 hs
      (by positivity : 0 ≤ P*(L*ε)) (fun x hx => by
        obtain ⟨p,q⟩ := (patch x hx.1 hx.2.1).1
        exact ⟨p.restrict_open isOpen_ball isOpen_ball (small x),
          (scaledHolderNorm_restrict_le isOpen_ball isOpen_ball (small x) p).trans q⟩)
    have e : EqOn f' f (domain half R) := fun x hx => ef x (by linarith [hx.2.1]) hx.2.2
    have a' := a.congr e
    have b' := norm_congr e b
    refine ⟨a'.change_radius hR,(scaledHolderNorm_radius_le a' hR (by norm_num : (1:ℝ) ≤ 32) RL).trans ?_⟩
    have h₃ := mul_le_mul_of_nonneg_left b' (by positivity : (0:ℝ) ≤ 32^(4+1))
    refine h₃.trans ?_
    have h₄ : 0 ≤ 32^5*13*(3*(P*L*E))*ε := by positivity
    push_cast
    linarith
  · obtain ⟨a,b⟩ := scaledHolder_local_to_global (ring_unique half hR) (u := fun x => f' x-G x) (k := 2)
      ha ha1 hs (by positivity : 0 ≤ 3*(P*(L*ε)*η)) (fun x hx => by
        obtain ⟨p,q⟩ := (patch x (by linarith [hx.1]) (by linarith [hx.2.1])).2
        obtain ⟨p',q'⟩ := scaledHolder_open_lower (convex_ball x (s/2)) isOpen_ball p
          (by norm_num : 2 ≤ 3) (ds x)
        exact ⟨p'.restrict_open isOpen_ball isOpen_ball (small x),
          (scaledHolderNorm_restrict_le isOpen_ball isOpen_ball (small x) p').trans
            (q'.trans (mul_le_mul_of_nonneg_left q (by norm_num)))⟩)
    have e : EqOn (fun x => f' x-G x) (fun x => f x-H x) (ring half R) := fun x hx => by
      beta_reduce
      rw [ef x (by linarith [hx.2.1]) hx.2.2,eG x hx.2.2]
    have a' := a.congr e
    have b' := norm_congr e b
    refine ⟨a'.change_radius hR,(scaledHolderNorm_radius_le a' hR (by norm_num : (1:ℝ) ≤ 32) RL).trans ?_⟩
    have h₃ := mul_le_mul_of_nonneg_left b' (by positivity : (0:ℝ) ≤ 32^(2+1))
    refine h₃.trans ?_
    have h₄ : 0 ≤ 32^5*13*(P*L)*ε^2 := by positivity
    have h₅ : 0 ≤ 3*(P*L*E)*ε^2 := by positivity
    have h₆ : 3*(P*(L*ε)*η) = 3*(P*L*E)*ε^2 := by unfold η; ring
    rw [h₆]
    push_cast
    nlinarith

end SteklovLean.Realization.Finite.Recenter
