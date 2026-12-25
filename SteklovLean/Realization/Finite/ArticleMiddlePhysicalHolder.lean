module

public import Mathlib.Topology.Subpath
public import SteklovLean.Realization.Finite.ArticleInitialErrorScale
public import SteklovLean.Realization.Finite.ArticleMiddlePhysicalJets
public import SteklovLean.Realization.Finite.ArticleMiddleSmooth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Bounds on every smaller ball in the actual boundary graph chart. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem middle_ball_holder {C R α : ℝ} {P : Plane → ℝ} (hC : 0 < C) (hr : 0 < R)
    (hr1 : R ≤ 1) (ha : 0 < α) (ha1 : α < 1) (hz : P 0 = 0) (hd : fderiv ℝ P 0 = 0)
    (h : ∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 7 P x ∧
      ∀ j ≤ 7, ‖iteratedFDeriv ℝ j P x‖ ≤ C) :
    MemScaledHolder (ball (0 : Plane) R) 6 α R P ∧
    scaledHolderNorm (ball (0 : Plane) R) 6 α R P ≤ 9*C*R^2 ∧
    ∀ x ∈ ball (0 : Plane) R, |P x| ≤ C*‖x‖^2 := by
  let S := ball (0 : Plane) R
  have h0 := mem_ball_self (x := (0:Plane)) hr
  have hb (v : Plane) (hv : v ∈ S) : ‖fderiv ℝ (fderiv ℝ P) v‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (h v hv).2 2 (by decide)
  have hl (u : Plane) (hu : u ∈ S) (v : Plane) (hv : v ∈ S) :
      ‖fderiv ℝ P u-fderiv ℝ P v‖ ≤ C*‖u-v‖ :=
    (convex_ball (0:Plane) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => ((h x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) hb hv hu
  have hv (x : Plane) (hx : x ∈ S) : |P x| ≤ C*‖x‖^2 := by
    have ht := convex_taylor_remainder_bound (convex_ball (0:Plane) R) P
      (fun y hy => (h y hy).1.differentiableAt (by norm_num)) hC.le hl h0 hx
    simpa [hd,hz,Real.norm_eq_abs] using ht
  have hj (j : ℕ) (hj : j ≤ 6+1) (x : Plane) (hx : x ∈ S) :
      R^j * ‖iteratedFDerivWithin ℝ j P S x‖ ≤ C*R^2 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
      ((h x hx).1.of_le (by exact_mod_cast hj)) hx]
    have hxR : ‖x‖ ≤ R := by simpa [S,mem_ball] using
      (show dist x 0 ≤ R from (mem_ball.mp hx).le)
    rcases j with _|_|j
    · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact (hv x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxR 2) hC.le)
    · rw [pow_one,norm_iteratedFDeriv_one]
      have e := hl x hx 0 h0
      simp only [hd,sub_zero] at e
      nlinarith [mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left hxR hC.le)) hr.le]
    · rw [mul_comm]
      exact mul_le_mul ((h x hx).2 _ hj)
        (pow_le_pow_of_le_one hr.le hr1 (by omega)) (by positivity) hC.le
  obtain ⟨hm,he⟩ := scaled_holder_from_jets_uniform (k := 6) (convex_ball (0:Plane) R)
    isOpen_ball ha ha1 hr (by positivity : 0 ≤ C*R^2)
    (fun _ hx _ hy => (dist_triangle_right _ _ (0:Plane)).trans
      (by linarith [mem_ball.mp hx,mem_ball.mp hy]))
    (fun x hx => (h x hx).1.contDiffWithinAt) hj
  refine ⟨hm,he.trans ?_,hv⟩
  have ht : (2:ℝ)^(1-α) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-α ≤ 1 by linarith)
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ C*R^2 by positivity)]

/-- Extend only outside the working chart. The graph and all its derivatives on
the open ball remain those of the actual inverse horizontal projection. -/
theorem criticalBranch_middle_graph :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      ∃ B : Plane → ℝ, Continuous B ∧ B 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
      (∀ x ∈ ball (0 : Plane) δ, ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
        nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = B x ∧
          ContDiffAt ℝ ∞ B x) ∧
      ∀ R : ℝ, 0 < R → R ≤ δ → ∀ α : ℝ, 0 < α → α < 1 →
        MemScaledHolder (ball (0 : Plane) R) 6 α R B ∧
        scaledHolderNorm (ball (0 : Plane) R) 6 α R B ≤ K*R^2 ∧
        ∀ x ∈ ball (0 : Plane) R, |B x| ≤ K*‖x‖^2 := by
  obtain ⟨r,ε,C,_,he,hC,H⟩ := criticalBranch_middleHeight_physical_uniform_jets 7
  obtain ⟨σ,hσ,smooth⟩ := criticalBranch_middle_smooth
  let δ := min ε (min 1 σ)
  have hd : 0 < δ := lt_min he (lt_min one_pos hσ)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδσ : δ ≤ σ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,9*C,hd,by positivity,?_⟩
  intro d hd₀ hd₁ φ c
  let L := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : Plane => c⁻¹ • L w-w
  let W := fun x : Plane => invFunOn (fun w => w+D w) (ball 0 r) (c⁻¹ • x)
  let P := fun x => nativeBoundaryChartHeight c φ.toReal (W x)
  have h := H d hd₀ hd₁ φ
  change P 0 = 0 ∧ HasFDerivAt P 0 0 ∧ ∀ x ∈ closedBall (0 : Plane) ε,
      L (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ ContDiffAt ℝ 7 P x ∧
      ∀ j ≤ 7, ‖iteratedFDeriv ℝ j P x‖ ≤ C at h
  let g : Plane → Plane := fun x => (δ / max δ ‖x‖) • x
  have hg : Continuous g := (continuous_const.div (continuous_const.max continuous_norm)
    (fun x => (hd.trans_le (le_max_left δ ‖x‖)).ne')).smul continuous_id
  have hm : MapsTo g univ (closedBall (0 : Plane) ε) := by
    intro x _
    rw [mem_closedBall,dist_zero_right]
    have hp := hd.trans_le (le_max_left δ ‖x‖)
    dsimp [g]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hd hp),div_mul_eq_mul_div]
    exact le_trans ((div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (le_max_right δ ‖x‖) hd.le)) (min_le_left _ _)
  let B := P ∘ g
  have hB : Continuous B := continuousOn_univ.mp
    ((show ContinuousOn P (closedBall (0:Plane) ε) from fun x hx =>
      (h.2.2 x hx).2.2.1.continuousAt.continuousWithinAt).comp hg.continuousOn hm)
  have eq : EqOn B P (ball 0 δ) := by
    intro x hx
    have hx' : ‖x‖ < δ := by simpa [mem_ball] using hx
    simp [B,g,max_eq_left hx'.le,hd.ne']
  have near (x) (hx : x ∈ ball (0:Plane) δ) : B =ᶠ[𝓝 x] P :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (fun _ hy => eq hy)
  have sub : ball (0:Plane) δ ⊆ closedBall 0 ε :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hz := (eq (mem_ball_self hd)).trans h.1
  have hdB := (h.2.1.congr_of_eventuallyEq (near 0 (mem_ball_self hd))).fderiv
  refine ⟨B,hB,hz,hdB,?_,?_⟩
  · intro x hx
    have hx' := h.2.2 x (sub hx)
    refine ⟨W x,hx'.2.1,hx'.1,(eq hx).symm,smooth d hd₀ hd₁ φ B x
      (lt_of_lt_of_le (by simpa [mem_ball] using hx) hδσ) ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy' := h.2.2 y (sub hy)
    exact ⟨W y,hy'.2.1,hy'.1,(eq hy).symm⟩
  intro R hr hrδ α ha ha1
  have jets (x) (hx : x ∈ ball (0:Plane) R) :
      ContDiffAt ℝ 7 B x ∧ ∀ j ≤ 7, ‖iteratedFDeriv ℝ j B x‖ ≤ C := by
    have hx' := ball_subset_ball hrδ hx
    have hP := (h.2.2 x (sub hx')).2.2
    refine ⟨hP.1.congr_of_eventuallyEq (near x hx'),fun j hj => ?_⟩
    rw [((near x hx').iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact hP.2 j hj
  obtain ⟨hm',hn,hp⟩ := middle_ball_holder hC hr (hrδ.trans hδ1) ha ha1 hz hdB jets
  exact ⟨hm',hn,fun x hx => (hp x hx).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

/-- Uniform middle graphs satisfying the matching-ball and outer-band
requirements of the half-bridge construction for every boundary mark. -/
theorem criticalBranch_middle_matching :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      ∃ B : ℝ → ℝ → ℝ,
      let P := Function.uncurry B
      Continuous P ∧ P 0 = 0 ∧ fderiv ℝ P 0 = 0 ∧
      ∀ τ : ℝ, 0 < τ → Real.sqrt τ ≤ δ →
      let ρ := Real.sqrt τ
      let R := articleInitialErrorMatchingRadius τ
      (∀ x : Plane, ‖x‖ ≤ 4*ρ → ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
        nativeBoundaryHorizontal c φ.toReal w = x ∧ nativeBoundaryChartHeight c φ.toReal w = P x ∧
          ContDiffAt ℝ ∞ P x) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        MemScaledHolder (ball (0 : Plane) R) 6 α R P ∧
        scaledHolderNorm (ball (0 : Plane) R) 6 α R P ≤ K*R^2) ∧
      ∀ x : Plane, physicalRadiusFlatDisplacement x ≤ 4*ρ → |P x| ≤ ρ := by
  obtain ⟨ε,K,he,hK,H⟩ := criticalBranch_middle_graph
  refine ⟨min (ε/8) (1/(16*K)),K,by positivity,hK,?_⟩
  intro d hd hd1 φ c
  obtain ⟨P,hp,hz,hD,hg,h⟩ := H d hd hd1 φ
  refine ⟨Function.curry P,hp,hz,hD,?_⟩
  intro τ ht hs ρ R
  have hr : 0 < ρ := Real.sqrt_pos.mpr ht
  have hu : ρ ≤ ε/8 := hs.trans (min_le_left _ _)
  have hk : ρ*(16*K) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_right _ _))
  have sub (x : Plane) (hx : ‖x‖ ≤ 4*ρ) : x ∈ ball (0 : Plane) ε := by
    rw [mem_ball,dist_zero_right]
    linarith
  refine ⟨fun x hx => hg x (sub x hx),?_,?_⟩
  · intro α ha ha1
    have hR : R = 5/2*ρ := rfl
    have G := h R (by linarith) (by linarith) α ha ha1
    exact ⟨G.1,G.2.1⟩
  intro x hx
  have hnorm := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx
  have hP := (h ε he le_rfl (1/2) (by norm_num) (by norm_num)).2.2 x (sub x hnorm)
  exact hP.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    hK.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hk hr.le]))

/-- The middle graph is smooth of infinite order on the matching disk. -/
def smoothMiddle (τ : ℝ) (B : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ ball (0 : Plane) (articleInitialErrorMatchingRadius τ), ContDiffAt ℝ ∞ (Function.uncurry B) x

theorem smoothMiddle.of_norm {τ : ℝ} (ht : 0 < τ) {B : ℝ → ℝ → ℝ}
    (h : ∀ x : Plane, ‖x‖ ≤ 4*Real.sqrt τ → ContDiffAt ℝ ∞ (Function.uncurry B) x) :
    smoothMiddle τ B := by
  intro x hx
  rw [mem_ball,dist_zero_right] at hx
  unfold articleInitialErrorMatchingRadius articleInitialErrorRho at hx
  exact h x (by linarith [Real.sqrt_pos.mpr ht])

end SteklovLean.Realization.Finite.BridgeScale
