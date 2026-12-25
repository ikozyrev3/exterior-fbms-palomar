module

public import SteklovLean.Realization.Finite.ScaledTraceVectors

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1500000

variable {c r a M K α : ℝ} {u : Plane → ℝ} {x y : Plane}

theorem normalized_scalar_bound (hc : 0 < c) (hc1 : c < 1)
    (hl : 1/2 ≤ annulusRadius c x.1) (hk : 1 ≤ K) (hb : ‖baseJet c x‖ ≤ K)
    (hr : 0 < r) (hr1 : r ≤ 1) (hm : 1 ≤ M) (ha : |a| ≤ r^2) (hs : |a| *M ≤ r)
    (hu : |u x| ≤ M) (hd : r*‖fderiv ℝ u x‖ ≤ M) :
    ‖(normalizedPoint c r a M u x).1‖ ≤ 8*K := by
  have hp : 0 < M := by linarith
  have h1 : 1 ≤ 8*K := by linarith
  have hL : annulusRadius c x.1 ≤ 8*K := by
    rw [base_radius hc hc1 x]
    simp only [Prod.norm_def,max_le_iff] at hb
    exact hb.2.1.trans (by linarith)
  have hn : ‖(baseJet c x).1‖ ≤ 8*K := by
    rw [Prod.norm_def,max_le_iff] at hb
    exact hb.1.trans (by linarith)
  have hT : ‖Real.tanh x.1‖ ≤ 8*K :=
    (PiLp.norm_apply_le (baseJet c x).1 (2 : Fin 3)).trans hn
  have hC : ‖curvature c x.1‖ ≤ 8*K := by
    have h := neckScale_pos hc hc1
    have he : neckScale c ≤ annulusRadius c x.1 :=
      le_mul_of_one_le_right h.le (Real.one_le_cosh _)
    have hl' := annulusRadius_pos hc hc1 x.1
    rw [Real.norm_eq_abs,curvature,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (annulusRadius c x.1)),
      mul_le_mul_of_nonneg_right hk (sq_nonneg (annulusRadius c x.1))]
  have hM (z : ℝ) (hz : |z| ≤ M) : ‖M⁻¹*z‖ ≤ 8*K := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < M⁻¹)]
    exact le_trans ((inv_mul_le_iff₀ hp).mpr (by simpa using hz : |z| ≤ M*1)) h1
  have hv (v : Plane) (hv : ‖v‖ = 1) : ‖M⁻¹*(r*fderiv ℝ u x v)‖ ≤ 8*K := by
    apply hM
    rw [abs_mul,abs_of_pos hr,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm v) hr.le).trans
      (by simpa [hv] using hd)
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  fin_cases i
  · exact (show ‖annulusRadius c x.1‖ ≤ 8*K by rwa [Real.norm_eq_abs,abs_of_pos (annulusRadius_pos hc hc1 _)])
  · exact hC
  · exact hT
  · exact hM _ hu
  · exact hv (1,0) (by simp [Prod.norm_def])
  · exact hv (0,1) (by simp [Prod.norm_def])
  · change ‖r‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos hr]
    exact hr1.trans h1
  · change ‖a*M‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    exact hs.trans (hr1.trans h1)
  · change ‖a/r*M‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hr,abs_of_pos hp,div_mul_eq_mul_div]
    exact (div_le_one_of_le₀ hs hr.le).trans h1
  · change ‖a/r^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < r^2)]
    exact (div_le_one_of_le₀ ha (sq_nonneg _)).trans h1
  · change ‖M⁻¹‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (inv_le_one_of_one_le₀ hm).trans h1

theorem normalized_scalar_pair (hc : 0 < c) (hc1 : c < 1)
    (hl : 1/2 ≤ annulusRadius c x.1) (hl' : 1/2 ≤ annulusRadius c y.1)
    (hk : 1 ≤ K) (hb : dist (baseJet c x) (baseJet c y) ≤ K*dist x y^α)
    (hr : 0 < r) (hr1 : r ≤ 1) (hα : 0 < α) (hm : 0 < M)
    (hu : r^α * ‖u x-u y‖ ≤ 2*M*dist x y^α)
    (hd : r^α * (r*‖fderiv ℝ u x-fderiv ℝ u y‖) ≤ 2*M*dist x y^α) (a : ℝ) :
    r^α * dist (normalizedPoint c r a M u x).1 (normalizedPoint c r a M u y).1 ≤
      8*K*dist x y^α := by
  have hK : 0 < K := by linarith
  have hi := Real.rpow_le_one hr.le hr1 hα.le
  simp only [Prod.dist_eq,max_le_iff] at hb
  have hL : |annulusRadius c x.1 - annulusRadius c y.1| ≤ K*dist x y^α := by
    rw [base_radius hc hc1 x,base_radius hc hc1 y]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← dist_eq_norm]; exact hb.2.1)
  have hT : ‖Real.tanh x.1-Real.tanh y.1‖ ≤ K*dist x y^α :=
    (PiLp.norm_apply_le ((baseJet c x).1-(baseJet c y).1) (2 : Fin 3)).trans
      (by rw [← dist_eq_norm]; exact hb.1)
  let D := 8*K*dist x y^α / r^α
  have hD : 0 ≤ D := by unfold D; positivity
  have h8 : 8*(K*dist x y^α) ≤ D := by
    unfold D
    rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hi
  have h1 : K*dist x y^α ≤ D := (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans h8
  have hM (z w : ℝ) (hz : r^α * ‖z-w‖ ≤ 2*M*dist x y^α) : ‖M⁻¹*z-M⁻¹*w‖ ≤ D := by
    unfold D
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_le_iff₀ hm,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    apply hz.trans
    rw [← mul_assoc M]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hv (v : Plane) (hv : ‖v‖ = 1) :
      ‖M⁻¹*(r*fderiv ℝ u x v)-M⁻¹*(r*fderiv ℝ u y v)‖ ≤ D := by
    apply hM
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos hr]
    have he := (fderiv ℝ u x-fderiv ℝ u y).le_opNorm v
    rw [hv,mul_one] at he
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr.le) (by positivity)).trans hd
  rw [mul_comm,← le_div_iff₀ (by positivity),dist_eq_norm,pi_norm_le_iff_of_nonneg hD]
  intro i
  fin_cases i
  · exact (show ‖annulusRadius c x.1-annulusRadius c y.1‖ ≤ D by rw [Real.norm_eq_abs]; exact hL.trans h1)
  · change ‖curvature c x.1-curvature c y.1‖ ≤ D
    rw [Real.norm_eq_abs]
    exact (curvature_pair hc hc1 hl hl').trans ((mul_le_mul_of_nonneg_left hL (by norm_num)).trans h8)
  · exact hT.trans h1
  · exact hM _ _ hu
  · exact hv (1,0) (by simp [Prod.norm_def])
  · exact hv (0,1) (by simp [Prod.norm_def])
  all_goals simpa [normalizedPoint,profilePoint] using hD
theorem normalized_control {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S T : Set Plane} {c t θ r M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 → 1 ≤ M → |a| ≤ r^2 → |a| *M ≤ r →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, JacobiAt c u x) →
      let F := fun x => normalizedPoint c r a M u x
      (∀ x ∈ T, ‖F x‖ ≤ B) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^α * dist (F x) (F y) ≤ B*dist x y^α := by
  obtain ⟨K,hK,h⟩ := base_control ha ha1
  obtain ⟨C,hC,g⟩ := vector_control ha ha1
  refine ⟨max (8*K) C,le_max_of_le_right hC,?_⟩
  intro S T c t θ r M a u hc hc1 hp ho hv hs ht hd hr1 hm ham hsm hu hn hj F
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp ho hv hs ht hu hj
  have hm' : 0 < M := by linarith
  obtain ⟨g₁,g₂⟩ := g (a := a) hc hc1 hp ho hv hs ht hd hr1 hm' hu hn hj
  have hr := hu.2.2.1
  constructor
  · intro x hx
    rw [Prod.norm_def]
    refine max_le_max (normalized_scalar_bound hc hc1 (hj x hx).2.1 hK (h₁ x hx)
      hr hr1 hm ham hsm ?_ ?_) (g₁ x hx)
    · simpa [norm_iteratedFDeriv_zero] using
        (closed_jet_bound ho hu (show 0 ≤ 2 by decide) (ht hx) (hj x hx).1).trans hn
    · simpa [norm_iteratedFDeriv_one] using
        (closed_jet_bound ho hu (show 1 ≤ 2 by decide) (ht hx) (hj x hx).1).trans hn
  intro x hx y hy
  rw [Prod.dist_eq,mul_max_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by positivity)]
  exact max_le_max (normalized_scalar_pair hc hc1 (hj x hx).2.1 (hj y hy).2.1 hK
    (h₂ x hx y hy) hr hr1 ha hm'
    (scalar_pair ho hv hd hu hn (ht hx) (ht hy) (hj x hx).1.continuousAt (hj y hy).1.continuousAt)
    (scalar_gradient_pair ho hv hd hu hn (ht hx) (ht hy) (hj x hx).1 (hj y hy).1) a) (g₂ x hx y hy)
theorem scaled_euclidean_holder {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S T : Set Plane} {c t θ r M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 → 1 ≤ M → |a| ≤ r^2 → |a| *M ≤ r → |a| *M ≤ 1/4 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, JacobiAt c u x) →
      let F := fun x => r^2 * euclideanTrace c (a • u) x
      (∀ x ∈ T, |F x| ≤ B*a^2*M^3) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^α * |F x-F y| ≤ B*a^2*M^3*dist x y^α := by
  obtain ⟨K,hK,h⟩ := normalized_control ha ha1
  obtain ⟨C,hC,g₁,g₂⟩ := profile_control K
  refine ⟨C+C*K,by positivity,?_⟩
  intro S T c t θ r M a u hc hc1 hp ho hv hs ht hd hr1 hm ham hsm hq hu hn hj F
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp ho hv hs ht hd hr1 hm ham hsm hu hn hj
  have hm' : 0 < M := by linarith
  have hr := hu.2.2.1
  let P := normalizedPoint c r a M u
  have small (x) (hx : x ∈ T) : |a*u x| ≤ 1/4 := by
    rw [abs_mul]
    apply le_trans _ hq
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [norm_iteratedFDeriv_zero] using
      (closed_jet_bound ho hu (show 0 ≤ 2 by decide) (ht hx) (hj x hx).1).trans hn
  have reg (x) (hx : x ∈ T) : ‖P x‖ ≤ K ∧ 1/8 ≤ ‖profileArea (P x)‖ :=
    ⟨h₁ x hx,normalized_regular hc hc1 (hj x hx).2.1 hm' (small x hx)⟩
  have he (x) (hx : x ∈ T) : F x = a^2 * (M^3 * profileTrace (P x)) :=
    normalized_eq hc hc1 (hj x hx) hr hm' (small x hx)
  constructor
  · intro x hx
    rw [he x hx,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_pos (by positivity : 0 < M^3)]
    calc
      _ ≤ a^2 * (M^3 * (C+C*K)) := by
        have hh := (g₁ _ (reg x hx)).trans (le_add_of_nonneg_right (mul_nonneg hC hK))
        gcongr
      _ = _ := by ring
  intro x hx y hy
  rw [he x hx,he y hy,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),
    abs_of_pos (by positivity : 0 < M^3)]
  calc
    _ ≤ r^α * (a^2 * (M^3 * (C*dist (P x) (P y)))) := by
      gcongr
      exact g₂ _ (reg x hx) _ (reg y hy)
    _ = a^2*M^3*C*(r^α * dist (P x) (P y)) := by ring
    _ ≤ a^2*M^3*C*(K*dist x y^α) :=
      mul_le_mul_of_nonneg_left (h₂ x hx y hy) (by positivity)
    _ = C*K*a^2*M^3*dist x y^α := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC


