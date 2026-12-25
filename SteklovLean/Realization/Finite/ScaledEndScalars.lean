module

public import SteklovLean.Realization.Finite.ScaledEndVectors

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1500000

variable {c t r a M K α : ℝ} {u : Plane → ℝ} {x y : Plane}

theorem end_radius_norm (hc : 0 < c) (hc1 : c < 1) (t : ℝ) (x : Plane) :
    (annulusRadius c t)⁻¹ * annulusRadius c x.1 = ‖(endJet c t x).2.1‖ := by
  rw [endJet_eq,rescaleJet,Prod.smul_fst,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (annulusRadius_pos hc hc1 t)),base_radius hc hc1 x]

theorem end_curvature_bound {s v : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hs : 0 < s) (hv : s ≤ 2*annulusRadius c v) :
    |s*curvature c v| ≤ 2 := by
  have hn := neckScale_pos hc hc1
  have hp := annulusRadius_pos hc hc1 v
  have he : neckScale c ≤ annulusRadius c v :=
    le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
  rw [curvature,abs_of_pos (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul hv he hn.le (by positivity)]

theorem end_curvature_pair {s v w : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hs : 0 < s) (hv : s ≤ 2*annulusRadius c v) (hw : s ≤ 2*annulusRadius c w) :
    |s*curvature c v - s*curvature c w| ≤
      8 * |s⁻¹*annulusRadius c v - s⁻¹*annulusRadius c w| := by
  have hp := annulusRadius_pos hc hc1 v
  have hq := annulusRadius_pos hc hc1 w
  have haux {v w : ℝ} (h : s ≤ 2*annulusRadius c v) (h' : s ≤ 2*annulusRadius c w) :
      |s*curvature c v * (s/annulusRadius c w)| ≤ 2*2 := by
    have hl := annulusRadius_pos hc hc1 w
    rw [abs_mul,abs_of_pos (by positivity : 0 < s/annulusRadius c w)]
    exact mul_le_mul (end_curvature_bound hc hc1 hs h) ((div_le_iff₀ hl).mpr h')
      (by positivity) (by norm_num)
  have he : s*curvature c v - s*curvature c w =
      (s*curvature c v * (s/annulusRadius c w) + s*curvature c w * (s/annulusRadius c v)) *
      (s⁻¹*annulusRadius c w - s⁻¹*annulusRadius c v) := by
    unfold curvature
    field_simp
    ring
  rw [he,abs_mul,abs_sub_comm (s⁻¹*annulusRadius c w)]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    ((add_le_add (haux hv hw) (haux hw hv)).trans (by norm_num))) (abs_nonneg _)

theorem end_scalar_bound (hc : 0 < c) (hc1 : c < 1)
    (hl : annulusRadius c t ≤ 2*annulusRadius c x.1) (hk : 1 ≤ K) (hb : ‖endJet c t x‖ ≤ K)
    (hr : 0 < r) (hr1 : r ≤ 1) (hm : 1 ≤ M) (ha : |a/annulusRadius c t| ≤ r^2) (hs : |a/annulusRadius c t| *M ≤ r)
    (hu : |u x| ≤ M) (hd : r*‖fderiv ℝ u x‖ ≤ M) :
    ‖(endPoint c (annulusRadius c t) r a M u x).1‖ ≤ 8*K := by
  have ht := annulusRadius_pos hc hc1 t
  have hp : 0 < M := by linarith
  have h1 : 1 ≤ 8*K := by linarith
  have hL : (annulusRadius c t)⁻¹*annulusRadius c x.1 ≤ 8*K := by
    rw [end_radius_norm hc hc1 t x]
    simp only [Prod.norm_def,max_le_iff] at hb
    exact hb.2.1.trans (by linarith)
  have hn : ‖(endJet c t x).1‖ ≤ 8*K := by
    rw [Prod.norm_def,max_le_iff] at hb
    exact hb.1.trans (by linarith)
  have hT : ‖Real.tanh x.1‖ ≤ 8*K :=
    (PiLp.norm_apply_le (endJet c t x).1 (2 : Fin 3)).trans hn
  have hC : ‖annulusRadius c t * curvature c x.1‖ ≤ 8*K := by
    rw [Real.norm_eq_abs]
    exact (end_curvature_bound hc hc1 ht hl).trans (by linarith)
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
  · exact (show ‖(annulusRadius c t)⁻¹*annulusRadius c x.1‖ ≤ 8*K by rw [Real.norm_eq_abs,abs_of_pos (mul_pos (inv_pos.mpr ht) (annulusRadius_pos hc hc1 _))]; exact hL)
  · exact hC
  · exact hT
  · exact hM _ hu
  · exact hv (1,0) (by simp [Prod.norm_def])
  · exact hv (0,1) (by simp [Prod.norm_def])
  · change ‖r‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos hr]
    exact hr1.trans h1
  · change ‖a/annulusRadius c t*M‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    exact hs.trans (hr1.trans h1)
  · change ‖a/r/annulusRadius c t*M‖ ≤ _
    rw [div_right_comm,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hr,abs_of_pos hp,div_mul_eq_mul_div]
    exact (div_le_one_of_le₀ hs hr.le).trans h1
  · change ‖a/r^2/annulusRadius c t‖ ≤ _
    rw [div_right_comm,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < r^2)]
    exact (div_le_one_of_le₀ ha (sq_nonneg _)).trans h1
  · change ‖M⁻¹‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (inv_le_one_of_one_le₀ hm).trans h1

theorem end_scalar_pair (hc : 0 < c) (hc1 : c < 1)
    (hl : annulusRadius c t ≤ 2*annulusRadius c x.1) (hl' : annulusRadius c t ≤ 2*annulusRadius c y.1)
    (hk : 1 ≤ K) (hb : dist (endJet c t x) (endJet c t y) ≤ K*dist x y^α)
    (hr : 0 < r) (hr1 : r ≤ 1) (hα : 0 < α) (hm : 0 < M)
    (hu : r^α * ‖u x-u y‖ ≤ 2*M*dist x y^α)
    (hd : r^α * (r*‖fderiv ℝ u x-fderiv ℝ u y‖) ≤ 2*M*dist x y^α) (a : ℝ) :
    r^α * dist (endPoint c (annulusRadius c t) r a M u x).1 (endPoint c (annulusRadius c t) r a M u y).1 ≤
      8*K*dist x y^α := by
  have hK : 0 < K := by linarith
  have hi := Real.rpow_le_one hr.le hr1 hα.le
  simp only [Prod.dist_eq,max_le_iff] at hb
  have hL : |(annulusRadius c t)⁻¹*annulusRadius c x.1 - (annulusRadius c t)⁻¹*annulusRadius c y.1| ≤ K*dist x y^α := by
    rw [end_radius_norm hc hc1 t x,end_radius_norm hc hc1 t y]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← dist_eq_norm]; exact hb.2.1)
  have hT : ‖Real.tanh x.1-Real.tanh y.1‖ ≤ K*dist x y^α :=
    (PiLp.norm_apply_le ((endJet c t x).1-(endJet c t y).1) (2 : Fin 3)).trans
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
  · exact (show ‖(annulusRadius c t)⁻¹*annulusRadius c x.1-(annulusRadius c t)⁻¹*annulusRadius c y.1‖ ≤ D by rw [Real.norm_eq_abs]; exact hL.trans h1)
  · change ‖annulusRadius c t*curvature c x.1-annulusRadius c t*curvature c y.1‖ ≤ D
    rw [Real.norm_eq_abs]
    exact (end_curvature_pair hc hc1 (annulusRadius_pos hc hc1 t) hl hl').trans ((mul_le_mul_of_nonneg_left hL (by norm_num)).trans h8)
  · exact hT.trans h1
  · exact hM _ _ hu
  · exact hv (1,0) (by simp [Prod.norm_def])
  · exact hv (0,1) (by simp [Prod.norm_def])
  all_goals simpa [endPoint,profilePoint] using hD

theorem end_point_control {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S T : Set Plane} {c t θ r M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 → 1 ≤ M → |a/annulusRadius c t| ≤ r^2 → |a/annulusRadius c t| *M ≤ r →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x) → (∀ x ∈ T, annulusRadius c t ≤ 2*annulusRadius c x.1) →
      let F := fun x => endPoint c (annulusRadius c t) r a M u x
      (∀ x ∈ T, ‖F x‖ ≤ B) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^α * dist (F x) (F y) ≤ B*dist x y^α := by
  obtain ⟨K,hK,h⟩ := end_base_control ha ha1
  obtain ⟨C,hC,g⟩ := end_vector_control ha ha1
  refine ⟨max (8*K) C,le_max_of_le_right hC,?_⟩
  intro S T c t θ r M a u hc hc1 hp hl ho hv hs ht hd hr1 hm ham hsm hu hn hj hL F
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp hl ho hv hs ht hu hj
  have hm' : 0 < M := by linarith
  obtain ⟨g₁,g₂⟩ := g (a := a) hc hc1 hp hl ho hv hs ht hd hr1 hm' hu hn hj
  have hr := hu.2.2.1
  constructor
  · intro x hx
    rw [Prod.norm_def]
    refine max_le_max (end_scalar_bound hc hc1 (hL x hx) hK (h₁ x hx)
      hr hr1 hm ham hsm ?_ ?_) (g₁ x hx)
    · simpa [norm_iteratedFDeriv_zero] using
        (closed_jet_bound ho hu (show 0 ≤ 2 by decide) (ht hx) (hj x hx).1).trans hn
    · simpa [norm_iteratedFDeriv_one] using
        (closed_jet_bound ho hu (show 1 ≤ 2 by decide) (ht hx) (hj x hx).1).trans hn
  intro x hx y hy
  rw [Prod.dist_eq,mul_max_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by positivity)]
  exact max_le_max (end_scalar_pair hc hc1 (hL x hx) (hL y hy) hK
    (h₂ x hx y hy) hr hr1 ha hm'
    (scalar_pair ho hv hd hu hn (ht hx) (ht hy) (hj x hx).1.continuousAt (hj y hy).1.continuousAt)
    (scalar_gradient_pair ho hv hd hu hn (ht hx) (ht hy) (hj x hx).1 (hj y hy).1) a) (g₂ x hx y hy)
theorem scaled_end_holder {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S T : Set Plane} {c t θ r M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 → 1 ≤ M → |a/annulusRadius c t| ≤ r^2 → |a/annulusRadius c t| *M ≤ r → |a| *M ≤ 1/4 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x) → (∀ x ∈ T, annulusRadius c t ≤ 2*annulusRadius c x.1) →
      let F := fun x => (annulusRadius c t)^3 * (r^2 * euclideanTrace c (a • u) x)
      (∀ x ∈ T, |F x| ≤ B*a^2*M^3) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^α * |F x-F y| ≤ B*a^2*M^3*dist x y^α := by
  obtain ⟨K,hK,h⟩ := end_point_control ha ha1
  obtain ⟨C,hC,g₁,g₂⟩ := profile_control K
  refine ⟨C+C*K,by positivity,?_⟩
  intro S T c t θ r M a u hc hc1 hp hl ho hv hs ht hd hr1 hm ham hsm hq hu hn hj hL F
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp hl ho hv hs ht hd hr1 hm ham hsm hu hn hj hL
  have hm' : 0 < M := by linarith
  have hr := hu.2.2.1
  let P := endPoint c (annulusRadius c t) r a M u
  have small (x) (hx : x ∈ T) : |a*u x| ≤ 1/4 := by
    rw [abs_mul]
    apply le_trans _ hq
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [norm_iteratedFDeriv_zero] using
      (closed_jet_bound ho hu (show 0 ≤ 2 by decide) (ht hx) (hj x hx).1).trans hn
  have reg (x) (hx : x ∈ T) : ‖P x‖ ≤ K ∧ 1/8 ≤ ‖profileArea (P x)‖ :=
    ⟨h₁ x hx,endPoint_regular hc hc1 (hj x hx).2.1 (annulusRadius_pos hc hc1 t) (hL x hx) hm' (small x hx)⟩
  have he (x) (hx : x ∈ T) : F x = a^2 * (M^3 * profileTrace (P x)) := by
    have hpos := annulusRadius_pos hc hc1 t
    unfold F P
    rw [endPoint_eq hc hc1 (hj x hx) hpos hr hm' (small x hx)]
    field_simp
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

theorem end_jacobi_smul (P : ℝ) (hj : EndJacobiAt c t u x) :
    EndJacobiAt c t (P • u) x := by
  refine ⟨hj.1.const_smul P,hj.2.1,hj.2.2.1,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,deriv_const_mul_field']
  linear_combination P * hj.2.2.2

theorem end_holder_with_loss {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S T : Set Plane} {c t θ r M a P : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 → 1 ≤ M → 1 ≤ P → |a/annulusRadius c t| ≤ P*r^2 → |a/annulusRadius c t| *M ≤ r → |a| *M ≤ 1/4 →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x) → (∀ x ∈ T, annulusRadius c t ≤ 2*annulusRadius c x.1) →
      let F := fun x => (annulusRadius c t)^3 * (r^2 * euclideanTrace c (a • u) x)
      (∀ x ∈ T, |F x| ≤ B*a^2*M^3*P) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^α * |F x-F y| ≤ B*a^2*M^3*P*dist x y^α := by
  obtain ⟨B,hB,h⟩ := scaled_end_holder ha ha1
  refine ⟨B,hB,?_⟩
  intro S T c t θ r M a P u hc hc1 hp hl ho hv hs ht hd hr1 hm hP ham hsm hq hu hn hj hL F
  have hpos : 0 < P := by linarith
  have he : |a/P/annulusRadius c t| = |a/annulusRadius c t| / P := by
    rw [div_right_comm,abs_div,abs_of_pos hpos]
  have hn' : scaledHolderNorm S 2 α r (P • u) ≤ P*M := by
    rw [scaledHolderNorm_smul S ho.uniqueDiffOn hu,Real.norm_eq_abs,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left hn hpos.le
  have hh := h (a := a/P) hc hc1 hp hl ho hv hs ht hd hr1
    (one_le_mul_of_one_le_of_one_le hP hm)
    (by rw [he,div_le_iff₀ hpos,mul_comm _ P]; exact ham)
    (by rw [he,← mul_assoc,div_mul_cancel₀ _ hpos.ne']; exact hsm)
    (by rw [abs_div,abs_of_pos hpos,← mul_assoc,div_mul_cancel₀ _ hpos.ne']; exact hq)
    (hu.const_smul ho.uniqueDiffOn P) hn' (fun x hx => end_jacobi_smul P (hj x hx)) hL
  dsimp only at hh
  rw [smul_smul,div_mul_cancel₀ _ hpos.ne',
    show B*(a/P)^2*(P*M)^3 = B*a^2*M^3*P by field_simp] at hh
  exact hh


