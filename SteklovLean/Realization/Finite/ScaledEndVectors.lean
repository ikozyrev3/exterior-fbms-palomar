module

public import SteklovLean.Realization.Finite.ScaledEndIdentity
public import SteklovLean.Realization.Finite.ScaledTraceVectors

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1500000

theorem end_base_control {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {S T : Set Plane} {c t θ r : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α r u → (∀ x ∈ T, EndJacobiAt c t u x) →
      (∀ x ∈ T, ‖endJet c t x‖ ≤ K) ∧
      ∀ x ∈ T, ∀ y ∈ T, dist (endJet c t x) (endJet c t y) ≤ K*dist x y^α := by
  obtain ⟨K,hK,h⟩ := end_unit_data ha ha1
  refine ⟨K,hK,?_⟩
  intro S T c t θ r u hc hc1 hp hl ho hv hs ht hu hj
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp hl ho hv hs ht (hu.change_radius one_pos) le_rfl hj
  exact ⟨fun x hx => (h₁ x hx).1,fun x hx y hy => (h₂ x hx y hy).1⟩

variable {a : ℝ}

theorem end_variation_control (ha : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c t θ r M : ℝ} {S T : Set Plane} {u : Plane → ℝ},
    0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
    IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
    MemScaledHolder S 2 a r u → scaledHolderNorm S 2 a r u ≤ M →
    (∀ x ∈ T, ContDiffAt ℝ 2 u x) →
    (∀ x ∈ T, ‖scaledVariation r u x‖ ≤ C*M) ∧
    ∀ x ∈ T, ∀ y ∈ T, r^a * dist (scaledVariation r u x) (scaledVariation r u y) ≤
      2*(C*M)*dist x y^a := by
  obtain ⟨B,hB,hphase⟩ := end_phase_control 2 ha ha1
  let C := (productConstant 2 : ℝ)*B
  refine ⟨C,by unfold C; positivity,?_⟩
  intro c t θ r M S T u hc hc1 hp hl ho hv hs ht hd hr1 hu hn hg
  have hr := hu.2.2.1
  obtain ⟨h,hh⟩ := hphase c t θ hc hc1 hp hl
  have h₀ := memScaledHolder_subset ho.uniqueDiffOn isOpen_ball.uniqueDiffOn hs h
  have h₀' := (scaledHolderNorm_subset_le ho.uniqueDiffOn isOpen_ball.uniqueDiffOn hs h).trans hh
  let L := ContinuousLinearMap.snd ℝ E E
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have h₁ := memScaledHolder_linear_post ho.uniqueDiffOn L h₀
  have hv' := h₁.change_radius hr
  have hv'' : scaledHolderNorm S 2 a r (L ∘ endPhase c t) ≤ B := by
    apply (scaledHolderNorm_radius_le h₁ hr le_rfl (by simpa using hr1 : r ≤ 1*1)).trans
    rw [one_pow,one_mul]
    exact (scaledHolderNorm_linear_post_le ho.uniqueDiffOn L h₀).trans
      ((mul_le_of_le_one_left ENNReal.toReal_nonneg hl).trans h₀')
  let g := fun x : Plane => u x • annulusNormal x.1 x.2
  have hm : MemScaledHolder S 2 a r g := hu.smul hv ho.uniqueDiffOn (by positivity : 0 < 2*r) hd hv'
  have hM := ENNReal.toReal_nonneg.trans hn
  have hm' : scaledHolderNorm S 2 a r g ≤ C*M := by
    apply (scaledHolderNorm_bilinear_le hv ho.uniqueDiffOn 2 (ContinuousLinearMap.lsmul ℝ ℝ)
      hu hv' hd).trans
    unfold C
    rw [mul_right_comm _ B M]
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by positivity)
      ContinuousLinearMap.opNorm_lsmul_le) hn ENNReal.toReal_nonneg (by positivity))
      hv'' ENNReal.toReal_nonneg (by positivity)
  have hgg (x) (hx : x ∈ T) : ContDiffAt ℝ 2 g x :=
    (hg x hx).smul ((global_phase_smooth c x).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).snd
  constructor
  · intro x hx
    have hj (j : ℕ) (hj : j ≤ 2) := (closed_jet_bound ho hm hj (ht hx) (hgg x hx)).trans hm'
    have hb := jet_bound (t := x.1) (θ := x.2) (hgg x hx) hr (M := C*M) (by simpa using hj 1 (by decide)) (hj 2 le_rfl)
    rw [scaledVariation,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
    exact (le_div_iff₀ hr).mp hb
  intro x hx y hy
  rw [dist_eq_norm,scaledVariation,scaledVariation,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact closed_jet_pair ho hv hd hm hm' (ht hx) (ht hy) (hgg x hx) (hgg y hy)

theorem end_normalized_vectors (c t r a M : ℝ) (u : Plane → ℝ) (x : Plane) :
    (endPoint c (annulusRadius c t) r a M u x).2 =
      packVectors (endJet c t x) (M⁻¹ • scaledVariation r u x) := by
  rw [endJet_eq,base_components]
  simp only [packVectors,rescaleJet,Prod.smul_snd,Prod.smul_fst,scaled_second_components]
  rfl

theorem end_vector_control {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S T : Set Plane} {c t θ r M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 → 0 < M →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x) →
      let F := fun x => (endPoint c (annulusRadius c t) r a M u x).2
      (∀ x ∈ T, ‖F x‖ ≤ B) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^α * dist (F x) (F y) ≤ B*dist x y^α := by
  obtain ⟨K,hK,h⟩ := end_base_control ha ha1
  obtain ⟨C,hC,g⟩ := end_variation_control ha ha1
  have hk : 0 < K := by linarith
  refine ⟨K+2*C,by positivity,?_⟩
  intro S T c t θ r M a u hc hc1 hp hl ho hv hs ht hd hr1 hm hu hn hj F
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp hl ho hv hs ht hu hj
  obtain ⟨g₁,g₂⟩ := g hc hc1 hp hl ho hv hs ht hd hr1 hu hn (fun x hx => (hj x hx).1)
  have hr := hu.2.2.1
  have hi : r^α ≤ 1 := Real.rpow_le_one hr.le hr1 ha.le
  simp only [F,end_normalized_vectors]
  constructor
  · intro x hx
    apply (pack_bound _ _).trans
    refine max_le ((h₁ x hx).trans (by linarith)) ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hm]
    exact (g₁ x hx).trans (by nlinarith)
  intro x hx y hy
  apply (mul_le_mul_of_nonneg_left (pack_pair _ _ _ _) (by positivity : 0 ≤ r^α)).trans
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ((mul_le_of_le_one_left dist_nonneg hi).trans ((h₂ x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))) ?_
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_left_comm,inv_mul_le_iff₀ hm,← dist_eq_norm]
  apply (g₂ x hx y hy).trans
  rw [← mul_assoc M]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)


