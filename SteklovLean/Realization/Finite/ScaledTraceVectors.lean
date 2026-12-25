module

public import SteklovLean.Realization.Finite.ScaledTraceBase
public import SteklovLean.Realization.Finite.ScaledTraceProfile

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

def packVectors (X V : SurfaceJet) : Fin 8 → E :=
  ![X.2.1,X.2.2.1,X.2.2.2.1,X.2.2.2.2.2,X.1,V.2.2.2.1,V.2.2.2.2.1,V.2.2.2.2.2]

theorem pack_bound (X V : SurfaceJet) :
    ‖packVectors X V‖ ≤ max ‖X‖ ‖V‖ := by
  have h := le_max_left ‖X‖ ‖V‖
  have g := le_max_right ‖X‖ ‖V‖
  generalize max ‖X‖ ‖V‖ = b at *
  rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)]
  simp only [Prod.norm_def,max_le_iff] at h g
  intro i
  fin_cases i <;> first
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2.2
    | exact h.1
    | exact g.2.2.2.1
    | exact g.2.2.2.2.1
    | exact g.2.2.2.2.2

theorem pack_pair (X V Y W : SurfaceJet) :
    dist (packVectors X V) (packVectors Y W) ≤ max (dist X Y) (dist V W) := by
  simp only [dist_eq_norm]
  rw [show packVectors X V - packVectors Y W = packVectors (X-Y) (V-W) by
    funext i; fin_cases i <;> rfl]
  exact pack_bound _ _

theorem normalized_vectors (c r a M : ℝ) (u : Plane → ℝ) (x : Plane) :
    (normalizedPoint c r a M u x).2 =
      packVectors (baseJet c x) (M⁻¹ • scaledVariation r u x) := by
  rw [base_components]
  simp only [packVectors,Prod.smul_snd,Prod.smul_fst,scaled_second_components]
  rfl

theorem vector_control {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {S T : Set Plane} {c t θ r M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 → 0 < M →
      MemScaledHolder S 2 α r u → scaledHolderNorm S 2 α r u ≤ M →
      (∀ x ∈ T, JacobiAt c u x) →
      let F := fun x => (normalizedPoint c r a M u x).2
      (∀ x ∈ T, ‖F x‖ ≤ B) ∧
      ∀ x ∈ T, ∀ y ∈ T, r^α * dist (F x) (F y) ≤ B*dist x y^α := by
  obtain ⟨K,hK,h⟩ := base_control ha ha1
  obtain ⟨C,hC,g⟩ := variation_control ha ha1
  have hk : 0 < K := by linarith
  refine ⟨K+2*C,by positivity,?_⟩
  intro S T c t θ r M a u hc hc1 hp ho hv hs ht hd hr1 hm hu hn hj F
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp ho hv hs ht hu hj
  obtain ⟨g₁,g₂⟩ := g hc hc1 hp ho hv hs ht hd hr1 hu hn (fun x hx => (hj x hx).1)
  have hr := hu.2.2.1
  have hi : r^α ≤ 1 := Real.rpow_le_one hr.le hr1 ha.le
  simp only [F,normalized_vectors]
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


