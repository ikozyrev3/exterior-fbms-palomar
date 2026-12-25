module

public import SteklovLean.Realization.Finite.AnnulusGraphJacobiHolder
public import SteklovLean.Realization.Finite.ScaledTraceInputs

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1500000

theorem base_control {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {S T : Set Plane} {c t θ r : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α r u → (∀ x ∈ T, JacobiAt c u x) →
      (∀ x ∈ T, ‖baseJet c x‖ ≤ K) ∧
      ∀ x ∈ T, ∀ y ∈ T, dist (baseJet c x) (baseJet c y) ≤ K*dist x y^α := by
  obtain ⟨K,hK,h⟩ := unit_data ha ha1
  refine ⟨K,hK,?_⟩
  intro S T c t θ r u hc hc1 hp ho hv hs ht hu hj
  obtain ⟨h₁,h₂⟩ := h hc hc1 hp ho hv hs ht (hu.change_radius one_pos) le_rfl hj
  exact ⟨fun x hx => (h₁ x hx).1,fun x hx y hy => (h₂ x hx y hy).1⟩

theorem base_components (c : ℝ) (x : Plane) :
    baseJet c x = (annulusNormal x.1 x.2,annulusTimeVector c x.1 x.2,
      annulusAngleVector c x.1 x.2,radial c x.1 x.2,-radial c x.1 x.2,
      deriv (fun s => annulusAngleVector c s x.2) x.1) := by
  rcases x with ⟨t,θ⟩
  simp only [baseJet,jet,surfaceJet,one_smul]
  rw [show deriv (fun s => annulusPosition c s θ) = fun s => annulusTimeVector c s θ
        from funext fun s => (annulus_time_derivative c s θ).deriv,
      show deriv (annulusPosition c t) = annulusAngleVector c t
        from funext fun y => (annulus_angle_derivative c t y).deriv,
      show (fun s => deriv (annulusPosition c s) θ) = fun s => annulusAngleVector c s θ
        from funext fun s => (annulus_angle_derivative c s θ).deriv,
      (time_second c t θ).deriv,(angle_second c t θ).deriv]

theorem scaled_second_components (r : ℝ) (u : Plane → ℝ) (x : Plane) :
    (scaledVariation r u x).2.2.2 = r^2 • (variationJet u x).2.2.2 := by
  simp only [scaledVariation,variationJet,jet,surfaceJet,Prod.smul_snd,one_smul,sq,
    mul_smul]
  rfl

theorem base_radius {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (x : Plane) :
    annulusRadius c x.1 = ‖(baseJet c x).2.1‖ := by
  rw [base_components]
  symm
  rw [← sq_eq_sq₀ (norm_nonneg _) (annulusRadius_pos hc hc1 x.1).le,
    ← real_inner_self_eq_norm_sq]
  exact annulus_time_metric hc hc1 x.1 x.2

theorem curvature_ratio {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : 1/2 ≤ annulusRadius c t) (hs : 1/2 ≤ annulusRadius c s) :
    |curvature c t / annulusRadius c s| ≤ 4 := by
  have hn := neckScale_pos hc hc1
  have hp := annulusRadius_pos hc hc1 t
  have hq := annulusRadius_pos hc hc1 s
  have he : neckScale c ≤ annulusRadius c t :=
    le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
  rw [curvature,abs_of_pos (by positivity),div_le_iff₀ hq]
  exact le_trans (b := 2) ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) (by linarith)

theorem curvature_pair {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht : 1/2 ≤ annulusRadius c t) (hs : 1/2 ≤ annulusRadius c s) :
    |curvature c t - curvature c s| ≤ 8 * |annulusRadius c t - annulusRadius c s| := by
  have hp := annulusRadius_pos hc hc1 t
  have hq := annulusRadius_pos hc hc1 s
  have e : curvature c t - curvature c s =
      (curvature c t / annulusRadius c s + curvature c s / annulusRadius c t) *
        (annulusRadius c s - annulusRadius c t) := by
    unfold curvature
    field_simp
    ring
  rw [e,abs_mul,abs_sub_comm (annulusRadius c s)]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    ((add_le_add (curvature_ratio hc hc1 ht hs) (curvature_ratio hc hc1 hs ht)).trans
      (by norm_num))) (abs_nonneg _)


