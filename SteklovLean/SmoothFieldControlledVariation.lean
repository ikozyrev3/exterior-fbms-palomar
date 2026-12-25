module

public import Mathlib.Analysis.ODE.Gronwall
public import SteklovLean.SmoothFieldTaylorRemainder
public import SteklovLean.SmoothFieldVariationalFlow

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold

@[expose] public section

/-! Simultaneous, source-derived estimates for the constructed variational
family, on one spatial region and one initial-data/time neighborhood. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldControlledVariation
open SmoothFieldTaylorRemainder SmoothFieldVariationalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_controlled_family {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ K C : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      (∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ (x, t)).1 ∈ U ∧ ‖fderiv ℝ f (Φ (x, t)).1‖ ≤ K ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t ∧
        HasDerivAt (fun s => (Φ (x, s)).2)
          ((fderiv ℝ f (Φ (x, t)).1).comp (Φ (x, t)).2) t) ∧
      ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        ‖f (Φ (y, t)).1 - f (Φ (x, t)).1 -
          (fderiv ℝ f (Φ (x, t)).1) ((Φ (y, t)).1 - (Φ (x, t)).1)‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨r, D, hr, hsub, hLip, hTaylor⟩ := exists_local_quadratic_remainder hU hf hx
  let K := ‖fderiv ℝ f x₀‖ + (D : ℝ) * r
  have hnorm : ∀ z ∈ ball x₀ r, ‖fderiv ℝ f z‖ ≤ K := by
    intro z hz
    have hz' : ‖z - x₀‖ ≤ r := by simpa only [dist_eq_norm] using (mem_ball.mp hz).le
    calc
      _ ≤ ‖fderiv ℝ f z - fderiv ℝ f x₀‖ + ‖fderiv ℝ f x₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (fderiv ℝ f z - fderiv ℝ f x₀) (fderiv ℝ f x₀)
      _ ≤ (D : ℝ) * ‖z - x₀‖ + ‖fderiv ℝ f x₀‖ :=
        add_le_add (hLip.norm_sub_le hz (mem_ball_self hr)) le_rfl
      _ ≤ K := by dsimp [K]; nlinarith [D.coe_nonneg]
  obtain ⟨δ, Φ, L, hδ, hc, h0, hlip, hode⟩ := exists_lipschitz_variational_family
    isOpen_ball (hf.mono hsub) (mem_ball_self hr)
  refine ⟨δ, K, (D : ℝ) * (L : ℝ) ^ 2, Φ, hδ, hc, h0, ?_, ?_⟩
  · intro x hx t ht
    have h := hode x hx t ht
    exact ⟨hsub h.1, hnorm _ h.1, h.2⟩
  · intro x hx y hy t ht
    apply quadratic_forcing (convex_ball x₀ r)
      (fun z hz => (hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp))
      hLip (hode x hx t ht).1 (hode y hy t ht).1
    exact (norm_fst_le (Φ (y, t) - Φ (x, t))).trans ((hlip t ht).norm_sub_le hy hx)


lemma gronwall_zero_mul (K C q t : ℝ) :
    gronwallBound 0 K (C * q) t = gronwallBound 0 K C t * q := by
  unfold gronwallBound
  split_ifs <;> ring


end SteklovLean.SmoothFieldControlledVariation

namespace SteklovLean.RiemannianSmoothChristoffel
open Bundle Manifold Module ClosableManifold
open scoped Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

end SteklovLean.RiemannianSmoothChristoffel


