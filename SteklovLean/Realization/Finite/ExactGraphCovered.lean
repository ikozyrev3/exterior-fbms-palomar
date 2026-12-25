module

public import SteklovLean.Realization.Finite.CoveredResidualPullback
public import SteklovLean.Realization.Finite.ExactGraphResidual

@[expose] public section

/-! Exact graph comparison on the covered horizontal ball. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function
open scoped NNReal
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual tube error and graph Taylor errors remain quadratic after
reparametrizing by the covered horizontal inverse. -/
theorem exact_graph_residual_on_covered_ball
    (k : ℕ) {a I K D E : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hI : 0 ≤ I) (hK : 0 ≤ K) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S T : Set Plane} (b u : Plane → ℝ)
      (g d : Plane → Plane) (e : Plane → Plane × ℝ) {r R ε : ℝ},
      Convex ℝ S → IsOpen S → Convex ℝ T → IsOpen T → S ⊆ T →
      0 < R → R ≤ r → r ≤ 1 → Metric.closedBall 0 R ⊆ S →
      0 ≤ ε → ε ≤ 1 → 9*D*ε ≤ 1/3 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder T (k+4) a r b →
      ScaledHolder.scaledHolderNorm T (k+4) a r b ≤ 1 →
      ScaledHolder.MemScaledHolder T (k+2) a r u →
      ScaledHolder.scaledHolderNorm T (k+2) a r u ≤ ε →
      ScaledHolder.MemScaledHolder S (k+2) a r g →
      ScaledHolder.scaledHolderNorm S (k+2) a r g ≤ K*r →
      ScaledHolder.MemScaledHolder S (k+3) a r (id : Plane → Plane) →
      ScaledHolder.scaledHolderNorm S (k+3) a r (id : Plane → Plane) ≤ I*r →
      ScaledHolder.MemScaledHolder S (k+3) a r d →
      ScaledHolder.scaledHolderNorm S (k+3) a r d ≤ D*ε*r →
      ScaledHolder.MemScaledHolder S (k+1) a r e →
      ScaledHolder.scaledHolderNorm S (k+1) a r e ≤ E*ε^2 →
      LipschitzOnWith (1/2 : ℝ≥0) d S →
      (∀ x ∈ S, fderiv ℝ b x = innerSL ℝ (g x)) →
      (∀ x ∈ S, d x = articleGraphChangeHorizontalShift (g x) (u x) + (e x).1) →
      (∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T) →
      let U := Metric.ball (d 0) (R/2)
      let p := invFunOn (fun x => x+d x) S
      let w := fun x => b x + (articleGraphChangeFirstVariation (g x) (u x)).2 +
        (e x).2 - b (x+d x) - u (x+d x)
      ScaledHolder.MemScaledHolder U (k+1) a r (w ∘ p) ∧
        ScaledHolder.scaledHolderNorm U (k+1) a r (w ∘ p) ≤ C*ε^2 := by
  obtain ⟨A,hA,hab⟩ := exactGraphResidual_all_norm (k+1) ha ha1 hI hK hD hE
  obtain ⟨H,hH,htrans⟩ := uniform_covered_residual_pullback (E := Plane) (G := ℝ)
    k ha ha1 (by positivity : 0 ≤ 3*D) (by norm_num : (1/2:ℝ≥0) < 1)
  refine ⟨H*A,mul_nonneg hH hA,?_⟩
  intro S T b u g d e r R ε hs ho ht hto hsub hR hRr hr1 hball he he1 hsmall
    hds hdt hb hbN hu huN hg hgN hi hiN hd hdN heM heN hl hgrad hdx hmix
  have hr := hR.trans_le hRr
  obtain ⟨hw,hwN⟩ := hab b u g d e hs ho ht hto hsub hr hr1 he hsmall hds hdt
    hb hbN hu huN hg hgN hi hiN hd hdN heM heN hgrad hdx hmix
  have hdN' : ScaledHolder.scaledHolderNorm S (k+2) a r d ≤ (3*D)*r := by
    have hh := (scaledHolder_open_lower hs ho hd (by omega : k+2 ≤ k+3) hds).2
    have h1 := mul_le_mul_of_nonneg_right he1 (mul_nonneg hD hr.le)
    nlinarith only [hh, hdN, h1]
  have hd' := (scaledHolder_open_lower hs ho hd (by omega : k+2 ≤ k+3) hds).1
  have hh := htrans ho d _ hR hRr hball hd' hdN' hl
    (fun x hx => hd'.2.2.2.1.contDiffAt (ho.mem_nhds hx)) hw
  have hrad : (1:ℝ) - (↑(1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
  rw [hrad, show (1/2:ℝ)*R = R/2 by ring] at hh
  exact ⟨hh.1, hh.2.trans ((mul_le_mul_of_nonneg_left hwN hH).trans_eq (by ring))⟩


end SteklovLean.Realization.Finite


