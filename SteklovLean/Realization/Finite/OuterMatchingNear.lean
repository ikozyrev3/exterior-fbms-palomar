module

public import SteklovLean.Realization.Finite.OuterMatching

@[expose] public section

/-!
# The outer matching annulus over a nearly tangent base

At the half centres of the stacking the base of the auxiliary normal graph is the critical annulus in
the recentered frame. There its value and slope at the centre are of size `ε` and not zero, and the
plateau graph `G` agrees with the vertical graph `B + v` over this base only up to `O(ε²)`.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale AnnulusGraph
set_option maxHeartbeats 1000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- **The outer matching annulus over a nearly tangent base.** Let `v` be a vertical scalar of size
`ε` over a base `B` whose value and slope at the centre are at most `σ ≤ δ R`, and let `G` be a graph
with `‖B + v - G‖ ≤ L ε²` in `C^{2,α}` of the ring. The auxiliary normal exponential graph of the
normal scalar of `v` is the graph of `G + w` with `w = O(ε²)`, and the interpolation between `G` and
`G + w` has the curvature bound of `G` up to `C ε²`. -/
theorem outer_matching_near (half : Bool) {α K r₀ L : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) (hL : 0 ≤ L) (p q : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : AuxGraph.Frame), AuxGraph.Centre half c →
      ∀ (B : Plane → ℝ) (σ : ℝ), AuxGraph.NearJets 6 K r₀ σ B →
      (half = true → AuxGraph.EdgeFlat r₀ B) →
      ∀ (v G : Plane → ℝ) (R ε A : ℝ), 0 < R → R ≤ δ → σ ≤ δ*R → 0 < ε → ε ≤ δ*R →
      MemScaledHolder (AuxGraph.domain half R) 4 α R v →
      scaledHolderNorm (AuxGraph.domain half R) 4 α R v ≤ ε →
      (∀ x ∈ AuxGraph.domain half R, (half = true → 0 < x.ofLp 0) → ContDiffAt ℝ ∞ v x) →
      (∀ x ∈ AuxGraph.ring half R, (half = true → 0 < x.ofLp 0) → ContDiffAt ℝ ∞ G x) →
      MemScaledHolder (AuxGraph.ring half R) 2 α R (fun y => B y+v y-G y) →
      scaledHolderNorm (AuxGraph.ring half R) 2 α R (fun y => B y+v y-G y) ≤ L*ε^2 →
      let g := fun z : ℂ => G (complexPlaneIsometry z)
      MemScaledHolder (matchingRing half R) 4 α R g →
      scaledHolderNorm (matchingRing half R) 4 α R g ≤ R/2 →
      RingBound half α R A (fun x => R^2*graphCurv half g x) →
      ∃ w : Plane → ℝ,
        let H := fun z : ℂ => g z+w (complexPlaneIsometry z)
        ringJet half R (physicalPregluingBlend (p*R) (q*R) g H) ∧
        RingBound half α R (A+C*ε^2)
          (fun x => R^2*graphCurv half (physicalPregluingBlend (p*R) (q*R) g H) x) ∧
        (∀ y ∈ AuxGraph.ring half R, |w y| ≤ C*ε^2) ∧
        ∀ y ∈ AuxGraph.ring half R, ∃ x : Plane, ‖x-y‖ ≤ C*ε*R ∧ 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧
          (half = true → 0 ≤ x.ofLp 0 ∧ (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
          ∀ x' : Plane, 5*R/8 < ‖x'‖ → ‖x'‖ < 35*R/8 → (half = true → 0 ≤ x'.ofLp 0) →
            (ExpEndpoint (AuxGraph.chart half c (AuxGraph.emb x' (B x')))
              (AuxGraph.normal half c (AuxGraph.emb x' (B x')) (AuxGraph.grad B x'))
              (AuxGraph.scalar half (AuxGraph.emb x' (B x')) (AuxGraph.grad B x') (v x'))
              (AuxGraph.chart half c (AuxGraph.emb y (G y+w y))) ↔ x' = x) := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,graph⟩ :=
    AuxGraph.vertical_auxiliary_graphs_near 1 (by norm_num) half ha ha1 hK hr₀
  obtain ⟨r₁,c₁,C₂,hr₁,hc₁,hC₂,blend⟩ := blend_from 0 half ha ha1 p q
  let N := L+C₁+1
  have hN : 0 < N := by unfold N; positivity
  let δ := min (min δ₁ (min r₁ 1)) (min (c₁/N) (r₀/8))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,N+C₂*N,hδ,by positivity,?_⟩
  intro c hc B σ hB he v G R ε A hR hRδ hσ hε hεR hv hn sv sG' me ne g mG nG hA
  have d₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d₂ : δ ≤ r₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d₃ : δ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have d₄ : δ ≤ c₁/N := (min_le_right _ _).trans (min_le_left _ _)
  have d₅ : δ ≤ r₀/8 := (min_le_right _ _).trans (min_le_right _ _)
  have dR := mul_le_mul_of_nonneg_right d₁ hR.le
  obtain ⟨w₀,mw₀,nw₀,q'⟩ := graph c hc B σ hB he v R ε hR (hRδ.trans d₁) (hσ.trans dR)
    (hεR.trans dR) hv hn
  let w : Plane → ℝ := fun y => (B y+v y-G y)+w₀ y
  let φ := complexPlaneIsometry
  have f0 (z : ℂ) : (φ z).ofLp 0 = z.re := rfl
  have nφ (z : ℂ) : ‖φ z‖ = ‖z‖ := φ.norm_map z
  have eR : φ ⁻¹' AuxGraph.ring half R = matchingRing half R := by
    ext z
    cases half <;>
      simp [AuxGraph.ring,matchingRing,complexHalfAnnulus,closedAnnulus,nφ,f0,and_assoc]
  have uR := AuxGraph.ring_unique half hR
  have mw : MemScaledHolder (AuxGraph.ring half R) 2 α R w := me.add mw₀ uR
  have nw : scaledHolderNorm (AuxGraph.ring half R) 2 α R w ≤ N*ε^2 := by
    refine (scaledHolderNorm_add_le uR me mw₀).trans ((add_le_add ne nw₀).trans ?_)
    unfold N; nlinarith [sq_nonneg ε]
  have mw' := (memScaledHolder_isometry_iff φ _ uR w 2 α R).mpr mw
  have nw' := (scaledHolderNorm_isometry φ _ uR w 2 α R mw).trans_le nw
  rw [eR] at mw' nw'
  have inner {z : ℂ} (hz : z ∈ ringP half R) : φ z ∈ AuxGraph.ring half R ∧
      φ z ∈ AuxGraph.domain half R ∧ (half = true → 0 < (φ z).ofLp 0) := by
    have h₁ := hz.1; have h₂ := hz.2.1
    rw [← nφ] at h₁ h₂
    exact ⟨⟨h₁.le,h₂.le,fun h => (hz.2.2 h).le⟩,⟨by linarith,by linarith,fun h => (hz.2.2 h).le⟩,
      hz.2.2⟩
  have sG : ContDiffOn ℝ ∞ g (ringP half R) := by
    intro z hz
    obtain ⟨i₁,_,i₃⟩ := inner hz
    exact ((sG' _ i₁ i₃).comp z φ.contDiff.contDiffAt).contDiffWithinAt
  have sw : ContDiffOn ℝ ∞ (w ∘ φ) (ringP half R) := by
    intro z hz
    obtain ⟨i₁,i₂,i₃⟩ := inner hz
    obtain ⟨x,_,a₂,a₃,a₄,a₅,_⟩ := q' (φ z) i₁
    have s₀ : ContDiffAt ℝ ∞ w₀ (φ z) := by
      refine a₅ (sv x ⟨by linarith,by linarith,fun h => (a₄ h).1⟩ fun h => ?_) (sv _ i₂ i₃) i₃
      exact lt_of_le_of_ne (a₄ h).1 fun e => (i₃ h).ne' ((a₄ h).2.mp e.symm)
    have b : ContDiffAt ℝ ∞ B (φ z) := hB.smooth.contDiffAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff,nφ]; linarith [hz.2.1]))
    have s₁ : ContDiffAt ℝ ∞ w (φ z) := ((b.add (sv _ i₂ i₃)).sub (sG' _ i₁ i₃)).add s₀
    exact (s₁.comp z φ.contDiff.contDiffAt).contDiffWithinAt
  have small : N*ε^2 ≤ c₁*R := by
    have h₁ : ε ≤ R := hεR.trans (mul_le_of_le_one_left hR.le d₃)
    have h₂ : ε ≤ c₁/N := by
      refine hεR.trans ((mul_le_mul d₄ (hRδ.trans d₃) hR.le (by positivity)).trans (by rw [mul_one]))
    have h₃ := (le_div_iff₀ hN).mp h₂
    calc N*ε^2 = ε*N*ε := by ring
      _ ≤ c₁*R := mul_le_mul h₃ h₁ hε.le hc₁.le
  have res := blend R (N*ε^2) A g (w ∘ φ) hR (hRδ.trans d₂) (by positivity) small sG sw mG nG
    mw' nw' hA
  refine ⟨w,res.2,RingBound.weaken hR ?_ res.1,
    fun y hy => ?_,fun y hy => ?_⟩
  · have : 0 ≤ N*ε^2 := by positivity
    rw [add_mul]; linarith
  · have h := (AuxGraph.holder_bounds mw nw).1 0 (Nat.zero_le _) y hy
    rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h
    have : 0 ≤ C₂*N*ε^2 := by positivity
    linarith
  · obtain ⟨x,a₁,a₂,a₃,a₄,_,a₆⟩ := q' y hy
    have e : G y+w y = B y+v y+w₀ y := by simp only [w]; ring
    refine ⟨x,a₁.trans ?_,a₂,a₃,a₄,fun x' h₁ h₂ h₃ => by rw [e]; exact a₆ x' h₁ h₂ h₃⟩
    have h₁ : C₁ ≤ N+C₂*N := by
      have : 0 ≤ C₂*N := by positivity
      unfold N at this ⊢; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hε.le) hR.le

end SteklovLean.Realization.Finite.BridgeTail
