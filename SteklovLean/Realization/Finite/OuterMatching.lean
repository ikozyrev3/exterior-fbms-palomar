module

public import SteklovLean.Realization.Finite.AuxGraphExtension
public import SteklovLean.Realization.Finite.RingBlend
public import SteklovLean.Realization.Finite.RingJet

@[expose] public section

/-!
# The outer matching annulus

On `3ρ ≤ |x| ≤ 4ρ` the plateau graph `B + v` is interpolated with the outer sheet, which is the
auxiliary normal exponential graph of the corresponding normal scalar. The two graphs differ by
`O(ε²)` when `v` has size `ε`, so the interpolation changes the normalized curvature by `O(ε²)`.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale AnnulusGraph
set_option maxHeartbeats 1000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- **Interpolation based at the first graph.** Only the first graph has to be controlled in
`C^{4,α}`; the difference is measured in `C^{m+2,α}`. The interpolation has slope at most one and second
derivative at most `1/R`. -/
theorem blend_from (m : ℕ) (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (p q : ℝ) :
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ 0 < c ∧ 0 ≤ C ∧ ∀ (R δ A : ℝ) (f w : ℂ → ℝ), 0 < R → R ≤ r₀ →
      0 < δ → δ ≤ c*R → ContDiffOn ℝ ∞ f (ringP half R) → ContDiffOn ℝ ∞ w (ringP half R) →
      MemScaledHolder (matchingRing half R) 4 α R f →
      scaledHolderNorm (matchingRing half R) 4 α R f ≤ R/2 →
      MemScaledHolder (matchingRing half R) (m+2) α R w →
      scaledHolderNorm (matchingRing half R) (m+2) α R w ≤ δ →
      RingBound half α R A (fun x => R^2*graphCurv half f x) →
      RingBound half α R (A+C*δ)
        (fun x => R^2*graphCurv half (physicalPregluingBlend (p*R) (q*R) f fun x => f x+w x) x) ∧
      ringJet half R (physicalPregluingBlend (p*R) (q*R) f fun x => f x+w x) := by
  obtain ⟨r₀,C,hr,hC,h⟩ := curvature_stability_order m half ha ha1 (le_refl (1:ℝ))
  obtain ⟨W,hW,wt⟩ := weight_ring half (m+2) ha ha1 p q
  let K := 1+(chartProductConstant (m+2) : ℝ)*4^(m+2+1)*4^(m+2+1)*W
  have hK : 0 < K := by unfold K; positivity
  refine ⟨r₀,K⁻¹/2,C*K,hr,by positivity,by positivity,?_⟩
  intro R δ A f w hR hRr hδ hδR sf sw mf nf mw nw hA
  have hu := matching_unique half hR
  obtain ⟨mW,nW⟩ := wt R hR
  obtain ⟨mp,np⟩ := ring_mul half hR (m+2) mW mw
  have h₀ := scaledHolderNorm_nonneg (matchingRing half R) (m+2) α R w
  have np' : scaledHolderNorm (matchingRing half R) (m+2) α R
      (fun x => physicalPregluingWeight (p*R) (q*R) x*w x) ≤
        (chartProductConstant (m+2) : ℝ)*4^(m+2+1)*4^(m+2+1)*W*δ := by
    refine np.trans ?_
    gcongr
  have md : MemScaledHolder (matchingRing half R) (m+2) α R
      (fun x => w x-physicalPregluingWeight (p*R) (q*R) x*w x) := MemScaledHolder.sub hu mw mp
  have nd := (scaledHolderNorm_sub_le hu mw mp).trans (add_le_add nw np')
  have Kδ : K*δ ≤ R/2 := by
    have := mul_le_mul_of_nonneg_left hδR hK.le
    rwa [show K*(K⁻¹/2*R) = R/2 by field_simp] at this
  have sd : ContDiffOn ℝ ∞ (fun x => w x-physicalPregluingWeight (p*R) (q*R) x*w x) (ringP half R) :=
    sw.sub ((physicalPregluingWeight_smooth _ _).contDiffOn.mul sw)
  have nd' := nd.trans (le_of_eq (show _ = K*δ by unfold K; ring))
  have hs := h R (K*δ) f (fun x => w x-physicalPregluingWeight (p*R) (q*R) x*w x) hR hRr
    (by positivity) (by linarith) sf sd mf (by linarith) md nd'
  have jet := (slope_of_norm (θ := 1/2) hR (by norm_num) sf mf (by linarith)).add hR
    (slope_of_norm (θ := 1/2) hR (by omega) sd md (by linarith))
  have e : (fun y => f y+(w y-physicalPregluingWeight (p*R) (q*R) y*w y)) =
      physicalPregluingBlend (p*R) (q*R) f fun x => f x+w x := by
    funext y
    simp only [physicalPregluingBlend]; ring
  rw [e,← mul_assoc] at hs
  rw [e] at jet
  exact ⟨ringBound_of_stability hA hs,jet⟩

/-- **The outer matching annulus.** Let `v` be a vertical scalar of size `ε` on the wide annulus around
a mark, and let `B + v + w` be the auxiliary normal exponential graph of the normal scalar of `v`. Then
the interpolation between `B + v` and that graph has the curvature bound of `B + v` up to `C ε²`. -/
theorem outer_matching (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) (p q : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : AuxGraph.Frame), AuxGraph.Centre half c →
      ∀ (B : Plane → ℝ), AuxGraph.BaseJets 6 K r₀ B → (half = true → AuxGraph.EdgeFlat r₀ B) →
      ∀ (v : Plane → ℝ) (R ε A : ℝ), 0 < R → R ≤ δ → 0 < ε → ε ≤ δ*R →
      MemScaledHolder (AuxGraph.domain half R) 4 α R v →
      scaledHolderNorm (AuxGraph.domain half R) 4 α R v ≤ ε →
      (∀ x ∈ AuxGraph.domain half R, (half = true → 0 < x.ofLp 0) → ContDiffAt ℝ ∞ v x) →
      let G := fun z : ℂ => B (complexPlaneIsometry z)+v (complexPlaneIsometry z)
      MemScaledHolder (matchingRing half R) 4 α R G →
      scaledHolderNorm (matchingRing half R) 4 α R G ≤ R/2 →
      RingBound half α R A (fun x => R^2*graphCurv half G x) →
      ∃ w : Plane → ℝ,
        let H := fun z : ℂ => G z+w (complexPlaneIsometry z)
        ringJet half R (physicalPregluingBlend (p*R) (q*R) G H) ∧
        RingBound half α R (A+C*ε^2)
          (fun x => R^2*graphCurv half (physicalPregluingBlend (p*R) (q*R) G H) x) ∧
        (∀ y ∈ AuxGraph.ring half R, |w y| ≤ C*ε^2) ∧
        ∀ y ∈ AuxGraph.ring half R, ∃ x : Plane, ‖x-y‖ ≤ C*ε*R ∧ 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧
          (half = true → 0 ≤ x.ofLp 0 ∧ (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
          ∀ x' : Plane, 5*R/8 < ‖x'‖ → ‖x'‖ < 35*R/8 → (half = true → 0 ≤ x'.ofLp 0) →
            (ExpEndpoint (AuxGraph.chart half c (AuxGraph.emb x' (B x')))
              (AuxGraph.normal half c (AuxGraph.emb x' (B x')) (AuxGraph.grad B x'))
              (AuxGraph.scalar half (AuxGraph.emb x' (B x')) (AuxGraph.grad B x') (v x'))
              (AuxGraph.chart half c (AuxGraph.emb y (B y+v y+w y))) ↔ x' = x) := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,graph⟩ := AuxGraph.vertical_auxiliary_graphs_order 1 (by norm_num) half ha ha1 hK hr₀
  obtain ⟨r₁,c₁,C₂,hr₁,hc₁,hC₂,blend⟩ := blend_from 0 half ha ha1 p q
  let δ := min (min δ₁ (min r₁ 1)) (min (c₁/(C₁+1)) (r₀/8))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,C₁+C₂*(C₁+1),hδ,by positivity,?_⟩
  intro c hc B hB he v R ε A hR hRδ hε hεR hv hn sv G mG nG hA
  have d₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d₂ : δ ≤ r₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d₃ : δ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have d₄ : δ ≤ c₁/(C₁+1) := (min_le_right _ _).trans (min_le_left _ _)
  have d₅ : δ ≤ r₀/8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨w,mw,nw,q'⟩ := graph c hc B hB he v R ε hR (hRδ.trans d₁)
    (hεR.trans (mul_le_mul_of_nonneg_right d₁ hR.le)) hv hn
  let φ := complexPlaneIsometry
  have f0 (z : ℂ) : (φ z).ofLp 0 = z.re := rfl
  have nφ (z : ℂ) : ‖φ z‖ = ‖z‖ := φ.norm_map z
  have eR : φ ⁻¹' AuxGraph.ring half R = matchingRing half R := by
    ext z
    cases half <;>
      simp [AuxGraph.ring,matchingRing,complexHalfAnnulus,closedAnnulus,nφ,f0,and_assoc]
  have uR := AuxGraph.ring_unique half hR
  have mw' := (memScaledHolder_isometry_iff φ _ uR w 2 α R).mpr mw
  have nw' := (scaledHolderNorm_isometry φ _ uR w 2 α R mw).trans_le nw
  rw [eR] at mw' nw'
  have inner {z : ℂ} (hz : z ∈ ringP half R) : φ z ∈ AuxGraph.ring half R ∧
      φ z ∈ AuxGraph.domain half R ∧ (half = true → 0 < (φ z).ofLp 0) := by
    have h₁ := hz.1; have h₂ := hz.2.1
    rw [← nφ] at h₁ h₂
    exact ⟨⟨h₁.le,h₂.le,fun h => (hz.2.2 h).le⟩,⟨by linarith,by linarith,fun h => (hz.2.2 h).le⟩,hz.2.2⟩
  have sw : ContDiffOn ℝ ∞ (w ∘ φ) (ringP half R) := by
    intro z hz
    obtain ⟨i₁,i₂,i₃⟩ := inner hz
    obtain ⟨x,_,a₂,a₃,a₄,a₅,_⟩ := q' (φ z) i₁
    have : ContDiffAt ℝ ∞ w (φ z) := by
      refine a₅ (sv x ⟨by linarith,by linarith,fun h => (a₄ h).1⟩ fun h => ?_) (sv _ i₂ i₃) i₃
      exact lt_of_le_of_ne (a₄ h).1 fun e => (i₃ h).ne' ((a₄ h).2.mp e.symm)
    exact (this.comp z φ.contDiff.contDiffAt).contDiffWithinAt
  have sG : ContDiffOn ℝ ∞ G (ringP half R) := by
    intro z hz
    obtain ⟨_,i₂,i₃⟩ := inner hz
    have b : ContDiffAt ℝ ∞ B (φ z) := hB.smooth.contDiffAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff,nφ]; linarith [hz.2.1]))
    exact ((b.comp z φ.contDiff.contDiffAt).add
      ((sv _ i₂ i₃).comp z φ.contDiff.contDiffAt)).contDiffWithinAt
  have small : (C₁+1)*ε^2 ≤ c₁*R := by
    have h₁ : ε ≤ R := hεR.trans (mul_le_of_le_one_left hR.le d₃)
    have h₂ : ε ≤ c₁/(C₁+1) := by
      refine hεR.trans ((mul_le_mul d₄ (hRδ.trans d₃) hR.le (by positivity)).trans (by rw [mul_one]))
    have h₃ := (le_div_iff₀ (by positivity : 0 < C₁+1)).mp h₂
    calc (C₁+1)*ε^2 = ε*(C₁+1)*ε := by ring
      _ ≤ c₁*R := mul_le_mul h₃ h₁ hε.le hc₁.le
  have res := blend R ((C₁+1)*ε^2) A G (w ∘ φ) hR (hRδ.trans d₂) (by positivity) small sG sw mG nG
    mw' (nw'.trans (by nlinarith [sq_nonneg ε])) hA
  refine ⟨w,res.2,RingBound.weaken hR ?_ res.1,fun y hy => ?_,fun y hy => ?_⟩
  · have : 0 ≤ C₁*ε^2 := by positivity
    rw [add_mul]; linarith
  · have h := (AuxGraph.holder_bounds mw nw).1 0 (Nat.zero_le _) y hy
    rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h
    have : 0 ≤ C₂*(C₁+1)*ε^2 := by positivity
    linarith
  · obtain ⟨x,a₁,a₂,a₃,a₄,_,a₆⟩ := q' y hy
    refine ⟨x,a₁.trans ?_,a₂,a₃,a₄,a₆⟩
    have : 0 ≤ C₂*(C₁+1)*ε*R := by positivity
    linarith

end SteklovLean.Realization.Finite.BridgeTail
