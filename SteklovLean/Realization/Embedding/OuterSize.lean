module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Embedding.RingTube
public import SteklovLean.Realization.Finite.AuxGraphExtension
public import SteklovLean.Realization.Finite.RingBlend

@[expose] public section

/-! The interpolation of the plateau graph with an outer sheet, with the size of the resulting
height. The estimate of the initial error states the curvature of this interpolation; here the first two derivatives of the
height itself are kept, up to the edge. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.AnnulusGraph
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The open ring is dense in the closed one. -/
theorem ring_dense {half : Bool} {R : ℝ} (hR : 0 < R) :
    matchingRing half R ⊆ closure (ringP half R) := by
  have norms {x : ℂ} (hx : x ∈ matchingRing half R) :
      R ≤ ‖x‖ ∧ ‖x‖ ≤ 4*R ∧ (half = true → 0 ≤ x.re) := by
    cases half
    · exact ⟨hx.1,hx.2,by simp⟩
    · exact ⟨hx.1.1,hx.1.2,fun _ => hx.2⟩
  have step {x : ℂ} (h₁ : R < ‖x‖) (h₂ : ‖x‖ < 4*R) (h₃ : half = true → 0 ≤ x.re) :
      x ∈ closure (ringP half R) := by
    have c : Continuous fun t : ℝ => x+(t:ℂ) := by fun_prop
    have t : Tendsto (fun t : ℝ => x+(t:ℂ)) (𝓝[>] 0) (𝓝 x) := by
      have := c.tendsto 0
      rw [Complex.ofReal_zero,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.norm.eventually (lt_mem_nhds h₁),t.norm.eventually (gt_mem_nhds h₂),
      self_mem_nhdsWithin] with s a b hs
    change 0 < s at hs
    refine ⟨a,b,fun h => ?_⟩
    rw [Complex.add_re,Complex.ofReal_re]
    linarith [h₃ h]
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := norms hx
  have x0 : 0 < ‖x‖ := hR.trans_le h₁
  let q := 5*R/2/‖x‖
  have hq : q*‖x‖ = 5*R/2 := by unfold q; field_simp
  have q0 : 0 < q := by unfold q; positivity
  have t : Tendsto (fun t : ℝ => ((1-t)+t*q) • x) (𝓝[>] 0) (𝓝 x) := by
    have c : Continuous fun t : ℝ => ((1-t)+t*q) • x := by fun_prop
    have := c.tendsto 0
    simp only [sub_zero,zero_mul,add_zero,one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine closure_closure.subset (mem_closure_of_tendsto t ?_)
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds]
    with s hs hs1
  change 0 < s at hs
  have p : 0 < (1-s)+s*q := by have := mul_pos hs q0; linarith
  have e : ‖((1-s)+s*q) • x‖ = (1-s)*‖x‖+s*(5*R/2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos p,← hq]; ring
  have u₁ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1-s)
  have u₂ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-s)
  have u₃ := mul_pos hs hR
  refine step (by rw [e]; linarith) (by rw [e]; linarith) fun h => ?_
  rw [Complex.smul_re,smul_eq_mul]
  exact mul_nonneg p.le (h₃ h)

/-- Two continuous functions that agree on the open ring agree up to the edge. -/
theorem ring_eqOn {half : Bool} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℝ}
    (hf : ContinuousOn f (matchingRing half R)) (hg : ContinuousOn g (matchingRing half R))
    (e : EqOn f g (ringP half R)) : EqOn f g (matchingRing half R) := by
  have sub : ringP half R ⊆ matchingRing half R := by
    intro x hx
    cases half
    · exact ⟨hx.1.le,hx.2.1.le⟩
    · exact ⟨⟨hx.1.le,hx.2.1.le⟩,(hx.2.2 rfl).le⟩
  exact e.of_subset_closure hf hg sub (ring_dense hR)

/-- The blend of `g` with `g + w`. -/
theorem blend_ringSize (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (p q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R S e : ℝ) (g w : ℂ → ℝ), 0 < R → RingSize half R S g →
      MemScaledHolder (matchingRing half R) 2 α R w →
      scaledHolderNorm (matchingRing half R) 2 α R w ≤ e →
      RingSize half R (S+C*e) (physicalPregluingBlend (p*R) (q*R) g fun x => g x+w x) := by
  obtain ⟨W,hW,weight⟩ := weight_ring half 2 ha ha1 p q
  let P := (chartProductConstant 2 : ℝ)*4^(2+1)*4^(2+1)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨1+P*W,by positivity,?_⟩
  intro R S e g w hR sg mw nw
  have hu := matching_unique half hR
  obtain ⟨mW,nW⟩ := weight R hR
  obtain ⟨mp,np⟩ := ring_mul half hR 2 mW mw
  have np' : scaledHolderNorm (matchingRing half R) 2 α R
      (fun x => physicalPregluingWeight (p*R) (q*R) x*w x) ≤ P*W*e := by
    refine np.trans ?_
    have := scaledHolderNorm_nonneg (matchingRing half R) 2 α R w
    change P*_*_ ≤ _
    gcongr
  have md : MemScaledHolder (matchingRing half R) 2 α R
      (fun x => w x-physicalPregluingWeight (p*R) (q*R) x*w x) := MemScaledHolder.sub hu mw mp
  have nd := (scaledHolderNorm_sub_le hu mw mp).trans (add_le_add nw np')
  have res := sg.add hR (RingSize.of_holder le_rfl hR md nd)
  refine (res.mono hR (le_of_eq (by ring))).congr fun x _ => ?_
  simp only [physicalPregluingBlend]; ring

theorem ring_preimage {half : Bool} {R : ℝ} :
    complexPlaneIsometry ⁻¹' AuxGraph.ring half R = matchingRing half R := by
  ext z
  have nφ : ‖complexPlaneIsometry z‖ = ‖z‖ := complexPlaneIsometry.norm_map z
  have f0 : (complexPlaneIsometry z).ofLp 0 = z.re := rfl
  cases half <;> simp [AuxGraph.ring,matchingRing,complexHalfAnnulus,closedAnnulus,nφ,f0,and_assoc]

/-- `outer_matching_near` with the size of the interpolated height in place of its curvature. -/
theorem outer_matching_size (half : Bool) {α K r₀ L : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) (hL : 0 ≤ L) (p q : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : AuxGraph.Frame), AuxGraph.Centre half c →
      ∀ (B : EPlane → ℝ) (σ : ℝ), AuxGraph.NearJets 6 K r₀ σ B →
      (half = true → AuxGraph.EdgeFlat r₀ B) →
      ∀ (v G : EPlane → ℝ) (R ε S : ℝ), 0 < R → R ≤ δ → σ ≤ δ*R → ε ≤ δ*R →
      MemScaledHolder (AuxGraph.domain half R) 4 α R v →
      scaledHolderNorm (AuxGraph.domain half R) 4 α R v ≤ ε →
      MemScaledHolder (AuxGraph.ring half R) 2 α R (fun y => B y+v y-G y) →
      scaledHolderNorm (AuxGraph.ring half R) 2 α R (fun y => B y+v y-G y) ≤ L*ε^2 →
      let g := fun z : ℂ => G (complexPlaneIsometry z)
      RingSize half R S g →
      ∃ w : EPlane → ℝ,
        RingSize half R (S+C*ε^2) (physicalPregluingBlend (p*R) (q*R) g
          fun z => g z+w (complexPlaneIsometry z)) ∧
        (∀ y ∈ AuxGraph.ring half R, |w y| ≤ C*ε^2) ∧
        ∀ y ∈ AuxGraph.ring half R, ∃ x : EPlane, ‖x-y‖ ≤ C*ε*R ∧ 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧
          (half = true → 0 ≤ x.ofLp 0 ∧ (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
          ∀ x' : EPlane, 5*R/8 < ‖x'‖ → ‖x'‖ < 35*R/8 → (half = true → 0 ≤ x'.ofLp 0) →
            (ExpEndpoint (AuxGraph.chart half c (AuxGraph.emb x' (B x')))
              (AuxGraph.normal half c (AuxGraph.emb x' (B x')) (AuxGraph.grad B x'))
              (AuxGraph.scalar half (AuxGraph.emb x' (B x')) (AuxGraph.grad B x') (v x'))
              (AuxGraph.chart half c (AuxGraph.emb y (G y+w y))) ↔ x' = x) := by
  obtain ⟨δ,C₁,hδ,hC₁,graph⟩ := AuxGraph.vertical_auxiliary_graphs_near 1 (by norm_num) half ha ha1 hK hr₀
  obtain ⟨C₂,hC₂,blend⟩ := blend_ringSize half ha ha1 p q
  let N := L+C₁
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨δ,N+C₂*N,hδ,by positivity,?_⟩
  intro c hc B σ hB he v G R ε S hR hRδ hσ hεR hv hn me ne g sg
  obtain ⟨w₀,mw₀,nw₀,q'⟩ := graph c hc B σ hB he v R ε hR hRδ hσ hεR hv hn
  let w : EPlane → ℝ := fun y => (B y+v y-G y)+w₀ y
  have uR := AuxGraph.ring_unique half hR
  have mw : MemScaledHolder (AuxGraph.ring half R) 2 α R w := me.add mw₀ uR
  have nw : scaledHolderNorm (AuxGraph.ring half R) 2 α R w ≤ N*ε^2 := by
    refine (scaledHolderNorm_add_le uR me mw₀).trans ((add_le_add ne nw₀).trans ?_)
    unfold N; linarith
  have mw' := (memScaledHolder_isometry_iff complexPlaneIsometry _ uR w 2 α R).mpr mw
  have nw' := (scaledHolderNorm_isometry complexPlaneIsometry _ uR w 2 α R mw).trans_le nw
  rw [ring_preimage] at mw' nw'
  have ε0 : 0 ≤ ε := (scaledHolderNorm_nonneg _ _ _ _ _).trans hn
  have k₁ : 0 ≤ N*ε^2 := by positivity
  have k₂ : 0 ≤ C₂*N*ε^2 := by positivity
  refine ⟨w,(blend R S (N*ε^2) g _ hR sg mw' nw').mono hR (by rw [add_mul]; linarith),
    fun y hy => ?_,fun y hy => ?_⟩
  · have h := (AuxGraph.holder_bounds mw nw).1 0 (Nat.zero_le _) y hy
    rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h
    linarith
  · obtain ⟨x,a₁,a₂,a₃,a₄,_,a₆⟩ := q' y hy
    have e : G y+w y = B y+v y+w₀ y := by simp only [w]; ring
    refine ⟨x,a₁.trans ?_,a₂,a₃,a₄,fun x' h₁ h₂ h₃ => by rw [e]; exact a₆ x' h₁ h₂ h₃⟩
    have h₁ : C₁ ≤ N+C₂*N := by
      have : 0 ≤ C₂*N := by positivity
      unfold N at this ⊢; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ ε0) hR.le

/-- The case of a centred base graph and `G = B + v`. -/
theorem outer_matching_size_base (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) (p q : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : AuxGraph.Frame), AuxGraph.Centre half c →
      ∀ (B : EPlane → ℝ), AuxGraph.BaseJets 6 K r₀ B → (half = true → AuxGraph.EdgeFlat r₀ B) →
      ∀ (v : EPlane → ℝ) (R ε S : ℝ), 0 < R → R ≤ δ → ε ≤ δ*R →
      MemScaledHolder (AuxGraph.domain half R) 4 α R v →
      scaledHolderNorm (AuxGraph.domain half R) 4 α R v ≤ ε →
      let g := fun z : ℂ => B (complexPlaneIsometry z)+v (complexPlaneIsometry z)
      RingSize half R S g →
      ∃ w : EPlane → ℝ,
        RingSize half R (S+C*ε^2) (physicalPregluingBlend (p*R) (q*R) g
          fun z => g z+w (complexPlaneIsometry z)) ∧
        (∀ y ∈ AuxGraph.ring half R, |w y| ≤ C*ε^2) ∧
        ∀ y ∈ AuxGraph.ring half R, ∃ x : EPlane, ‖x-y‖ ≤ C*ε*R ∧ 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧
          (half = true → 0 ≤ x.ofLp 0 ∧ (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
          ∀ x' : EPlane, 5*R/8 < ‖x'‖ → ‖x'‖ < 35*R/8 → (half = true → 0 ≤ x'.ofLp 0) →
            (ExpEndpoint (AuxGraph.chart half c (AuxGraph.emb x' (B x')))
              (AuxGraph.normal half c (AuxGraph.emb x' (B x')) (AuxGraph.grad B x'))
              (AuxGraph.scalar half (AuxGraph.emb x' (B x')) (AuxGraph.grad B x') (v x'))
              (AuxGraph.chart half c (AuxGraph.emb y (B y+v y+w y))) ↔ x' = x) := by
  obtain ⟨δ,C,hδ,hC,key⟩ := outer_matching_size half ha ha1 hK hr₀ le_rfl p q
  obtain ⟨δ',_,hδ',_,graph⟩ :=
    AuxGraph.vertical_auxiliary_graphs_near 1 (by norm_num) half ha ha1 hK hr₀
  refine ⟨min δ δ',C,lt_min hδ hδ',hC,?_⟩
  intro c hc B hB he v R ε S hR hRδ hεR hv hn g sg
  have uR := AuxGraph.ring_unique half hR
  have b₁ := mul_le_mul_of_nonneg_right (min_le_left δ δ') hR.le
  have b₂ := mul_le_mul_of_nonneg_right (min_le_right δ δ') hR.le
  -- any function of the class gives the zero function
  obtain ⟨w₀,mw₀,_⟩ := graph c hc B 0 hB.near he v R ε hR (hRδ.trans (min_le_right _ _))
    (by positivity) (hεR.trans b₂) hv hn
  have z : (fun y : EPlane => B y+v y-(B y+v y)) = (0:ℝ) • w₀ := by
    funext y; simp
  refine key c hc B 0 hB.near he v (fun y => B y+v y) R ε S hR (hRδ.trans (min_le_left _ _))
    (by positivity) (hεR.trans b₁) hv hn ?_ ?_ sg
  · rw [z]; exact mw₀.const_smul uR 0
  · rw [z,scaledHolderNorm_smul _ uR mw₀ 0,norm_zero,zero_mul,zero_mul]

end SteklovLean.Realization.Embedding
