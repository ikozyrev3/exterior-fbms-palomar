module

public import SteklovLean.Realization.Embedding.SurfaceGraph
public import SteklovLean.Realization.Finite.DoublingAngle

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Embedded surfaces with a quantitative tube

`embeddedTube M τ c` collects the clauses of the theorem on the embedded pregluing: `M` is a closed embedded surface in the
exterior of the ball with free boundary, its auxiliary normal exponential map is injective on the heights `|v| ≤ cτ`, and the
auxiliary normal graphs of height at most `cτ` and slope at most `c` are embedded, diffeomorphic to `M`, exterior, and have free
boundary if the height satisfies the Neumann condition. `embedded_tube` proves it for a surface with charts of bounded geometry,
the tube condition and the first-order statement on the auxiliary normal graphs, and `embeddedTube.star` applies it to heights and scaled first
derivatives of size `s^N τ²`. -/
noncomputable section
open Set Filter Topology Metric Function Asymptotics
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The map `Γ` embeds `M` in the exterior of the ball: it is a closed embedding, it meets the sphere exactly over the points
of `M` on the sphere, its differential is injective on the tangent planes, and it is as regular as `u` in the charts of `M`. -/
def exteriorEmbedding (M : Set E) (u : E → ℝ) (Γ : E → E) : Prop :=
  IsClosedEmbedding (fun X : M => Γ X) ∧ (∀ X ∈ M, 1 ≤ ‖Γ X‖ ∧ (‖Γ X‖ = 1 ↔ ‖X‖ = 1)) ∧
  (∀ X ∈ M, ∃ G' : E →L[ℝ] E, HasFDerivWithinAt Γ G' M X ∧
    ∀ v, (∀ N, normalAt M X N → ⟪N,v⟫ = 0) → ‖G' v-v‖ ≤ 1/2*‖v‖) ∧
  ∀ (k : ℕ) (Φ : Plane → E) (D : Set Plane) (y : Plane), surfaceChart M Φ D y → ContDiffAt ℝ (k+1) Φ y →
    ContDiffWithinAt ℝ k (fun z => u (Φ z)) D y → ContDiffWithinAt ℝ k (fun z => Γ (Φ z)) D y

/-- The Neumann condition of a height at the boundary. The position vector `X` is the conormal, because the surface meets the
sphere orthogonally. -/
def neumannHeight (M : Set E) (u : E → ℝ) : Prop :=
  ∀ X ∈ M, ‖X‖ = 1 → ∃ L : E →L[ℝ] ℝ, HasFDerivWithinAt u L M X ∧ L X = 0

/-- The conclusions on the auxiliary normal graph of `u`. -/
def goodGraph (M : Set E) (ν : E → E) (u : E → ℝ) : Prop :=
  exteriorEmbedding M u (auxNormalGraph ν u) ∧ (neumannHeight M u → freeBoundary (auxNormalGraph ν u '' M))

/-- An embedded exterior surface with free boundary and an auxiliary tube of radius `cτ`. -/
def embeddedTube (M : Set E) (τ c : ℝ) : Prop :=
  IsClosed M ∧ M ⊆ {X | 1 ≤ ‖X‖} ∧ (∀ X ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X) ∧ freeBoundary M ∧
  (∃ ν, unitNormalOn M ν) ∧ ∀ ν : E → E, unitNormalOn M ν →
    InjOn (fun z : E × ℝ => endpoint ((z.1,ν z.1),(Ω z.1)⁻¹*z.2)) {z | z.1 ∈ M ∧ |z.2| ≤ c*τ} ∧
    ∀ u : E → ℝ, (∀ X ∈ M, |u X| ≤ c*τ ∧ ∃ L : E →L[ℝ] ℝ, HasFDerivWithinAt u L M X ∧ ‖L‖ ≤ c) → goodGraph M ν u

/-- If the image of a chart has a radial tangent vector at a point, its normals there are orthogonal to the position. -/
theorem image_radial {S : Set E} {f : Plane → E} {f' : Plane →L[ℝ] E} {D : Set Plane} {y w : Plane} (hD : Convex ℝ D)
    (fat : (interior D).Nonempty) (hy : y ∈ D) (d : HasFDerivWithinAt f f' D y) (mem : ∀ᶠ z in 𝓝[D] y, f z ∈ S)
    {l : ℝ} (hl : |l| ≤ 1/2) (e : f' w = (1-l) • -f y) {N : E} (hN : normalAt S (f y) N) : ⟪f y,N⟫ = 0 := by
  have t : Tendsto f (𝓝[D] y) (𝓝[S] (f y)) := tendsto_nhdsWithin_iff.mpr ⟨d.continuousWithinAt.tendsto,mem⟩
  have small : (fun z => ⟪f z-f y,N⟫) =o[𝓝[D] y] fun z => z-y := (hN.comp_tendsto t).trans_isBigO d.isBigO_sub
  have zero : HasFDerivWithinAt (fun z => ⟪f z-f y,N⟫) (0 : Plane →L[ℝ] ℝ) D y := by
    refine .of_isLittleO ?_
    simpa using small
  have full : HasFDerivWithinAt (fun z => ⟪f z-f y,N⟫) ((innerSL ℝ N).comp f') D y := by
    have h := (innerSL ℝ N).hasFDerivAt.comp_hasFDerivWithinAt y (d.sub_const (f y))
    exact h.congr (fun z _ => real_inner_comm _ _) (real_inner_comm _ _)
  have uni := (uniqueDiffWithinAt_convex hD fat (subset_closure hy)).eq full zero
  have h := congrArg (fun T : Plane →L[ℝ] ℝ => T w) uni
  change ⟪N,f' w⟫ = 0 at h
  rw [e,inner_smul_right,inner_neg_right] at h
  have h₁ := abs_le.mp hl
  rw [real_inner_comm]
  rcases mul_eq_zero.mp h with h | h <;> linarith

/-- **The free boundary of an auxiliary normal graph** whose height satisfies the Neumann condition. -/
theorem graph_free {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ ∀ {M : Set E} {ν : E → E} {τ : ℝ}, 0 < τ → τ ≤ 1 →
    M ⊆ {X | 1 ≤ ‖X‖} → auxiliaryGraphs M τ c₀ → unitNormalOn M ν → ∀ u : E → ℝ,
      (∀ X ∈ M, |u X| ≤ c*τ ∧ ∃ L : E →L[ℝ] ℝ, HasFDerivWithinAt u L M X ∧ ‖L‖ ≤ c) →
      (∀ X ∈ M, ‖auxNormalGraph ν u X‖ = 1 → ‖X‖ = 1) → neumannHeight M u → freeBoundary (auxNormalGraph ν u '' M) := by
  obtain ⟨η,hη,flow⟩ := exterior_flow
  refine ⟨min c₀ (η/4),by positivity,min_le_left _ _,?_⟩
  intro M ν τ ht ht1 ext aux hν u hu rim neu
  have small (X : E) (hX : X ∈ M) : |u X| < η/2 := by
    have h₁ := (hu X hX).1
    have h₂ : min c₀ (η/4)*τ ≤ η/4*1 := mul_le_mul (min_le_right _ _) ht1 ht.le (by positivity)
    linarith
  rintro _ ⟨X,hX,rfl⟩ one N hN
  have one' := rim X hX one
  obtain ⟨V,β,fl,smooth,hp⟩ := flow X (ν X) (ext hX) (hν.2 _ hX).1
  obtain ⟨Φ,D,y,ch,e,res⟩ := aux fl smooth X hX
  subst e
  obtain ⟨s,hs,e,eq⟩ := auxNormalGraph_chart fl hν ch hp small
  have eqy := eq.self_of_nhdsWithin ch.mem
  have dΦ := (ch.smooth.differentiableAt (by simp)).hasFDerivAt
  have tt : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := ch.nhds.le
  have pull {L : E →L[ℝ] ℝ} (dL : HasFDerivWithinAt u L M (Φ y)) :
      HasFDerivWithinAt (fun z => u (Φ z)) (L.comp (fderiv ℝ Φ y)) D y := by
    have h₁ := HasFDerivWithinAt.comp y dL (dΦ.hasFDerivWithinAt (s := D ∩ Φ ⁻¹' M)) fun _ h => h.2
    exact h₁.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (tt.eventually self_mem_nhdsWithin))
  obtain ⟨L,dL,nL⟩ := (hu _ hX).2
  obtain ⟨L',dL',zL'⟩ := neu _ hX one'
  obtain ⟨G',dG,_,_,_,rad⟩ := res hs (pull dL) (e ▸ hp) (fun v => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (nL.trans (min_le_left _ _)) (norm_nonneg _))) ((small _ hX).trans (by linarith))
    ((hu _ hX).1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le))
  obtain ⟨_,w,hw,rad⟩ := rad one'
  have uni := (uniqueDiffWithinAt_convex ch.convex ch.fat (subset_closure ch.mem)).eq (pull dL) (pull dL')
  have z : L.comp (fderiv ℝ Φ y) w = 0 := by
    rw [uni]
    change L' (fderiv ℝ Φ y w) = 0
    rw [hw,map_neg,zL',neg_zero]
  obtain ⟨l,hl,el⟩ := rad z
  rw [← eqy] at el
  refine image_radial (S := auxNormalGraph ν u '' M) (f := fun z => auxNormalGraph ν u (Φ z)) ch.convex ch.fat ch.mem
    (dG.congr_of_eventuallyEq eq eqy) ?_ hl el hN
  filter_upwards [tt.eventually self_mem_nhdsWithin] with z hz
  exact mem_image_of_mem _ hz

/-- **An embedded exterior surface with a tube of radius `cτ`**, from charts of bounded geometry at a scale `R ≥ c₁τ`, the
estimate of the normal part of the position, the tube condition for `K/τ` and the first-order statement on graphs. -/
theorem embedded_tube {C K K₁ c₀ c₁ : ℝ} (hC : 0 < C) (hK : 0 < K) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ {M : Set E} {R : E → ℝ} {τ : ℝ}, 0 < τ → τ ≤ 1 → IsClosed M → M ⊆ {X | 1 ≤ ‖X‖} →
      scaledCharts M R C → (∀ X ∈ M, c₁*τ ≤ R X) → (∀ X ∈ M, slopeAt M X (K₁/τ)) → freeBoundary M → (∃ ν, unitNormalOn M ν) →
      (∀ ν, unitNormalOn M ν → surfaceTube (K/τ) M ν) → auxiliaryGraphs M τ c₀ → embeddedTube M τ c := by
  let l := min (4*c₁) 1
  have hl : 0 < l := by positivity
  have l1 : l ≤ 1 := min_le_right _ _
  have l4 : l ≤ 4*c₁ := min_le_left _ _
  let K' := max (max (K*l) (K₁*l)) 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  obtain ⟨c₂,hc₂,graph⟩ := surface_graph hC hK'
  obtain ⟨c₃,hc₃,inj⟩ := tube_family hK'
  obtain ⟨c₄,hc₄,_,free⟩ := graph_free hc₀
  let c := min (min (c₂*l) (c₃*l/3)) c₄
  have hc : 0 < c := by positivity
  have k₂ : c ≤ c₂*l := (min_le_left _ _).trans (min_le_left _ _)
  have k₃ : c ≤ c₃*l/3 := (min_le_left _ _).trans (min_le_right _ _)
  have k₄ : c ≤ c₄ := min_le_right _ _
  refine ⟨c,hc,?_⟩
  intro M R τ ht ht1 cl ext charts low slope fr hor tube aux
  have hτ : 0 < l*τ := mul_pos hl ht
  have hτ1 : l*τ ≤ 1 := (mul_le_of_le_one_left ht.le l1).trans ht1
  have scale {k : ℝ} (hk : k*l ≤ K') : k/τ ≤ K'/(l*τ) := by
    rw [show k/τ = k*l/(l*τ) by field_simp]
    exact div_le_div_of_nonneg_right hk hτ.le
  refine ⟨cl,ext,fun X hX => ?_,fr,hor,fun ν hν => ?_⟩
  · obtain ⟨Φ,D,y,h,e,_⟩ := charts X hX
    exact ⟨Φ,D,y,h,e⟩
  have t : surfaceTube (K'/(l*τ)) M ν := (tube ν hν).mono (by positivity) (scale ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨?_,fun u hu => ?_⟩
  · have base := inj hτ (hτ1.trans (le_max_right _ _)) ext hν t
    rintro ⟨X,v⟩ ⟨hX,hv⟩ ⟨Y,w⟩ ⟨hY,hw⟩ e
    change X ∈ M at hX
    change Y ∈ M at hY
    change |v| ≤ c*τ at hv
    change |w| ≤ c*τ at hw
    have height {Z : E} (hZ : Z ∈ M) {t : ℝ} (h : |t| ≤ c*τ) : |(Ω Z)⁻¹*t| ≤ c₃*(l*τ) := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos _))]
      calc (Ω Z)⁻¹*|t| ≤ 3*(c₃*l/3*τ) := mul_le_mul (inverse_multiplier_le (ext hZ))
            (h.trans (mul_le_mul_of_nonneg_right k₃ ht.le)) (abs_nonneg _) (by norm_num)
        _ = c₃*(l*τ) := by ring
    have h := base (show ((X,(Ω X)⁻¹*v) : E × ℝ) ∈ _ from ⟨hX,height hX hv⟩)
      (show ((Y,(Ω Y)⁻¹*w) : E × ℝ) ∈ _ from ⟨hY,height hY hw⟩) e
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact Prod.ext rfl (mul_left_cancel₀ (inv_pos.mpr (articleSectionTwoAuxiliaryAmbientOmega_pos X)).ne' h)
  · have hg := graph hτ hτ1 (hτ1.trans (le_max_right _ _)) cl ext charts
      (fun X hX => by
        have h₁ := low X hX
        have h₂ := mul_le_mul_of_nonneg_right l4 ht.le
        linarith)
      (fun X hX => (slope X hX).le (ext hX) (scale ((le_max_right _ _).trans (le_max_left _ _)))) hν t u
      (fun X hX => by
        obtain ⟨h₁,L,h₂,h₃⟩ := hu X hX
        refine ⟨h₁.trans ((mul_le_mul_of_nonneg_right k₂ ht.le).trans_eq (by ring)),L,h₂,h₃.trans (k₂.trans ?_)⟩
        exact mul_le_of_le_one_right hc₂.le l1)
    refine ⟨hg,free ht ht1 ext aux hν u (fun X hX => ?_) fun X hX => ((hg.2.1 X hX).2).mp⟩
    obtain ⟨h₁,L,h₂,h₃⟩ := hu X hX
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right k₄ ht.le),L,h₂,h₃.trans k₄⟩


end SteklovLean.Realization.Embedding
