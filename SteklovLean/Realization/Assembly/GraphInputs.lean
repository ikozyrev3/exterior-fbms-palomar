module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Assembly.GraphNormal

@[expose] public section

/-! # The graph of a height on a member of the family

`heightOn` bounds a height and its gradient in the charts and contains the Neumann condition. If the bound is small with respect to the
tube of `M`, then the graph is an exterior embedding with free boundary, and it is locally Lipschitz. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay SteklovLean.Realization.Embedding SteklovLean.Realization.Flux
open HigherCodimensionImmersionPullbackMetric CompactComplementEnds

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

variable {M : Set E3}

/-- An injective linear map has a left inverse which factors through the orthogonal projection to the image. -/
theorem exists_projection_inverse {A : Plane →L[ℝ] E3} (inj : Injective A) :
    ∃ Q : E3 →L[ℝ] Plane, (∀ v, Q (A v) = v) ∧ ∀ x, ‖A (Q x)‖ ≤ ‖x‖ := by
  let T := LinearMap.range A.toLinearMap
  let e : Plane ≃ₗ[ℝ] ↥T := LinearEquiv.ofInjective A.toLinearMap inj
  let Q : E3 →ₗ[ℝ] Plane := e.symm.toLinearMap ∘ₗ T.orthogonalProjectionOnto.toLinearMap
  have hA (z : ↥T) : A (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  refine ⟨LinearMap.toContinuousLinearMap Q,fun v => ?_,fun x => ?_⟩
  · change e.symm (T.orthogonalProjectionOnto (A v)) = v
    have : T.orthogonalProjectionOnto (A v) = e v := T.orthogonalProjectionOnto_mem_subspace_eq_self (e v)
    rw [this,e.symm_apply_apply]
  · change ‖A (e.symm (T.orthogonalProjectionOnto x))‖ ≤ ‖x‖
    rw [hA]
    exact T.norm_orthogonalProjectionOnto_apply_le x

/-- The derivative of a height along the surface, from its derivative in a chart, with the same bound. -/
theorem height_descend {Φ : Plane → E3} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y) {w : E3 → ℝ} {u' : Plane →L[ℝ] ℝ}
    (d : HasFDerivWithinAt (w ∘ Φ) u' D y) {c : ℝ} (hc : 0 ≤ c) (b : ∀ v, |u' v| ≤ c*‖fderiv ℝ Φ y v‖) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivWithinAt w L M (Φ y) ∧ ‖L‖ ≤ c ∧ ∀ v, L (fderiv ℝ Φ y v) = u' v := by
  have dΦ := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Q,hQ,nQ⟩ := exists_projection_inverse h.inj
  refine ⟨u'.comp Q,?_,ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_,fun v => by change u' (Q _) = _; rw [hQ]⟩
  · have emb := LinearMap.isClosedEmbedding_of_injective (f := (fderiv ℝ Φ y).toLinearMap) (LinearMap.ker_eq_bot.mpr h.inj)
    have rev : (fun z => z-y) =O[𝓝 y] fun z => Φ z-Φ y := (dΦ.isTheta_sub emb.isInducing).isBigO_symm
    have o : (fun z => w (Φ z)-w (Φ y)-(u'.comp Q) (Φ z-Φ y)) =o[𝓝[D] y] fun z => z-y := by
      have h₁ := ((u'.comp Q).isBigO_comp (fun z => Φ z-Φ y-fderiv ℝ Φ y (z-y)) (𝓝 y)).trans_isLittleO dΦ.isLittleO
      refine (d.isLittleO.sub (h₁.mono nhdsWithin_le_nhds)).congr_left fun z => ?_
      have e : (u'.comp Q) (fderiv ℝ Φ y (z-y)) = u' (z-y) := by change u' (Q _) = _; rw [hQ]
      rw [map_sub (u'.comp Q) (Φ z-Φ y),e]
      simp only [comp_apply]
      ring
    refine HasFDerivWithinAt.of_isLittleO ?_
    rw [← h.nhds,Asymptotics.isLittleO_map]
    exact o.trans_isBigO (rev.mono nhdsWithin_le_nhds)
  · change |u' (Q x)| ≤ _
    exact (b _).trans (mul_le_mul_of_nonneg_left (nQ x) hc)

/-- An exterior embedding depends only on the values on `M`. -/
theorem exteriorEmbedding_congr {u : E3 → ℝ} {Γ Γ' : E3 → E3} (e : exteriorEmbedding M u Γ) (eq : ∀ X ∈ M, Γ' X = Γ X) :
    exteriorEmbedding M u Γ' := by
  obtain ⟨a,b,c,d⟩ := e
  refine ⟨?_,fun X hX => by rw [eq X hX]; exact b X hX,fun X hX => ?_,fun k Φ D y h c₁ c₂ => ?_⟩
  · rwa [show (fun X : ↥M => Γ' X) = fun X : ↥M => Γ X from funext fun X => eq X X.2]
  · obtain ⟨G',h₁,h₂⟩ := c X hX
    exact ⟨G',h₁.congr eq (eq X hX),h₂⟩
  · have mem : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := by
      have : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
      exact this self_mem_nhdsWithin
    exact (d k Φ D y h c₁ c₂).congr_of_eventuallyEq (mem.mono fun z hz => eq _ hz) (eq _ (chart_point h))

/-- **The graph of a small height with the Neumann condition** is an exterior embedding with free boundary. -/
theorem height_graph {τ c : ℝ} (ht : 0 < τ) (hc : 0 < c) (tube : embeddedTube M τ c) {ν : E3 → E3} (hν : unitNormalOn M ν)
    {R : E3 → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (low : ∀ X ∈ M, c₁*τ ≤ R X) (sm : ∀ X ∈ M, smoothAt M X) {μ : ℝ} {w : E3 → ℝ} (hw : heightOn M R μ w)
    (hμ : μ ≤ c*τ) (hμ₁ : μ ≤ c*(c₁*τ)) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : normalPhases M V)
    (hη : μ < η/2) : exteriorEmbedding M w (graphOver β ν w) ∧ freeBoundary (graphOver β ν w '' M) := by
  obtain ⟨-,-,-,fb,-,G⟩ := tube
  have key (X : E3) (hX : X ∈ M) : ∃ L : E3 →L[ℝ] ℝ, HasFDerivWithinAt w L M X ∧ ‖L‖ ≤ c ∧ (‖X‖ = 1 → L X = 0) := by
    obtain ⟨Φ,D,y,h,rfl,c₃⟩ := sm X hX
    have r := low _ hX
    have r0 : 0 < R (Φ y) := (mul_pos hc₁ ht).trans_le r
    have d := ((hw.smooth Φ D y h c₃).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    obtain ⟨L,h₁,h₂,h₃⟩ := height_descend h d hc.le fun v => (hw.grad Φ D y h c₃ v).trans
      (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ r0]; exact hμ₁.trans (mul_le_mul_of_nonneg_left r hc.le)) (norm_nonneg _))
    refine ⟨L,h₁,h₂,fun sph => ?_⟩
    obtain ⟨v,hv⟩ := plane_range_of_orthogonal h.inj (hν.2 _ hX).1 (h.orthogonal (hν.2 _ hX).2) (w := -Φ y)
      (by rw [inner_neg_right,real_inner_comm,fb _ hX sph _ (hν.2 _ hX).2,neg_zero])
    have z := h₃ v
    rw [hw.neumann Φ D y h c₃ sph v hv,hv,map_neg] at z
    linarith
  have eq (X : E3) (hX : X ∈ M) : graphOver β ν w X = auxNormalGraph ν w X :=
    (flow_normal_point fl (hV X hX _ (hν.2 X hX).2 (hν.2 X hX).1) ((hw.bound X hX).trans_lt hη)).symm
  obtain ⟨g₁,g₂⟩ := (G ν hν).2 w fun X hX => by
    obtain ⟨L,h₁,h₂,-⟩ := key X hX
    exact ⟨(hw.bound X hX).trans hμ,L,h₁,h₂⟩
  refine ⟨exteriorEmbedding_congr g₁ eq,?_⟩
  rw [image_congr eq]
  exact g₂ fun X hX sph => by
    obtain ⟨L,h₁,-,h₃⟩ := key X hX
    exact ⟨L,h₁,h₃ sph⟩

/-- **The graph is locally Lipschitz.** -/
theorem graph_lipschitz {w : E3 → ℝ} {Γ : E3 → E3} (e : exteriorEmbedding M w Γ) (sm : ∀ X ∈ M, smoothAt M X) {R : E3 → ℝ} {μ : ℝ}
    (hw : heightOn M R μ w) : ∀ X ∈ M, ∃ U ∈ 𝓝[M] X, ∃ C : ℝ≥0, LipschitzOnWith C Γ U := by
  intro X hX
  obtain ⟨Φ,D,y,h,rfl,c₃⟩ := sm X hX
  have c : ContDiffWithinAt ℝ 1 (Γ ∘ Φ) D y :=
    (e.2.2.2 2 Φ D y h (by exact_mod_cast c₃) (hw.smooth Φ D y h c₃)).of_le (by norm_num)
  obtain ⟨K,t,ht,lip⟩ := c.exists_lipschitzOnWith h.convex
  obtain ⟨Y,cY,hY⟩ := immersion_local_parameters (n := 2) (by norm_num) h.smooth h.inj
  obtain ⟨K',s,hs,lip'⟩ := (cY.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have ev : ∀ᶠ Z in 𝓝[M] (Φ y), Y Z ∈ t ∧ Φ (Y Z) = Z := by
    rw [← h.nhds]
    change ∀ᶠ z in 𝓝[D] y, Y (Φ z) ∈ t ∧ Φ (Y (Φ z)) = Φ z
    filter_upwards [ht,hY.filter_mono nhdsWithin_le_nhds] with z h₁ h₂
    rw [h₂]
    exact ⟨h₁,rfl⟩
  refine ⟨{Z | Y Z ∈ t ∧ Φ (Y Z) = Z} ∩ s,inter_mem ev (nhdsWithin_le_nhds hs),K*K',fun Z hZ Z' hZ' => ?_⟩
  have k := lip.comp (lip'.mono (inter_subset_right (s := {Z | Y Z ∈ t ∧ Φ (Y Z) = Z}))) (fun Z hZ => hZ.1.1) hZ hZ'
  simp only [comp_apply,hZ.1.2,hZ'.1.2] at k
  exact k

/-- The conclusion of the regularity: every point of the surface has a chart which is smooth on an open set of
parameters, also at the points of the sphere. -/
def smoothCharts (S : Set E3) : Prop := ∀ X ∈ S, ∃ Φ D y, smoothChart S Φ D y ∧ Φ y = X


end SteklovLean.Realization.Assembly
