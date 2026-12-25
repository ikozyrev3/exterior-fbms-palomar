module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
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
public import SteklovLean.Realization.Assembly.SurfaceInterior

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Flux.EndDecay
end SteklovLean.Realization.Flux.EndDecay

@[expose] public section

/-!
# Charts which are differentiable only within their domain

The domain of a chart of `minimalC2` is an arbitrary convex set `D`, and the chart is of class `C²` within `D`. Its projection `q` to a plane is a
homeomorphism near the point, `q(D)` is a neighbourhood in the plane if the point is off the sphere, and a neighbourhood in the closed half plane if
it is on the sphere.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-- **A `C¹` map of a convex set** with an injective derivative is near the point the restriction of a homeomorphism of the plane. -/
theorem homeo_extension {q : Plane → Plane} {D : Set Plane} {y : Plane} (cD : Convex ℝ D) (fat : (interior D).Nonempty) (hy : y ∈ D)
    (hq : ContDiffWithinAt ℝ 1 q D y) (inj : Injective (fderivWithin ℝ q D y)) :
    ∃ g : Plane ≃ₜ Plane, ∀ᶠ z in 𝓝[D] y, q z = g z := by
  let L : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderivWithin ℝ q D y).toLinearMap inj).toContinuousLinearEquiv
  have hL : (L : Plane →L[ℝ] Plane) = fderivWithin ℝ q D y := ContinuousLinearMap.ext fun v => rfl
  let N : ℝ≥0 := ‖(L.symm : Plane →L[ℝ] Plane)‖₊
  have N0 : 0 < N := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have z : (L.symm : Plane →L[ℝ] Plane) = 0 := nnnorm_eq_zero.mp h
    have a : L.symm (1,0) = 0 := by
      change (L.symm : Plane →L[ℝ] Plane) (1,0) = 0
      rw [z]; rfl
    have : ((1:ℝ),(0:ℝ)) = 0 := L.symm.injective (a.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst this)
  let K := lipschitzExtensionConstant Plane
  let c : ℝ≥0 := N⁻¹/(K+1)
  have c0 : 0 < c := by positivity
  have hc : K*c < N⁻¹ := by
    have e : (K+1)*c = N⁻¹ := by simp only [c]; field_simp
    calc K*c < K*c+c := lt_add_of_pos_right _ c0
      _ = (K+1)*c := by ring
      _ = _ := e
  have cont : ContinuousWithinAt (fderivWithin ℝ q D) D y :=
    (hq.fderivWithin_right (m := 0) (uniqueDiffOn_convex cD fat) (by norm_num) hy).continuousWithinAt
  have d : ∀ᶠ z in 𝓝[D] y, DifferentiableWithinAt ℝ q D z := by
    have := hq.eventually (by simp)
    rw [insert_eq_of_mem hy] at this
    exact this.mono fun z h => h.differentiableWithinAt (by simp)
  have near := cont.eventually (Metric.ball_mem_nhds _ (show (0:ℝ) < c from c0))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp (d.and near)
  have ap : ApproximatesLinearOn q (L : Plane →L[ℝ] Plane) (ball y r ∩ D) c := by
    intro z hz w hw
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderivWithin ℝ q D) (𝕜 := ℝ)
      (fun p hp => ((h hp).1.hasFDerivWithinAt).mono inter_subset_right) (fun p hp => ?_) ((convex_ball y r).inter cD) hw hz
    have := (h hp).2
    change dist (fderivWithin ℝ q D p) (fderivWithin ℝ q D y) < c at this
    rw [dist_eq_norm] at this
    rw [hL]
    exact this.le
  obtain ⟨g,hg⟩ := ap.exists_homeomorph_extension (Or.inr hc)
  exact ⟨g,Metric.mem_nhdsWithin_iff.mpr ⟨r,hr,hg⟩⟩

/-- A homeomorphism of a convex set `D` near `y` to a set `M`, with a continuous left inverse `Y` in the space. -/
structure topChart (M : Set E3) (Φ : Plane → E3) (Y : E3 → Plane) (D : Set Plane) (y : Plane) : Prop where
  convex : Convex ℝ D
  fat : (interior D).Nonempty
  mem : y ∈ D
  nhds : map Φ (𝓝[D] y) = 𝓝[M] (Φ y)
  cont : ∀ᶠ z in 𝓝[D] y, ContinuousWithinAt Φ D z
  left : ∀ᶠ z in 𝓝[D] y, Y (Φ z) = z
  contY : ∀ᶠ Z in 𝓝 (Φ y), ContinuousAt Y Z

namespace topChart
variable {M : Set E3} {Φ : Plane → E3} {Y : E3 → Plane} {D : Set Plane} {y : Plane}

theorem tends (h : topChart M Φ Y D y) : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le

theorem right (h : topChart M Φ Y D y) : ∀ᶠ Z in 𝓝[M] (Φ y), Φ (Y Z) = Z ∧ Y Z ∈ D := by
  rw [← h.nhds]
  change ∀ᶠ z in 𝓝[D] y, Φ (Y (Φ z)) = Φ z ∧ Y (Φ z) ∈ D
  filter_upwards [h.left,self_mem_nhdsWithin] with z h₁ h₂
  rw [h₁]
  exact ⟨rfl,h₂⟩

theorem point (h : topChart M Φ Y D y) : Φ y ∈ M := (h.tends.eventually self_mem_nhdsWithin).self_of_nhdsWithin h.mem

theorem near (h : topChart M Φ Y D y) : ∀ᶠ z in 𝓝[D] y, topChart M Φ Y D z := by
  have mem : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := h.tends.eventually self_mem_nhdsWithin
  have cY : ∀ᶠ z in 𝓝[D] y, ∀ᶠ Z in 𝓝 (Φ z), ContinuousAt Y Z :=
    (h.tends.mono_right nhdsWithin_le_nhds).eventually h.contY.eventually_nhds
  filter_upwards [eventually_eventually_nhdsWithin.mpr mem,eventually_eventually_nhdsWithin.mpr h.cont,eventually_eventually_nhdsWithin.mpr h.left,
    h.tends.eventually (eventually_eventually_nhdsWithin.mpr h.right),cY,self_mem_nhdsWithin] with z h₁ h₂ h₃ h₄ h₅ hz
  refine ⟨h.convex,h.fat,hz,le_antisymm ?_ ?_,h₂,h₃,h₅⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨h₂.self_of_nhdsWithin hz,h₁⟩
  · have e : map Φ (map Y (𝓝[M] (Φ z))) = 𝓝[M] (Φ z) := by
      rw [map_map]
      exact (map_congr (h₄.mono fun Z hZ => hZ.1)).trans map_id
    rw [← e]
    refine map_mono (tendsto_nhdsWithin_iff.mpr ⟨?_,h₄.mono fun Z hZ => hZ.2⟩)
    have := h₅.self_of_nhds.tendsto
    rw [h₃.self_of_nhdsWithin hz] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- The points off the sphere are interior points of the domain. -/
theorem interior (h : topChart M Φ Y D y) {b : ℕ} (hM : surfaceWithRim M b) (off : ‖Φ y‖ ≠ 1) : y ∈ interior D := by
  obtain ⟨cs,-,bd,-⟩ := hM
  let X : ↥M := ⟨Φ y,h.point⟩
  have int : (𝓡∂ 2).IsInteriorPoint X := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,bd]
    exact off
  let ψ := extChartAt (𝓡∂ 2) X
  have tar : ∀ᶠ q in 𝓝 (ψ X), q ∈ ψ.target := by
    have := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) X
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp int)] at this
  have ev : ∀ᶠ Z in 𝓝[M] (Φ y), Φ (Y Z) = Z ∧ Y Z ∈ D ∧ ContinuousAt Y Z :=
    (h.right.and (h.contY.filter_mono nhdsWithin_le_nhds)).mono fun Z h => ⟨h.1.1,h.1.2,h.2⟩
  have ev' : ∀ᶠ Z : ↥M in 𝓝 X, Φ (Y Z) = Z ∧ Y Z ∈ D ∧ ContinuousAt Y Z := by
    rw [← map_nhds_subtype_val X] at ev
    exact ev
  let ι := Complex.orthonormalBasisOneI.repr
  let e : ℂ → Plane := fun x => Y (ψ.symm (ψ X+ι x)).val
  let g : Plane → ℂ := fun w => ι.symm (readOff ψ (Φ w)-ψ X)
  have back : Tendsto (fun x : ℂ => ψ X+ι x) (𝓝 0) (𝓝 (ψ X)) := by
    have : Continuous fun x : ℂ => ψ X+ι x := by fun_prop
    simpa using this.tendsto 0
  have sX : ψ.symm (ψ X) = X := extChartAt_to_inv X
  have cs : ∀ᶠ q in 𝓝 (ψ X), ContinuousAt ψ.symm q := by
    filter_upwards [tar.eventually_nhds] with q hq
    exact (continuousOn_extChartAt_symm X).continuousAt hq
  have lim : Tendsto ψ.symm (𝓝 (ψ X)) (𝓝 X) := by
    have := cs.self_of_nhds.tendsto
    rwa [sX] at this
  refine convex_interior_of_disc h.convex h.fat h.mem (e := e) (g := g) ?_ ?_ ?_
  · change Y (ψ.symm (ψ X+ι 0)).val = y
    rw [map_zero,add_zero,sX]
    exact h.left.self_of_nhdsWithin h.mem
  · filter_upwards [back.eventually (cs.and (tar.and (lim.eventually ev')))] with x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hx
    refine ⟨?_,h₄,?_⟩
    · have a : ContinuousAt (fun x : ℂ => (ψ.symm (ψ X+ι x)).val) x :=
        continuous_subtype_val.continuousAt.comp (ContinuousAt.comp (g := ψ.symm) h₁ (by fun_prop))
      exact ContinuousAt.comp (g := Y) h₅ a
    · change ι.symm (readOff ψ (Φ (Y (ψ.symm (ψ X+ι x)).val))-ψ X) = x
      rw [h₃,readOff_val,ψ.right_inv h₂,add_sub_cancel_left,LinearIsometryEquiv.symm_apply_apply]
  · have src : ∀ᶠ Z in 𝓝[M] (Φ y), ∃ m : Z ∈ M, (⟨Z,m⟩ : ↥M) ∈ ψ.source := by
      have : ∀ᶠ Z : ↥M in 𝓝 X, ∃ m : Z.val ∈ M, (⟨Z.val,m⟩ : ↥M) ∈ ψ.source :=
        Eventually.mono (extChartAt_source_mem_nhds (I := 𝓡∂ 2) X) fun Z hZ => ⟨Z.2,hZ⟩
      rw [← map_nhds_subtype_val X]
      exact this
    filter_upwards [h.tends.eventually src,h.near,h.left] with w h₁ h₂ h₄
    obtain ⟨m,s⟩ := h₁
    constructor
    · have a := readOff_continuous (x := ⟨Φ w,m⟩) (continuousAt_extChartAt' (I := 𝓡∂ 2) (by simpa [ψ] using s))
      exact (ι.symm.continuous.tendsto _).comp ((a.tendsto.comp h₂.tends).sub_const _)
    · change Y (ψ.symm (ψ X+ι (ι.symm (readOff ψ (Φ w)-ψ X)))).val = w
      rw [LinearIsometryEquiv.apply_symm_apply,add_sub_cancel,readOff_val ψ ⟨Φ w,m⟩,ψ.left_inv s]
      exact h₄

end topChart

/-- **The half plane.** `g` is a homeomorphism, `g₁ ≥ 0` on `D`, and the points of `D` with `g₁ > 0` are interior points. Then `D` is near `y` the
set `g₁ ≥ 0`. -/
theorem homeo_halfplane {D : Set Plane} {y : Plane} (cD : Convex ℝ D) (fat : (interior D).Nonempty) (hy : y ∈ D) (g : Plane ≃ₜ Plane)
    (cl : ∀ᶠ z in 𝓝 y, z ∈ closure D → z ∈ D) (nn : ∀ᶠ z in 𝓝 y, z ∈ D → 0 ≤ (g z).1)
    (off : ∀ᶠ z in 𝓝 y, z ∈ D → 0 < (g z).1 → z ∈ interior D) : ∀ᶠ z in 𝓝 y, z ∈ D ↔ 0 ≤ (g z).1 := by
  have tS : Tendsto g.symm (𝓝 (g y)) (𝓝 y) := by
    have := g.symm.continuous.tendsto (g y)
    rwa [g.symm_apply_apply] at this
  obtain ⟨ε,hε,hB⟩ := Metric.eventually_nhds_iff_ball.mp (tS.eventually (nn.and (off.and cl)))
  let B := ball (g y) ε
  let e : Plane := (1,0)
  have pos (x : Plane) (δ : ℝ) : (x+δ • e).1 = x.1+δ := by simp [e]
  have line (x : Plane) : Tendsto (fun δ : ℝ => x+δ • e) (𝓝 0) (𝓝 x) := by
    have : Continuous fun δ : ℝ => x+δ • e := by fun_prop
    simpa using this.tendsto 0
  let V : Set Plane := B ∩ {x | 0 < x.1}
  let u : Set Plane := (B ∩ g.symm ⁻¹' interior D) ∩ {x | 0 < x.1}
  have ou : IsOpen u :=
    (isOpen_ball.inter (isOpen_interior.preimage g.symm.continuous)).inter (isOpen_lt continuous_const continuous_fst)
  have cD' (x) (hx : x ∈ B) (A : Set Plane) (hA : A ⊆ u) (m : x ∈ closure A) : g.symm x ∈ D := by
    refine (hB x hx).2.2 ?_
    have ne : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp m
    exact mem_closure_of_tendsto (g.symm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun a ha => interior_subset (hA ha).1.2)
  have conv : Convex ℝ V := (convex_ball _ _).inter (convex_halfSpace_gt (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear 0)
  have some : (V ∩ u).Nonempty := by
    have m : y ∈ closure (interior D) := by rw [cD.closure_interior_eq_closure_of_nonempty_interior fat]; exact subset_closure hy
    obtain ⟨w,w₁,w₃⟩ := mem_closure_iff_nhds.mp m _ (g.continuous.continuousAt.eventually (ball_mem_nhds _ hε))
    have w₁ : g w ∈ B := w₁
    have b := (hB _ w₁).1
    rw [g.symm_apply_apply] at b
    have w₀ : 0 < (g w).1 := by
      refine (b (interior_subset w₃)).lt_or_eq.elim id fun e₀ => ?_
      exfalso
      have a : ∀ᶠ x in 𝓝 (g w), x ∈ B ∧ g.symm x ∈ interior D := by
        refine Eventually.and (isOpen_ball.mem_nhds w₁) ?_
        exact g.symm.continuous.continuousAt.eventually (isOpen_interior.mem_nhds (by rw [g.symm_apply_apply]; exact w₃))
      obtain ⟨δ,hδ,h'⟩ := Metric.eventually_nhds_iff_ball.mp ((line (g w)).eventually a)
      have b := h' (-(δ/2)) (by rw [mem_ball_zero_iff,norm_neg,Real.norm_of_nonneg (by positivity)]; linarith)
      have c := (hB _ b.1).1 (interior_subset b.2)
      rw [g.apply_symm_apply,pos,← e₀] at c
      linarith
    exact ⟨g w,⟨w₁,w₀⟩,⟨w₁,by rw [mem_preimage,g.symm_apply_apply]; exact w₃⟩,w₀⟩
  have all : V ⊆ u := by
    refine conv.isPreconnected.subset_of_closure_inter_subset ou some fun x hx => ?_
    have d := cD' x hx.2.1 u subset_rfl hx.1
    exact ⟨⟨hx.2.1,(hB x hx.2.1).2.1 d (by rw [g.apply_symm_apply]; exact hx.2.2)⟩,hx.2.2⟩
  filter_upwards [nn,g.continuous.continuousAt.eventually (ball_mem_nhds _ hε)] with z h₁ h₃
  refine ⟨h₁,fun p => ?_⟩
  rw [← g.symm_apply_apply z]
  refine cD' (g z) h₃ V all ?_
  refine mem_closure_of_tendsto ((line (g z)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  have inB : ∀ᶠ δ : ℝ in 𝓝 0, g z+δ • e ∈ B := (line (g z)).eventually (isOpen_ball.mem_nhds h₃)
  filter_upwards [inB.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ a b
  refine ⟨a,?_⟩
  change 0 < (g z+δ • e).1
  rw [pos]
  exact add_pos_of_nonneg_of_pos p b


end SteklovLean.Realization.Assembly
