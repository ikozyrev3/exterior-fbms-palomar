module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.SurfaceCurvature

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic
end Steklov.Realization.Analytic
namespace SteklovLean.Realization.Finite.FreeBoundary
end SteklovLean.Realization.Finite.FreeBoundary
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

@[expose] public section

/-! **A chart with edge is a chart of the surface.** An immersion `E` of a domain `D` into the surface `M`, whose edge lies on the sphere and which leaves the sphere transversally, covers a neighbourhood of its point in `M`. No embeddedness of the
charts is used, only that `M` has some chart at the point. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

/-- `D` is near `x` the half plane `l ≥ l x`, and `n` points into it. -/
structure IsEdgeOf (D : Set Pl) (x : Pl) (l : Pl →L[ℝ] ℝ) (n : Pl) : Prop where
  half : ∀ᶠ y in 𝓝 x, y ∈ D ↔ l x ≤ l y
  inward : 0 < l n

/-- A function which is `1` on the edge and increases into the domain is smaller than `1` outside the domain. -/
theorem lt_one_outside {D : Set Pl} {x : Pl} {l : Pl →L[ℝ] ℝ} {n : Pl} (e : IsEdgeOf D x l n) {h : Pl → ℝ} {h' : Pl →L[ℝ] ℝ} (dh : HasStrictFDerivAt h h' x) (pos : 0 < h' n) (one : ∀ᶠ y in 𝓝 x, l y = l x → h y = 1) : ∀ᶠ y in 𝓝 x, y ∉ D → h y < 1 := by
  have ln := e.inward
  let T : Pl → Pl := fun y => y + ((l x - l y) / l n) • n
  have cT : Continuous T := by fun_prop
  have T0 : T x = x := by simp [T]
  have tT : Tendsto T (𝓝 x) (𝓝 x) := by simpa only [T0] using cT.tendsto x
  have n0 : 0 < ‖n‖ := norm_pos_iff.mpr fun q => by rw [q, map_zero] at pos; exact lt_irrefl _ pos
  have small := dh.isLittleO.bound (show 0 < h' n / (2 * ‖n‖) by positivity)
  have pr : Tendsto (fun y => (T y, y)) (𝓝 x) (𝓝 (x, x)) := tT.prodMk_nhds tendsto_id
  filter_upwards [e.half, pr.eventually small, tT.eventually one] with y h1 h2 h3 hy
  have ly : l y < l x := not_le.mp fun q => hy (h1.mpr q)
  set t := (l x - l y) / l n with ht
  have t0 : 0 < t := div_pos (by linarith) ln
  have lT : l (T y) = l x := by
    change l (y + t • n) = _
    rw [map_add, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ ln.ne']
    ring
  have dT : T y - y = t • n := add_sub_cancel_left _ _
  have k := h2
  rw [dT, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos t0, h3 lT] at k
  have k1 : h' n / (2 * ‖n‖) * (t * ‖n‖) = t * h' n / 2 := by field_simp
  rw [k1] at k
  have := (abs_le.mp k).1
  have : 0 < t * h' n := mul_pos t0 pos
  linarith

/-- **An immersion into the surface is a chart of the surface**, at an interior point of its domain or at an edge on the sphere. -/
theorem chart_of_immersion {M : Set ExteriorAmbient} {E Ψ : Pl → ExteriorAmbient} {D D' : Set Pl} {x z : Pl} (h' : surfaceChart M Ψ D' z) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hE : ContDiffAt ℝ 2 E x) (inj : Injective (fderiv ℝ E x)) (cv : Convex ℝ D) (fat : (interior D).Nonempty)
    (mem : x ∈ D) (into : ∀ᶠ y in 𝓝[D] x, E y ∈ M) (e : E x = Ψ z)
    (edge : D ∈ 𝓝 x ∨ ∃ l n, IsEdgeOf D x l n ∧ (∀ᶠ y in 𝓝 x, l y = l x → ‖E y‖ = 1) ∧ ⟪E x, fderiv ℝ E x n⟫ ≠ 0) : surfaceChart M E D x := by
  refine ⟨hE, inj, cv, fat, mem, ?_⟩
  obtain ⟨Y, cY, hY⟩ := immersion_local_parameters (n := 2) (by norm_num) h'.smooth h'.inj
  have y0 : Y (Ψ z) = z := hY.self_of_nhds
  have ev : ∀ᶠ X in 𝓝[M] (Ψ z), Ψ (Y X) = X ∧ Y X ∈ D' := by
    rw [← h'.nhds]
    change ∀ᶠ z in 𝓝[D'] z, Ψ (Y (Ψ z)) = Ψ z ∧ Y (Ψ z) ∈ D'
    filter_upwards [hY.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 h2
    rw [h1]
    exact ⟨rfl, h2⟩
  have t : Tendsto E (𝓝[D] x) (𝓝[M] (Ψ z)) := by
    rw [← e]
    exact tendsto_nhdsWithin_iff.mpr ⟨hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, into⟩
  let J : Pl → Pl := Y ∘ E
  have cJ : ContDiffAt ℝ 2 J x := (show ContDiffAt ℝ 2 Y (E x) by rw [e]; exact cY).comp x hE
  have J0 : J x = z := by change Y (E x) = z; rw [e, y0]
  have eq : E =ᶠ[𝓝[D] x] Ψ ∘ J := (t.eventually ev).mono fun _ h => h.1.symm
  have inD : ∀ᶠ y in 𝓝[D] x, J y ∈ D' := (t.eventually ev).mono fun _ h => h.2
  have cP : ContDiffAt ℝ 2 (Ψ ∘ J) x := (show ContDiffAt ℝ 2 Ψ (J x) by rw [J0]; exact h'.smooth).comp x cJ
  have dJ : HasFDerivAt J (fderiv ℝ J x) x := (cJ.differentiableAt (by norm_num)).hasFDerivAt
  have dP : HasFDerivAt Ψ (fderiv ℝ Ψ z) (J x) := by rw [J0]; exact (h'.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have d1 : fderiv ℝ E x = (fderiv ℝ Ψ z).comp (fderiv ℝ J x) := (uniqueDiffOn_convex cv fat x mem).eq (hE.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    ((dP.comp x dJ).hasFDerivWithinAt.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin mem))
  have iJ : Injective (fderiv ℝ J x) := fun a b q => inj (by rw [d1]; exact congrArg (fderiv ℝ Ψ z) q)
  have open_ : map J (𝓝 x) = 𝓝 z := by
    let A : Pl ≃L[ℝ] Pl := (LinearEquiv.ofInjectiveEndo (fderiv ℝ J x).toLinearMap iJ).toContinuousLinearEquiv
    have hA : (A : Pl →L[ℝ] Pl) = fderiv ℝ J x := ContinuousLinearMap.ext fun _ => rfl
    have k := cJ.hasStrictFDerivAt (by norm_num)
    rw [← hA] at k
    have := k.map_nhds_eq_of_equiv
    rwa [J0] at this
  have back : ∀ᶠ y in 𝓝 x, J y ∈ D' → y ∈ D := by
    rcases edge with hD | ⟨l, n, ed, one, tr⟩
    · filter_upwards [hD] with y hy _ using hy
    · let h : Pl → ℝ := fun y => ⟪(Ψ ∘ J) y, (Ψ ∘ J) y⟫
      have hh : ContDiffAt ℝ 2 h x := cP.inner ℝ cP
      have onM : ∀ᶠ y in 𝓝 x, J y ∈ D' → Ψ (J y) ∈ M := by
        have k : ∀ᶠ w in 𝓝[D'] z, Ψ w ∈ M := by
          have : ∀ᶠ X in 𝓝[M] (Ψ z), X ∈ M := self_mem_nhdsWithin
          rwa [← h'.nhds] at this
        have tJ : Tendsto J (𝓝 x) (𝓝 z) := by have := cJ.continuousAt.tendsto; rwa [J0] at this
        exact tJ.eventually (eventually_nhdsWithin_iff.mp k)
      have dv (v : Pl) : fderiv ℝ h x v = 2 * ⟪E x, fderiv ℝ E x v⟫ := by
        have dd := (dP.comp x dJ).inner ℝ (dP.comp x dJ)
        have ex : (Ψ ∘ J) x = E x := (eq.self_of_nhdsWithin mem).symm
        rw [dd.fderiv]
        change ⟪(Ψ ∘ J) x, (fderiv ℝ Ψ z).comp (fderiv ℝ J x) v⟫ + ⟪(fderiv ℝ Ψ z).comp (fderiv ℝ J x) v, (Ψ ∘ J) x⟫ = _
        rw [← d1, ex, real_inner_comm (E x)]
        ring
      have one' : ∀ᶠ y in 𝓝 x, l y = l x → h y = 1 := by
        filter_upwards [one, ed.half, eventually_nhdsWithin_iff.mp eq] with y h1 h2 h3 h4
        have m : y ∈ D := h2.mpr h4.ge
        change ⟪(Ψ ∘ J) y, (Ψ ∘ J) y⟫ = 1
        rw [← h3 m, real_inner_self_eq_norm_sq, h1 h4, one_pow]
      -- the derivative into the domain is not negative, because the surface is exterior
      have pos : 0 < fderiv ℝ h x n := by
        have ne : fderiv ℝ h x n ≠ 0 := by rw [dv]; exact mul_ne_zero two_ne_zero tr
        refine lt_of_le_of_ne (not_lt.mp fun neg => ?_) ne.symm
        have ds : HasDerivAt (fun s : ℝ => h (x + s • n)) (fderiv ℝ h x n) 0 := by
          have k : HasDerivAt (fun s : ℝ => x + s • n) n 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x
          have hx' : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • n) := by simpa using (hh.differentiableAt (by norm_num)).hasFDerivAt
          exact hx'.comp_hasDerivAt 0 k
        have lt := (hasDerivAt_iff_tendsto_slope.mp ds).mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))
        have c : Tendsto (fun s : ℝ => x + s • n) (𝓝[>] 0) (𝓝 x) := by
          have : Continuous fun s : ℝ => x + s • n := by fun_prop
          have := this.tendsto 0
          rw [zero_smul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        obtain ⟨s, s1, s2, s3, s4, s5⟩ := ((lt.eventually (gt_mem_nhds neg)).and ((c.eventually ed.half).and ((c.eventually (eventually_nhdsWithin_iff.mp eq)).and ((c.eventually (eventually_nhdsWithin_iff.mp into)).and (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi (0 : ℝ)))))).exists
        have m : x + s • n ∈ D := s2.mpr (by rw [map_add, map_smul, smul_eq_mul]; have := mul_pos s5 ed.inward; linarith)
        have h1 : 1 ≤ h (x + s • n) := by
          change 1 ≤ ⟪(Ψ ∘ J) (x + s • n), (Ψ ∘ J) (x + s • n)⟫
          rw [← s3 m, real_inner_self_eq_norm_sq]
          exact one_le_pow₀ (ext _ (s4 m))
        have h0 : h x = 1 := one'.self_of_nhds rfl
        rw [slope_def_field, zero_smul, add_zero, h0, sub_zero] at s1
        exact absurd s1 (not_lt.mpr (div_nonneg (by linarith) (le_of_lt s5)))
      filter_upwards [lt_one_outside ed (hh.hasStrictFDerivAt (by norm_num)) pos one', onM] with y h1 h2 h3
      by_contra no
      have k := h1 no
      change ⟪Ψ (J y), Ψ (J y)⟫ < 1 at k
      rw [real_inner_self_eq_norm_sq] at k
      have := one_le_pow₀ (n := 2) (ext _ (h2 h3))
      linarith
  have mD : map J (𝓝[D] x) = 𝓝[D'] z := by
    refine le_antisymm (tendsto_nhdsWithin_iff.mpr ⟨by have := cJ.continuousAt.tendsto; rw [J0] at this; exact this.mono_left nhdsWithin_le_nhds, inD⟩) fun s hs => ?_
    have k : {y | (y ∈ D → J y ∈ s) ∧ (J y ∈ D' → y ∈ D)} ∈ 𝓝 x := (eventually_nhdsWithin_iff.mp hs).and back
    have k2 := image_mem_map (m := J) k
    rw [open_] at k2
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [k2] with w ⟨y, hy, ey⟩ hw
    subst ey
    exact hy.1 (hy.2 hw)
  rw [e, ← h'.nhds, ← mD, Filter.map_map]
  exact Filter.map_congr eq


end Steklov.Realization.Nonlinear
