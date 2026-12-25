module

public import SteklovLean.Realization.Finite.SurfaceCurvature

@[expose] public section

/-!
# Continuity of the mean curvature

A chart of a surface at one point is a chart at all nearby points. Hence the mean curvature of a surface with a
continuous unit normal is continuous, up to the rim and across all curves along which the surface was glued.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

theorem surfaceChart.nearby {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane}
    {y : Plane} (h : surfaceChart M Φ D y) : ∀ᶠ w in 𝓝[D] y, surfaceChart M Φ D w := by
  obtain ⟨Y,hY,hl⟩ := immersion_local_parameters (n := 2) (by norm_num) h.smooth h.inj
  have inv : ∀ᶠ X in 𝓝[M] (Φ y), Φ (Y X) = X ∧ Y X ∈ D := by
    rw [← h.nhds]
    change ∀ᶠ w in 𝓝[D] y, Φ (Y (Φ w)) = Φ w ∧ Y (Φ w) ∈ D
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w h₁ h₂
    rw [h₁]
    exact ⟨rfl,h₂⟩
  have inv' : ∀ᶠ w in 𝓝[D] y, ∀ᶠ X in 𝓝[M] (Φ w), Φ (Y X) = X ∧ Y X ∈ D := by
    have h₁ := eventually_eventually_nhdsWithin.mpr inv
    rw [← h.nhds] at h₁
    exact h₁
  have mem : ∀ᶠ w in 𝓝[D] y, ∀ᶠ z in 𝓝[D] w, Φ z ∈ M := by
    refine eventually_eventually_nhdsWithin.mpr ?_
    have : ∀ᶠ X in map Φ (𝓝[D] y), X ∈ M := by rw [h.nhds]; exact self_mem_nhdsWithin
    exact this
  have sY : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ 2 Y (Φ w) :=
    h.smooth.continuousAt.eventually (hY.eventually (by simp))
  filter_upwards [inv',mem,self_mem_nhdsWithin,
    (h.smooth.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr hl).filter_mono nhdsWithin_le_nhds,
    sY.filter_mono nhdsWithin_le_nhds] with w i m hw s l sy
  have left : Y (Φ w) = w := l.self_of_nhds
  have dΦ : DifferentiableAt ℝ Φ w := s.differentiableAt (by simp)
  have dY : DifferentiableAt ℝ Y (Φ w) := sy.differentiableAt (by simp)
  refine ⟨s,fun u v huv => ?_,h.convex,h.fat,hw,le_antisymm ?_ ?_⟩
  · have e : (fderiv ℝ Y (Φ w)).comp (fderiv ℝ Φ w) = ContinuousLinearMap.id ℝ Plane := by
      rw [← fderiv_comp w dY dΦ]
      have e' : Y ∘ Φ =ᶠ[𝓝 w] id := l
      rw [e'.fderiv_eq,fderiv_id]
    have a (u : Plane) : fderiv ℝ Y (Φ w) (fderiv ℝ Φ w u) = u :=
      congrArg (fun A : Plane →L[ℝ] Plane => A u) e
    rw [← a u,← a v,huv]
  · exact tendsto_nhdsWithin_iff.mpr ⟨s.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,m⟩
  · have t : Tendsto Y (𝓝[M] (Φ w)) (𝓝[D] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,i.mono fun X h => h.2⟩
      have := sy.continuousAt.tendsto
      rw [left] at this
      exact this.mono_left nhdsWithin_le_nhds
    calc 𝓝[M] (Φ w) = map (Φ ∘ Y) (𝓝[M] (Φ w)) := by
          have e : Φ ∘ Y =ᶠ[𝓝[M] (Φ w)] id := i.mono fun X h => h.1
          rw [map_congr e,map_id]
      _ = map Φ (map Y (𝓝[M] (Φ w))) := map_map.symm
      _ ≤ map Φ (𝓝[D] w) := map_mono t

/-- **The mean curvature is continuous on the surface.** -/
theorem curvature_continuous {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X)) :
    ContinuousOn H M := by
  intro X hX
  obtain ⟨Φ,D,y,c,rfl,hy⟩ := hH X hX
  have val : ∀ᶠ w in 𝓝[D] y, H (Φ w) = secondTrace (ν (Φ w)) Φ w := by
    have mem : ∀ᶠ w in 𝓝[D] y, Φ w ∈ M := by
      have : ∀ᶠ X in map Φ (𝓝[D] y), X ∈ M := by rw [c.nhds]; exact self_mem_nhdsWithin
      exact this
    filter_upwards [c.nearby,mem] with w h₁ h₂
    exact curvatureAt_unique (hν.2 _ h₂).2 (hH _ h₂) ⟨Φ,D,w,h₁,rfl,rfl⟩
  change Tendsto H (𝓝[M] (Φ y)) (𝓝 (H (Φ y)))
  rw [← c.nhds,← hy]
  change Tendsto (fun w => H (Φ w)) (𝓝[D] y) _
  refine Tendsto.congr' (val.mono fun w h => h.symm) ?_
  have t : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := c.nhds.le
  have n : Tendsto (fun w => ν (Φ w)) (𝓝[D] y) (𝓝 (ν (Φ y))) := (hν.1 _ hX).tendsto.comp t
  have c₁ : ContDiffAt ℝ 1 (fderiv ℝ Φ) y := c.smooth.fderiv_right (by norm_num)
  have d₁ (v : Plane) : Tendsto (fun w => fderiv ℝ Φ w v) (𝓝[D] y) (𝓝 (fderiv ℝ Φ y v)) :=
    (c₁.continuousAt.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have d₂ (v w : Plane) : Tendsto (fun z => fderiv ℝ (fderiv ℝ Φ) z v w) (𝓝[D] y)
      (𝓝 (fderiv ℝ (fderiv ℝ Φ) y v w)) :=
    ((((c₁.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply
      continuousAt_const).clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have E := (d₁ (1,0)).inner (𝕜 := ℝ) (d₁ (1,0))
  have F := (d₁ (1,0)).inner (𝕜 := ℝ) (d₁ (0,1))
  have G := (d₁ (0,1)).inner (𝕜 := ℝ) (d₁ (0,1))
  have e := n.inner (𝕜 := ℝ) (d₂ (1,0) (1,0))
  have g := n.inner (𝕜 := ℝ) (d₂ (0,1) (0,1))
  have f := n.inner (𝕜 := ℝ) (d₂ (1,0) (0,1))
  have g0 := gram_ne_zero c.inj
  unfold secondTrace traceForm
  exact (((G.mul e).add (E.mul g)).sub ((F.const_mul 2).mul f)).div ((E.mul G).sub (F.pow 2)) g0

end SteklovLean.Realization.Finite.InitialError
