module

public import SteklovLean.Realization.Flux.CorrectedChart

@[expose] public section

/-!
# The tail of a half bridge continued over the sheet

`sheet_height_ring`: over the half ring `3ρ < r < 9/2 ρ` the sheet is the graph of a function that is `C⁶` across the unit sphere (this is
`StackOuter.sheet_height` away from the radius `4ρ`). `seamData.charted`: the seam map is a chart of class `C³` of the surface at the
radii `4ρ ≤ r < 9/2 ρ`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge SteklovLean.Realization.Flux
local notation "Plane" => ℝ × ℝ

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ e : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
  {j : stackMarks ell N k} {g : Plane → stackCylinder}

/-- Near a point of the ring the sheet is the graph of a function that is `C⁶` across the unit sphere. -/
theorem sheet_height_ring (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) {g : Plane → stackCylinder}
    (S : ∀ y ∈ halfRing (3*ρ) (9/2*ρ), g y ∈ stackBase a ell ρ k ∧ centreDistance (stackCentre a j) (g y) ≤ 15*ρ ∧
      markCoord a o p (u k) j (g y) = y) {y₀ : Plane} (hy : y₀ ∈ halfPlane) (h₀ : 3*ρ < flatRadius y₀) (h₀' : flatRadius y₀ < 9/2*ρ)
    {Φ : Plane → ExteriorAmbient} (hΦ : sheetExt (u k) (cylinderLift (g y₀) (g y₀)) Φ) :
    ∃ h : Plane → ℝ, ContDiffAt ℝ 6 h y₀ ∧ ∀ᶠ y in 𝓝[halfPlane] y₀,
      stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (chartGraph h y) =
        outerSheet (4/5) (u k) (g y) := by
  let A := halfRing (3*ρ) (9/2*ρ)
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  let l : Plane → Plane := fun y => cylinderLift (g y₀) (g y)
  have hA : y₀ ∈ A := ⟨hy,h₀.le,h₀'.le⟩
  have nb : A ∈ 𝓝[halfPlane] y₀ := by
    filter_upwards [self_mem_nhdsWithin,(flatRadius_continuous.continuousAt.eventually_const_lt
      (show 3*ρ < flatRadius y₀ by linarith)).filter_mono nhdsWithin_le_nhds,
      (flatRadius_continuous.continuousAt.eventually_lt_const
      (show flatRadius y₀ < 9/2*ρ by linarith)).filter_mono nhdsWithin_le_nhds] with y h₁ h₂ h₃
    exact ⟨h₁,h₂.le,h₃.le⟩
  have eA : 𝓝[A] y₀ = 𝓝[halfPlane] y₀ :=
    le_antisymm (nhdsWithin_mono _ fun y hy => hy.1) (nhdsWithin_le_iff.mpr nb)
  have ud : UniqueDiffWithinAt ℝ A y₀ :=
    (uniqueDiffOn_convex halfPlane_convex halfPlane_fat y₀ hy).mono_nhds eA.ge
  have lip : ∀ y ∈ A, ‖l y - l y₀‖ ≤ 4*‖y-y₀‖ := by
    intro y hyA
    obtain ⟨b₁,c₁,m₁⟩ := S y₀ hA
    obtain ⟨b₂,c₂,m₂⟩ := S y hyA
    have h := H.loc.lip j _ b₁ _ b₂ (by linarith) (by linarith)
    rw [m₁,m₂] at h
    exact (cylinderLift_dist _ _).trans_le ((collar_dist _ _).trans h)
  have lim : Tendsto l (𝓝[A] y₀) (𝓝 (l y₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t : Tendsto (fun y : Plane => 4*‖y-y₀‖) (𝓝[A] y₀) (𝓝 0) := by
      have : Tendsto (fun y : Plane => 4*‖y-y₀‖) (𝓝 y₀) (𝓝 (4*‖y₀-y₀‖)) :=
        (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto y₀
      rw [sub_self,norm_zero,mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (eventually_mem_nhdsWithin.mono lip) t
  have val : ∀ᶠ y in 𝓝[A] y₀, outerSheet (4/5) (u k) (g y) = Φ (l y) := by
    filter_upwards [lim.eventually hΦ.extends_] with y hy'
    have := hy' (g y).1.property
    rwa [show ((⟨(l y).1,(g y).1.property⟩,((l y).2 : AddCircle (2*Real.pi))) : stackCylinder) = g y
      from cylinderLift_coe _ _] at this
  have hor (y : Plane) (hyA : y ∈ A) : horizontalCoord (framedCoord L (outerSheet (4/5) (u k) (g y))) = y := by
    have := (S y hyA).2.2
    rw [markCoord_space] at this
    exact this
  have v0 : outerSheet (4/5) (u k) (g y₀) = Φ (l y₀) := val.self_of_nhdsWithin hA
  have ne0 : y₀ ≠ 0 := by
    intro e
    have : flatRadius (0 : Plane) = 0 := by simp [flatRadius,articlePregluingRadiusSq]
    rw [e,this] at h₀
    linarith
  have hc0 : horizontalCoord (framedCoord L (Φ (l y₀))) = y₀ := by rw [← v0]; exact hor y₀ hA
  let Q : Plane → ExteriorAmbient := fun x => framedCoord L (Φ x)
  have hQ : ContDiffAt ℝ 6 Q (l y₀) :=
    ContDiffAt.comp (g := framedCoord L) (f := Φ) (l y₀) (framedCoord_regular (by rwa [hc0])) hΦ.smooth
  have hQi (i : Fin 3) : ContDiffAt ℝ 6 (fun x => (Q x).ofLp i) (l y₀) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.comp (l y₀) hQ
  have hP : ContDiffAt ℝ 6 (fun x => horizontalCoord (framedCoord L (Φ x))) (l y₀) := (hQi 0).prodMk (hQi 1)
  obtain ⟨I,hI,I0,gI,PI⟩ := section_regular ud hA hP (L := 4) (eventually_mem_nhdsWithin.mono lip) (by
    filter_upwards [val,eventually_mem_nhdsWithin] with y e hyA
    change horizontalCoord (framedCoord L (Φ (l y))) = y
    rw [← e]
    exact hor y hyA)
  let h : Plane → ℝ := fun y => (Q (I y)).ofLp 2
  refine ⟨h,ContDiffAt.comp (g := fun x => (Q x).ofLp 2) (f := I) y₀ (by rw [I0]; exact hQi 2) hI,?_⟩
  rw [← eA]
  filter_upwards [val,gI,PI.filter_mono nhdsWithin_le_nhds,(isOpen_ne.eventually_mem ne0).filter_mono
    nhdsWithin_le_nhds] with y e₁ e₂ e₃ hne
  have := framed_chart (L := L) (Z := Φ (I y)) (by rw [e₃]; exact hne) h (by rw [e₃])
  rw [e₃] at this
  change L (chartGraph h y) = _
  rw [this,e₁]
  exact congrArg Φ e₂.symm

/-- The seam map is a chart of class `C³` outside the seam. -/
theorem seamData.charted (T : seamData a o p ell ρ ζ e u D k j g) (reg : heightsRegular (D j.1.val.val j.2) ρ) {y₀ : Plane}
    (hy : y₀ ∈ halfPlane) (h₀ : 4*ρ ≤ flatRadius y₀) (h₁ : flatRadius y₀ < 9/2*ρ)
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ, sheetExt (u k) (cylinderLift x x) Φ) :
    chartedAt (stackSurface a o p ell ρ u D) (seamMap a o p ρ e u D j g) halfPlane y₀ := by
  classical
  rcases h₀.eq_or_lt with h | h₀'
  · obtain ⟨Ψ,s,c,-,ev⟩ := seam_smooth T reg hy h.symm ext
    exact ⟨Ψ,s,ev,c⟩
  have hρ := T.pos
  have hρ1 := T.small
  have H := T.sheets k T.mem
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  have hs₀ : y₀ ∈ seamRing ρ := ⟨hy,h₀,h₁.le⟩
  have sec (y : Plane) : ∃ x : stackCylinder, y ∈ halfRing (3*ρ) (9/2*ρ) → x ∈ stackBase a ell ρ k ∧
      centreDistance (stackCentre a j) x ≤ 15*ρ ∧ markCoord a o p (u k) j x = y := by
    by_cases hy : y ∈ halfRing (3*ρ) (9/2*ρ)
    · obtain ⟨x,hx⟩ := H.loc.cover j y (ring_wide hρ hy)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨stackCentre a j,fun h => absurd h hy⟩
  choose g' hg' using sec
  have same (y : Plane) (hy : y ∈ seamRing ρ) : g y = g' y := by
    obtain ⟨b₁,b₂,b₃⟩ := hg' y ⟨hy.1,by linarith [hy.2.1],hy.2.2⟩
    exact H.loc.inj j (T.sect.base y hy) b₁ (by linarith [T.sect.close y hy]) (by linarith)
      ((T.sect.coord y hy).trans b₃.symm)
  obtain ⟨Φ,hΦ⟩ := ext (g' y₀) (by rw [← same y₀ hs₀]; exact T.sect.cut H hρ hs₀)
  obtain ⟨h,hh,eh⟩ := sheet_height_ring (j := j) H hρ hg' hy (by linarith) h₁ hΦ
  have ring : ∀ᶠ y in 𝓝[halfPlane] y₀, y ∈ halfPlane ∧ 4*ρ < flatRadius y ∧ flatRadius y < 9/2*ρ := by
    filter_upwards [self_mem_nhdsWithin,(flatRadius_continuous.continuousAt.eventually_const_lt h₀').filter_mono nhdsWithin_le_nhds,
      (flatRadius_continuous.continuousAt.eventually_lt_const h₁).filter_mono nhdsWithin_le_nhds] with y a b c using ⟨a,b,c⟩
  have ev : seamMap a o p ρ e u D j g =ᶠ[𝓝[halfPlane] y₀] L ∘ chartGraph h := by
    filter_upwards [eh,ring] with y ey hy'
    have hs : y ∈ seamRing ρ := ⟨hy'.1,hy'.2.1.le,hy'.2.2.le⟩
    rw [T.sheet hs,same y hs,← ey]; rfl
  have y1 : y₀.1 < 1 := by
    have : y₀.1 ≤ flatRadius y₀ := (le_abs_self _).trans (Real.abs_le_sqrt (by
      unfold articlePregluingRadiusSq; linarith [sq_nonneg y₀.2]))
    linarith
  obtain ⟨s,inj⟩ := graph_chart_regular hh y1
  have e₀ := ev.self_of_nhdsWithin hy
  have sm := L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ s
  refine ⟨L ∘ chartGraph h,sm.of_le (by norm_num),ev,⟨sm.of_le (by norm_num),?_,halfPlane_convex,halfPlane_fat,hy,?_⟩⟩
  · have e' : fderiv ℝ (L ∘ chartGraph h) y₀ = (L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp
        (fderiv ℝ (chartGraph h) y₀) := L.toContinuousLinearEquiv.comp_fderiv
    intro v w h
    rw [e'] at h
    exact inj (L.injective h)
  · rw [← Filter.map_congr ev,← e₀]
    refine le_antisymm ?_ (T.nhds hy (by linarith) h₁)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have c : ContinuousWithinAt (L ∘ chartGraph h) halfPlane y₀ :=
        ((L.continuous.continuousAt).comp s.continuousAt).continuousWithinAt
      exact (c.congr_of_eventuallyEq ev e₀).tendsto
    · filter_upwards [ring] with y hy'
      exact (T.inverse hy'.1 (by linarith [hy'.2.1]) hy'.2.2.le).2.2

end SteklovLean.Realization.Finite.StackOuter
