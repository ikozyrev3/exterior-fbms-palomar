module

public import SteklovLean.Realization.Finite.StackCollarChart
public import SteklovLean.Realization.Finite.StackSeamMap

@[expose] public section

/-!
# Charts of the stacking at the seams

At the radius `4ρ` the collar of a half bridge continues as the sheet. The height of the sheet over a half ring
around this radius is the restriction of a `C⁶` function, also at the points of the unit sphere, and the outer
matching puts it into the collar. Its graph is a chart of the surface.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

theorem ring_wide {ρ : ℝ} (hρ : 0 < ρ) {y : Plane} (hy : y ∈ halfRing (3*ρ) (9/2*ρ)) : y ∈ wideHalfAnnulus ρ := by
  obtain ⟨h₀,h₁,h₂⟩ := hy
  have es : flatRadius y^2 = y.1^2+y.2^2 := flatRadius_sq y
  have n₁ : |y.1| ≤ flatRadius y := Real.abs_le_sqrt (by unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2])
  have n₂ : |y.2| ≤ flatRadius y := Real.abs_le_sqrt (by unfold articlePregluingRadiusSq; linarith [sq_nonneg y.1])
  refine ⟨h₀,?_,?_⟩
  · by_contra! h
    have m₁ : |y.1| < 2*ρ := (le_max_left |y.1| |y.2|).trans_lt h
    have m₂ : |y.2| < 2*ρ := (le_max_right |y.1| |y.2|).trans_lt h
    have s₁ := pow_le_pow_left₀ (abs_nonneg _) m₁.le 2
    have s₂ := pow_le_pow_left₀ (abs_nonneg _) m₂.le 2
    rw [sq_abs] at s₁ s₂
    have s₃ := pow_le_pow_left₀ (by positivity) h₁ 2
    have : 0 < ρ^2 := by positivity
    linarith
  · change max |y.1| |y.2| ≤ _
    refine max_le ?_ ?_ <;> linarith

theorem chartGraph_inj {f h : Plane → ℝ} {y : Plane} (hy : y.1 < 1) (e : chartGraph f y = chartGraph h y) :
    f y = h y := by
  have den (f : Plane → ℝ) : 0 < sphereChartDenom (articlePregluingVerticalGraphPoint f y) := by
    unfold sphereChartDenom
    rw [articlePregluingVerticalGraphPoint_coord0]
    linarith [sq_nonneg ‖articlePregluingVerticalGraphPoint f y‖]
  have := congrArg sphereChartInverse e
  unfold chartGraph at this
  rw [sphereChartInverse_leftInverse_of_denom_pos _ (den f),
    sphereChartInverse_leftInverse_of_denom_pos _ (den h)] at this
  have := congrArg (fun X : ExteriorAmbient => X.ofLp 2) this
  simpa only [articlePregluingVerticalGraphPoint_coord2] using this

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ e : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
  {j : stackMarks ell N k} {g : Plane → stackCylinder}

/-- Near a point of the seam the sheet is the graph of a function that is `C⁶` across the unit sphere. -/
theorem sheet_height (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) {g : Plane → stackCylinder}
    (S : ∀ y ∈ halfRing (3*ρ) (9/2*ρ), g y ∈ stackBase a ell ρ k ∧ centreDistance (stackCentre a j) (g y) ≤ 15*ρ ∧
      markCoord a o p (u k) j (g y) = y) {y₀ : Plane} (hy : y₀ ∈ halfPlane) (h₀ : flatRadius y₀ = 4*ρ)
    {Φ : Plane → ExteriorAmbient} (hΦ : sheetExt (u k) (cylinderLift (g y₀) (g y₀)) Φ) :
    ∃ h : Plane → ℝ, ContDiffAt ℝ 6 h y₀ ∧ ∀ᶠ y in 𝓝[halfPlane] y₀,
      stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (chartGraph h y) =
        outerSheet (4/5) (u k) (g y) := by
  let A := halfRing (3*ρ) (9/2*ρ)
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  let l : Plane → Plane := fun y => cylinderLift (g y₀) (g y)
  have hA : y₀ ∈ A := ⟨hy,by linarith,by linarith⟩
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

/-- **The chart at the seam.** -/
theorem seamData.chart (T : seamData a o p ell ρ ζ e u D k j g)
    (reg : heightsRegular (D j.1.val.val j.2) ρ) {y₀ : Plane} (hy : y₀ ∈ halfPlane) (h₀ : flatRadius y₀ = 4*ρ)
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ, sheetExt (u k) (cylinderLift x x) Φ) :
    ∃ Ψ : Plane → ExteriorAmbient, surfaceChart (stackSurface a o p ell ρ u D) Ψ halfPlane y₀ ∧
      Ψ y₀ = seamMap a o p ρ e u D j g y₀ ∧ seamMap a o p ρ e u D j g =ᶠ[𝓝[halfPlane] y₀] Ψ := by
  classical
  have hρ := T.pos
  have hρ1 := T.small
  have H := T.sheets k T.mem
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  have hs₀ : y₀ ∈ seamRing ρ := ⟨hy,h₀.ge,by linarith⟩
  -- the section over the larger ring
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
  obtain ⟨h,hh,eh⟩ := sheet_height (j := j) H hρ hg' hy h₀ hΦ
  -- the outer height
  obtain ⟨g₁,G⟩ := T.graph
  have out : ∀ᶠ y in 𝓝[halfPlane] y₀, flatRadius y ≤ 4*ρ → (D j.1.val.val j.2).outer e y = h y := by
    filter_upwards [eh,self_mem_nhdsWithin,(flatRadius_continuous.continuousAt.eventually_const_lt
      (show 3*ρ < flatRadius y₀ by linarith)).filter_mono nhdsWithin_le_nhds] with y ey hy' h₃ h₄
    have ha : y ∈ halfAnnulus ρ := ⟨hy',h₃.le,h₄⟩
    obtain ⟨b₁,b₂⟩ := G.base y ha
    obtain ⟨c₁,c₂,c₃⟩ := hg' y ⟨hy',h₃.le,by linarith⟩
    have eg : g₁ y = g' y := by
      refine H.loc.inj j b₁ c₁ ?_ (by linarith) ?_
      · change centreDistance (boundaryCylinderPoint (4/5) (a j.1.val.val j.2)) (g₁ y) ≤ _
        linarith
      · rw [c₃]
        exact G.horizontal y ha
    have y1 : y.1 < 1 := by
      have : y.1 ≤ flatRadius y := (le_abs_self _).trans (Real.abs_le_sqrt (by
        unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
      linarith
    refine chartGraph_inj y1 (L.injective ?_)
    rw [ey,← eg]
    exact G.graph y ha
  have rad (y : Plane) (c : ℝ) (hc : 0 ≤ c) (h : flatRadius y ≤ c) : articlePregluingRadiusSq y ≤ c^2 := by
    rw [← flatRadius_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have rad' (y : Plane) (c : ℝ) (hc : 0 ≤ c) (h : c ≤ flatRadius y) : c^2 ≤ articlePregluingRadiusSq y := by
    rw [← flatRadius_sq]; exact pow_le_pow_left₀ hc h 2
  obtain ⟨P,hP,eP⟩ := (reg.2 e T.unit).1 y₀ ⟨hy,rad' _ _ hρ.le (by linarith),rad _ _ (by positivity) h₀.le⟩
  let K := articlePregluingOuterInterpolation ρ P h
  have hK : ContDiffAt ℝ 6 K y₀ := by
    have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight (3*ρ) (4*ρ)) y₀ :=
      articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
    exact (hw.mul hP).add ((contDiffAt_const.sub hw).mul hh)
  have ev : seamMap a o p ρ e u D j g =ᶠ[𝓝[halfPlane] y₀] L ∘ chartGraph K := by
    filter_upwards [eh,out,self_mem_nhdsWithin,(eventually_nhdsWithin_iff.mp eP).filter_mono nhdsWithin_le_nhds,
      (flatRadius_continuous.continuousAt.eventually_const_lt
      (show 3*ρ < flatRadius y₀ by linarith)).filter_mono nhdsWithin_le_nhds,
      (flatRadius_continuous.continuousAt.eventually_lt_const
      (show flatRadius y₀ < 9/2*ρ by linarith)).filter_mono nhdsWithin_le_nhds] with y ey oy hy' Py h₃ h₄
    have cg {f : Plane → ℝ} (e : f y = K y) : chartGraph f y = chartGraph K y := by
      unfold chartGraph articlePregluingVerticalGraphPoint; rw [e]
    rcases le_total (flatRadius y) (4*ρ) with h₅ | h₅
    · rw [seamMap_collar h₅]
      refine congrArg L (cg ?_)
      have p₁ := Py ⟨hy',rad' _ _ hρ.le (by linarith),rad _ _ (by positivity) h₅⟩
      unfold StackHalfBridge.collar interpolant
      rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (rad' _ _ (by positivity) (by linarith))]
      simp only [K,articlePregluingOuterInterpolation,articlePregluingGraphBlend,p₁,oy h₅]
    · have hs : y ∈ seamRing ρ := ⟨hy',h₅,h₄.le⟩
      rw [T.sheet hs,same y hs,← ey]
      exact congrArg L (cg (articlePregluingOuterInterpolation_eq_outer hρ _ _ _ (rad' _ _ (by positivity) h₅)).symm)
  have y1 : y₀.1 < 1 := by
    have : y₀.1 ≤ flatRadius y₀ := (le_abs_self _).trans (Real.abs_le_sqrt (by
      unfold articlePregluingRadiusSq; linarith [sq_nonneg y₀.2]))
    linarith
  obtain ⟨s,inj⟩ := graph_chart_regular hK y1
  have e₀ := ev.self_of_nhdsWithin hy
  refine ⟨L ∘ chartGraph K,⟨L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num)),?_,
    halfPlane_convex,halfPlane_fat,hy,?_⟩,e₀.symm,ev⟩
  · have e' : fderiv ℝ (L ∘ chartGraph K) y₀ = (L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp
        (fderiv ℝ (chartGraph K) y₀) := L.toContinuousLinearEquiv.comp_fderiv
    intro v w h
    rw [e'] at h
    exact inj (L.injective h)
  · rw [← Filter.map_congr ev,← e₀]
    refine le_antisymm ?_ (T.nhds hy (by linarith) (by linarith))
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have c : ContinuousWithinAt (L ∘ chartGraph K) halfPlane y₀ :=
        ((L.continuous.continuousAt).comp s.continuousAt).continuousWithinAt
      exact (c.congr_of_eventuallyEq ev e₀).tendsto
    · filter_upwards [self_mem_nhdsWithin,(flatRadius_continuous.continuousAt.eventually_const_lt
        (show 3*ρ < flatRadius y₀ by linarith)).filter_mono nhdsWithin_le_nhds,
        (flatRadius_continuous.continuousAt.eventually_lt_const
        (show flatRadius y₀ < 9/2*ρ by linarith)).filter_mono nhdsWithin_le_nhds] with y h₁ h₂ h₃
      exact (T.inverse h₁ h₂.le h₃.le).2.2

end SteklovLean.Realization.Finite.StackOuter
