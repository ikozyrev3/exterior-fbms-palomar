module

public import Mathlib
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.DoublingHalfChart

@[expose] public section

/-!
# Charts of class `C³` at the seams

At the seams the constructed surfaces have charts of class `C³`: `full_seam_smooth` and `half_seam_smooth` for the doublings,
`seam_smooth` for the stackings. The constructions are those of `full_seam_charted`, `half_seam_charted` and `seamData.chart` of the
finite part, whose statements record two derivatives only; here the third derivative is kept, which a graph of class `C²` over the
surface needs.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
  SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeScale.StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "proj" => articlePregluingVerticalGraphProjection

section doubling
variable {U V : Type} [Fintype U] [Fintype V]

/-- `seamChartedBy` with charts of class `C³`. -/
def seamSmoothBy {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient) (e : U ⊕ V)
    (dom : Set Plane) (F : Fin 2 → Plane → ExteriorAmbient) : Prop :=
  ∀ i : Fin 2, ∃ κ g, seamChart A τ d P e i dom κ g (F i) ∧ ∀ y ∈ dom, flatRadius y = 4*Real.sqrt τ →
    ∃ Ψ, ContDiffAt ℝ 3 Ψ y ∧ surfaceChart (doublingSurface A τ d P) Ψ dom y ∧ Ψ y = F i y ∧
      ∀ᶠ z in 𝓝[dom] y, flatRadius z ≤ 4*Real.sqrt τ → F i z = Ψ z

/-- **The seams of a full bridge.** -/
theorem full_seam_smooth : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {c τ d : ℝ} {A : FiniteDoublingData c U V}
    {P : U ⊕ V → Set ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1), 1/4 ≤ neckScale c →
    Real.artanh c ≤ realizationCriticalHeight d → 0 < τ → Real.sqrt τ ≤ ε₀ → doublingSetting A τ d P →
    separateShells A τ → sheetsRegular A τ d →
    ∀ (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ) (α : ℝ),
    (∀ i, fullSheetBounds (A.fullPole k).val (Real.sqrt τ) (doublingSheets τ d A i)) →
    P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ) →
    (fullModel h hc hc1 k B gap χ).valid (Real.sqrt τ) → fullHeights h hc hc1 k B gap α →
    (∀ f, f ≠ .inl k → 40*Real.sqrt τ ≤ ‖centrePoint A (.inl k)-centrePoint A f‖) →
    seamSmoothBy A τ d P (.inl k) univ fun i y => centrePoint A (.inl k)+fullAxesAt A hc hc1 k
      (flatGraph ((fullModel h hc hc1 k B gap χ).f (sheetSign i)) y) := by
  obtain ⟨ε₁,hε₁,seam⟩ := full_seam (U := U) (V := V)
  obtain ⟨ε₂,hε₂,ori⟩ := sheetProjection_orientation
  refine ⟨min ε₁ ε₂,by positivity,?_⟩
  intro c τ d A P hc hc1 hn hT ht hs set hsep sr h k B gap χ α bd eP hv reg far i
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp hs
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let ρ := Real.sqrt τ
  let p := (A.fullPole k).val
  let Q := fullPlace hc hc1 p
  let E := outerSheet c (doublingSheets τ d A i)
  let T := fullModel h hc hc1 k B gap χ
  obtain ⟨g,W,_⟩ := seam hc hc1 hn hT ht s₁ set hsep h i k B gap χ (bd i) eP hv far
  refine ⟨_,g,W,?_⟩
  intro y₀ _ h₀
  have m₀ : y₀ ∈ domRing univ (4*ρ) (9/2*ρ) := ⟨mem_univ _,h₀.ge,by linarith⟩
  have an : y₀ ∈ fullAnnulus ρ := (mem_fullAnnulus hρ).mpr ⟨by linarith,h₀.le⟩
  obtain ⟨g₁,G,maps⟩ := h.sheetGraph hc hc1 i k
  have eo : T.f (sheetSign i) y₀ = h.graph hc hc1 i k y₀ := by
    change articlePregluingThreeStageInterpolation ρ _ _ (h.outer hc hc1 k (sheetSign i)) y₀ = _
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (le_radiusSq (by positivity) (by linarith)),
      articlePregluingOuterInterpolation_eq_outer hρ _ _ _ (le_radiusSq (by positivity) h₀.ge),full_outer_sign]
  have same : g₁ y₀ = g y₀ := by
    have e₁ : E (g₁ y₀) = E (g y₀) := by
      rw [show E (g₁ y₀) = Q (flatGraph (h.graph hc hc1 i k) y₀) from (G.graph y₀ an).symm,
        show E (g y₀) = Q (flatGraph (T.f (sheetSign i)) y₀) from (W.rim y₀ (mem_univ _) h₀).symm]
      unfold flatGraph articlePregluingVerticalGraphPoint
      rw [eo]
    exact congrArg Subtype.val ((sheet_closedEmbedding set.family i).injective
      (a₁ := ⟨g₁ y₀,maps h₀⟩) (a₂ := ⟨g y₀,W.mem y₀ m₀⟩) e₁)
  obtain ⟨Φ,hΦ,_⟩ := sr i _ (W.mem y₀ m₀)
  rw [← same] at hΦ
  obtain ⟨hP,det⟩ := ori hc hc1 hn hρ s₂ p _ (bd i) (g₁ y₀) (G.maps an) (by rw [G.plane an]; exact an) Φ hΦ
  obtain ⟨O,I,hO,hI,eO,I0,eI,_⟩ := G.regular an hΦ hP det
  obtain ⟨J,_,_,left,_⟩ := planeDet_inverse hP det.ne'
  -- outside the circle the sheet is the graph of `O`
  have out : ∀ᶠ y in 𝓝 y₀, 4*ρ ≤ flatRadius y → flatRadius y ≤ 9/2*ρ → E (g y) = Q (flatGraph O y) := by
    have lim : Tendsto (fun y => cylinderLift (g₁ y₀) (g y)) (𝓝[domRing univ (4*ρ) (9/2*ρ)] y₀)
        (𝓝 (cylinderLift (g₁ y₀) (g₁ y₀))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [cylinderLift_dist]
      rw [same]
      exact tendsto_iff_dist_tendsto_zero.mp (W.cont y₀ m₀)
    have limI : Tendsto I (𝓝 y₀) (𝓝 (cylinderLift (g₁ y₀) (g₁ y₀))) := by
      have := hI.continuousAt.tendsto
      rwa [I0] at this
    have a₁ := eventually_nhdsWithin_iff.mp (lim.eventually (hΦ.extends_.and left))
    filter_upwards [a₁,limI.eventually left,eI] with y y₁ y₂ y₃ r₁ r₂
    have m : y ∈ domRing univ (4*ρ) (9/2*ρ) := ⟨mem_univ _,r₁,r₂⟩
    obtain ⟨z₁,z₂⟩ := y₁ m
    have z₃ : E (g y) = Φ (cylinderLift (g₁ y₀) (g y)) := by
      have := z₁ (g y).1.property
      rwa [show ((⟨(cylinderLift (g₁ y₀) (g y)).1,(g y).1.property⟩,
        ((cylinderLift (g₁ y₀) (g y)).2 : AddCircle (2*Real.pi))) : HalfCylinder (Real.artanh c)) = g y
        from cylinderLift_coe _ _] at this
    have z₄ : sheetProjection hc hc1 p Φ (cylinderLift (g₁ y₀) (g y)) = y := by
      change proj (Q.symm (Φ _)) = y
      rw [← z₃]
      exact W.coord y m
    have z₅ : sheetProjection hc hc1 p Φ (I y) = y := by
      change proj (Q.symm (Φ (I y))) = y
      rw [← y₃]
      change proj (Q.symm (Q _)) = y
      rw [Q.symm_apply_apply]
      exact proj_graph _ _
    rw [z₄] at z₂
    rw [z₅] at y₂
    rw [z₃,← z₂,y₂]
    exact y₃.symm
  obtain ⟨H,hH,eH⟩ := (reg.2 i).1 y₀ an
  let K := articlePregluingOuterInterpolation ρ H O
  have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight (3*ρ) (4*ρ)) y₀ :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  have hK : ContDiffAt ℝ 6 K y₀ := (hw.mul hH).add ((contDiffAt_const.sub hw).mul hO)
  have cg {f f' : Plane → ℝ} {y : Plane} (e : f y = f' y) : flatGraph f y = flatGraph f' y := by
    unfold flatGraph articlePregluingVerticalGraphPoint; rw [e]
  obtain ⟨s,inj⟩ := flatGraph_regular hK
  let L := fullAxesAt A hc hc1 k
  have s' : ContDiffAt ℝ 2 (fun y => centrePoint A (.inl k)+L (flatGraph K y)) y₀ :=
    contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num)))
  have inj' : Injective (fderiv ℝ (fun y => centrePoint A (.inl k)+L (flatGraph K y)) y₀) := by
    have e : fderiv ℝ (fun y => centrePoint A (.inl k)+L (flatGraph K y)) y₀ =
        (L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp (fderiv ℝ (flatGraph K) y₀) := by
      rw [fderiv_const_add]
      exact L.toContinuousLinearEquiv.comp_fderiv
    intro v w q
    rw [e] at q
    exact inj (L.injective q)
  have s₃ : ContDiffAt ℝ 3 (fun y => centrePoint A (.inl k)+L (flatGraph K y)) y₀ :=
    contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num)))
  refine ⟨_,s₃,W.surface set hc hc1 hρ convex_univ (by rw [interior_univ]; exact univ_nonempty) (mem_univ _) h₀ s' inj'
    ?_ ?_⟩
  · rw [nhdsWithin_univ]
    filter_upwards [eventually_nhdsWithin_iff.mp eO,eventually_nhdsWithin_iff.mp eH,
      flatRadius_continuous.continuousAt.eventually_const_lt (show 3*ρ < flatRadius y₀ by linarith)]
      with y y₁ y₂ y₃ y₄
    have m : y ∈ fullAnnulus ρ := (mem_fullAnnulus hρ).mpr ⟨by linarith,y₄⟩
    refine congrArg (fun X => centrePoint A (.inl k)+L X) (cg ?_)
    change articlePregluingThreeStageInterpolation ρ _ (articlePregluingPlateauGraph (sheetSign i) B gap)
      (h.outer hc hc1 k (sheetSign i)) y = _
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (le_radiusSq (by positivity) (by linarith)),
      full_outer_sign]
    simp only [K,articlePregluingOuterInterpolation,articlePregluingGraphBlend,y₁ m,y₂ m]
    rfl
  · rw [nhdsWithin_univ]
    filter_upwards [out] with y y₁ y₂ y₃
    refine (y₁ y₂ y₃).trans (congrArg (fun X => centrePoint A (.inl k)+L X) (cg ?_))
    exact (articlePregluingOuterInterpolation_eq_outer hρ _ _ _ (le_radiusSq (by positivity) y₂)).symm

variable {c τ d r r' : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- **The seams of a half bridge of a doubling.** -/
theorem half_seam_smooth (hc : 0 < c) (hc1 : c < 1) (hT : Real.artanh c ≤ realizationCriticalHeight d)
    (ht : 0 < τ) (hρ1 : Real.sqrt τ ≤ 1/400) (set : doublingSetting A τ d P) (sr : sheetsRegular A τ d)
    (w : wideAtlas A τ d r') (a : collarAtlas A τ d r) (D : HalfInputs V) (j : V)
    (hP : P (.inr j) = range (D.patch a j)) (hv : (D.chartBridge a j).valid (Real.sqrt τ))
    (reg : heightsRegular (D.chartBridge a j) (Real.sqrt τ)) (hsep : separateShells A τ)
    (loc : ∀ i : Fin 2, ∀ q ∈ baseAway A (Real.sqrt τ),
      centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
      q ∈ collarPatch A τ r' (A.boundaryAngle j) ∧
        0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1)
    (far : ∀ f, f ≠ .inr j → 40*Real.sqrt τ ≤ ‖centrePoint A (.inr j)-centrePoint A f‖) :
    seamSmoothBy A τ d P (.inr j) halfPlane fun i y => halfFrame c (A.boundaryAngle j)
      (collarGraph (D.chartBridge a j) (Real.sqrt τ) (sheetSign i) y) := by
  intro i
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let ρ := Real.sqrt τ
  let L := halfFrame c (A.boundaryAngle j)
  let B := D.chartBridge a j
  let E := outerSheet c (doublingSheets τ d A i)
  have T := half_seam hc hc1 hT ht hρ1 set w a D i j hP hv hsep (loc i) far
  refine ⟨_,_,T,?_⟩
  intro y₀ hy h₀
  have m₀ : y₀ ∈ domRing halfPlane (4*ρ) (9/2*ρ) := ⟨hy,h₀.ge,by linarith⟩
  obtain ⟨Φ,hΦ,_⟩ := sr i _ (T.mem y₀ m₀)
  obtain ⟨h,hh,eh⟩ := framed_height (K := 8) L hρ (g := w.source i j)
    (fun x hx y hy => (w.source_lipschitz i j).dist_le_mul x (ring_wide hρ hx) y (ring_wide hρ hy))
    (fun y hy => (w.source_spec i j (ring_wide hρ hy)).2.2.2) hy h₀ hΦ
  have first {y : Plane} (h : flatRadius y ≤ 9/2*ρ) : y.1 < 1 := by
    have : y.1 ≤ flatRadius y := (le_abs_self _).trans (Real.abs_le_sqrt (by
      unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
    change ρ ≤ _ at hρ1
    linarith
  have near : ∀ᶠ y in 𝓝[halfPlane] y₀, y ∈ halfRing (3*ρ) (9/2*ρ) := by
    filter_upwards [self_mem_nhdsWithin,(flatRadius_continuous.continuousAt.eventually_const_lt
      (show 3*ρ < flatRadius y₀ by linarith)).filter_mono nhdsWithin_le_nhds,
      (flatRadius_continuous.continuousAt.eventually_lt_const
      (show flatRadius y₀ < 9/2*ρ by linarith)).filter_mono nhdsWithin_le_nhds] with y h₁ h₂ h₃
    exact ⟨h₁,h₂.le,h₃.le⟩
  have out : ∀ᶠ y in 𝓝[halfPlane] y₀, flatRadius y ≤ 4*ρ → B.outer (sheetSign i) y = h y := by
    filter_upwards [eh,near] with y ey hn h₄
    have ha : y ∈ halfAnnulus ρ := ⟨hn.1,hn.2.1,h₄⟩
    change a.outerData j (sheetSign i) y = h y
    rw [outerData_sign]
    refine chartGraph_inj (first hn.2.2) (L.injective ?_)
    rw [ey,w.agree i j a ha]
    refine (congrArg L (a.graph_eq i j ht ha)).trans ?_
    exact L.apply_symm_apply _
  obtain ⟨Q,hQ,eQ⟩ := (reg.2 _ (sheetSign_abs i)).1 y₀
    ⟨hy,le_radiusSq hρ.le (by linarith),radiusSq_le h₀.le⟩
  let K := articlePregluingOuterInterpolation ρ Q h
  have hw : ContDiffAt ℝ 6 (articlePregluingRadialWeight (3*ρ) (4*ρ)) y₀ :=
    articlePregluingRadialWeight_contDiff.contDiffAt.of_le (by simp)
  have hK : ContDiffAt ℝ 6 K y₀ := (hw.mul hQ).add ((contDiffAt_const.sub hw).mul hh)
  have cg {f f' : Plane → ℝ} {y : Plane} (e : f y = f' y) : chartGraph f y = chartGraph f' y := by
    unfold chartGraph articlePregluingVerticalGraphPoint; rw [e]
  obtain ⟨s,inj⟩ := graph_chart_regular hK (first (by linarith))
  have inj' : Injective (fderiv ℝ (L ∘ chartGraph K) y₀) := by
    have e : fderiv ℝ (L ∘ chartGraph K) y₀ = (L.toContinuousLinearEquiv : ExteriorAmbient →L[ℝ] ExteriorAmbient).comp
        (fderiv ℝ (chartGraph K) y₀) := L.toContinuousLinearEquiv.comp_fderiv
    intro v w q
    rw [e] at q
    exact inj (L.injective q)
  have s₃ : ContDiffAt ℝ 3 (L ∘ chartGraph K) y₀ :=
    L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num))
  refine ⟨_,s₃,T.surface set hc hc1 hρ halfPlane_convex halfPlane_fat hy h₀
    (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num))) inj' ?_ ?_⟩
  · filter_upwards [out,near,(eventually_nhdsWithin_iff.mp eQ).filter_mono nhdsWithin_le_nhds] with y y₁ hn y₂ y₃
    refine congrArg L (cg ?_)
    have p₁ := y₂ ⟨hn.1,le_radiusSq hρ.le (by linarith [hn.2.1]),radiusSq_le y₃⟩
    have p₂ := y₁ y₃
    change articlePregluingThreeStageInterpolation ρ _ (articlePregluingPlateauGraph (sheetSign i) (uncurry B.B) B.gap)
      (B.outer (sheetSign i)) y = _
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _
      (le_radiusSq (by positivity) (by linarith [hn.2.1]))]
    change _*articlePregluingPlateauGraph (sheetSign i) (uncurry B.B) B.gap y+_*B.outer (sheetSign i) y = _
    rw [p₁,p₂]
    rfl
  · filter_upwards [eh] with y y₁ y₂ _
    refine y₁.symm.trans (congrArg L (cg ?_))
    exact (articlePregluingOuterInterpolation_eq_outer hρ _ _ _ (le_radiusSq (by positivity) y₂)).symm

end doubling

section stacking
variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ e : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
  {j : stackMarks ell N k} {g : Plane → stackCylinder}

/-- **The seams of a stacking.** -/
theorem seam_smooth (T : seamData a o p ell ρ ζ e u D k j g)
    (reg : heightsRegular (D j.1.val.val j.2) ρ) {y₀ : Plane} (hy : y₀ ∈ halfPlane) (h₀ : flatRadius y₀ = 4*ρ)
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ, sheetExt (u k) (cylinderLift x x) Φ) :
    ∃ Ψ : Plane → ExteriorAmbient, ContDiffAt ℝ 3 Ψ y₀ ∧ surfaceChart (stackSurface a o p ell ρ u D) Ψ halfPlane y₀ ∧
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
  refine ⟨L ∘ chartGraph K,L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num)),⟨L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀ (s.of_le (by norm_num)),?_,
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

end stacking

end SteklovLean.Realization.Flux
