module

public import SteklovLean.Realization.Finite.DoublingFullChart

@[expose] public section

/-!
# Charts on the half bridges of a doubling

The points of a half bridge inside the seams have charts, also on the unit sphere (`half_inner_chart`). Near a point
of the seam the sheet is the graph of a function which is regular across the circle `4√τ` and across the unit sphere
(`framed_height`), so the seams have charts (`half_seam_charted`). The regularity of the heights is proved in the
window of the doubling parameters (`window_half_heights`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- Near a point of the circle `4ρ` a sheet is the graph of a function that is `C⁶` across the unit sphere. -/
theorem framed_height {c ρ K : ℝ} (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (hρ : 0 < ρ)
    {f : HalfCylinder (Real.artanh c) → ℝ} {g : Plane → HalfCylinder (Real.artanh c)}
    (gl : ∀ x ∈ halfRing (3*ρ) (9/2*ρ), ∀ y ∈ halfRing (3*ρ) (9/2*ρ), dist (g x) (g y) ≤ K*dist x y)
    (hor : ∀ y ∈ halfRing (3*ρ) (9/2*ρ), horizontalCoord (framedCoord L (outerSheet c f (g y))) = y)
    {y₀ : Plane} (hy : y₀ ∈ halfPlane) (h₀ : flatRadius y₀ = 4*ρ)
    {Φ : Plane → ExteriorAmbient} (hΦ : sheetExt f (cylinderLift (g y₀) (g y₀)) Φ) :
    ∃ h : Plane → ℝ, ContDiffAt ℝ 6 h y₀ ∧ ∀ᶠ y in 𝓝[halfPlane] y₀, L (chartGraph h y) = outerSheet c f (g y) := by
  let A := halfRing (3*ρ) (9/2*ρ)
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
  have lip : ∀ y ∈ A, ‖l y - l y₀‖ ≤ K*‖y-y₀‖ := by
    intro y hyA
    have h := gl y hyA y₀ hA
    rw [dist_eq_norm y y₀] at h
    exact (cylinderLift_dist _ _).trans_le h
  have lim : Tendsto l (𝓝[A] y₀) (𝓝 (l y₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t : Tendsto (fun y : Plane => K*‖y-y₀‖) (𝓝[A] y₀) (𝓝 0) := by
      have : Tendsto (fun y : Plane => K*‖y-y₀‖) (𝓝 y₀) (𝓝 (K*‖y₀-y₀‖)) :=
        (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto y₀
      rw [sub_self,norm_zero,mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (eventually_mem_nhdsWithin.mono lip) t
  have val : ∀ᶠ y in 𝓝[A] y₀, outerSheet c f (g y) = Φ (l y) := by
    filter_upwards [lim.eventually hΦ.extends_] with y hy'
    have := hy' (g y).1.property
    rwa [show ((⟨(l y).1,(g y).1.property⟩,((l y).2 : AddCircle (2*Real.pi))) : HalfCylinder (Real.artanh c)) = g y
      from cylinderLift_coe _ _] at this
  have v0 : outerSheet c f (g y₀) = Φ (l y₀) := val.self_of_nhdsWithin hA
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
  obtain ⟨I,hI,I0,gI,PI⟩ := section_regular ud hA hP (L := K) (eventually_mem_nhdsWithin.mono lip) (by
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
  rw [this,e₁]
  exact congrArg Φ e₂.symm

variable {c τ d r r' : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- **The points of a half bridge inside the seams have charts.** -/
theorem half_inner_chart (set : doublingSetting A τ d P) (hρ : 0 < Real.sqrt τ) (hρ1 : 4*Real.sqrt τ < 1)
    {α S ε E : ℝ} (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (a : collarAtlas A τ d r) (D : HalfInputs V) (j : V)
    (hP : P (.inr j) = range (D.patch a j)) (rings : halfRings (D.chartBridge a j) τ α S ε E)
    (reg : heightsRegular (D.chartBridge a j) (Real.sqrt τ))
    {X : ExteriorAmbient} (hX : X ∈ P (.inr j)) (hr : centreRadius A (.inr j) X ≠ 4*Real.sqrt τ) :
    ∃ Φ S y, surfaceChart (doublingSurface A τ d P) Φ S y ∧ Φ y = X := by
  obtain ⟨hv,small,lo₂,lo₁,err,_⟩ := rings
  set B := D.chartBridge a j
  let ρ := Real.sqrt τ
  let L := halfFrame c (A.boundaryAngle j)
  have eP : P (.inr j) = L '' range (B.rectangle ρ) := hP.trans (D.patch_range a j)
  have nb := set.patch_nhds hX hr
  have sub : P (.inr j) ⊆ doublingSurface A τ d P := fun Y hY => .inr (mem_iUnion.mpr ⟨_,hY⟩)
  have fin {Φ : Plane → ExteriorAmbient} {T : Set Plane} {y : Plane}
      (ch : surfaceChart (range (B.rectangle ρ)) Φ T y) (e : L (Φ y) = X) :
      ∃ Φ S y, surfaceChart (doublingSurface A τ d P) Φ S y ∧ Φ y = X := by
    have mv := chart_move ch 0 L
    simp only [zero_add] at mv
    refine ⟨fun x => L (Φ x),T,y,chart_enlarge (M := P (.inr j)) ?_ sub (by rw [e]; exact nb),e⟩
    rw [eP]
    exact mv
  have hX' := hX
  rw [eP] at hX'
  obtain ⟨Y,hY,eY⟩ := hX'
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have lo0 : 0 < B.a/ε := div_pos d1 hε
  rcases patch_cases hv hρ hε hε1 hS err hY with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,y₁,y₂,rfl⟩
  · have pi4 : Real.pi/2 ≤ 4 := by linarith [Real.pi_le_four]
    obtain ⟨cat,e₁,_⟩ := err.1 x hxS ((show |x.2| ≤ Real.pi/2 from hx).trans pi4)
    have s : ContDiffAt ℝ 2 (coreChart B) x := (cat x (mem_ball_self one_pos)).1
    refine fin ⟨s,injective_of_detJet s (e₁ x (mem_ball_self one_pos)).1,halfStrip_convex,halfStrip_fat,hx,?_⟩ eY
    refine core_nhds hv hx ?_ s.continuousAt
    have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (show |x.2| ≤ Real.pi/2 from hx))
    have ch : B.a*Real.cosh x.1 ≤ B.a*Real.cosh (S+1) :=
      mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; linarith) d1.le
    have ch1 : B.a*1 ≤ B.a*Real.cosh x.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
    linarith [dev.2]
  · have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
    have y₃ : B.a*(Real.cosh 1+1) < flatRadius y := by rcases y₁ with h | h <;> linarith
    have rad : centreRadius A (.inr j) (L (collarGraph B ρ e y)) = flatRadius y := by
      change flatRadius (chartPlane (L.symm (L _))) = _
      rw [L.symm_apply_apply,(plane_collar hρ1 y₂).1]
    have y₄ : flatRadius y < 4*ρ := lt_of_le_of_ne y₂ fun h => hr (by rw [← eY]; exact rad.trans h)
    obtain ⟨Φ,s,inj,eΦ,nh,_⟩ := collar_chart hv hρ1 he' reg hy y₃ y₄
    exact fin ⟨s,inj,halfPlane_convex,halfPlane_fat,hy,nh⟩ (by rw [eΦ]; exact eY)

/-- **The seams of a half bridge have charts.** -/
theorem half_seam_charted (hc : 0 < c) (hc1 : c < 1) (hT : Real.artanh c ≤ realizationCriticalHeight d)
    (ht : 0 < τ) (hρ1 : Real.sqrt τ ≤ 1/400) (set : doublingSetting A τ d P) (sr : sheetsRegular A τ d)
    (w : wideAtlas A τ d r') (a : collarAtlas A τ d r) (D : HalfInputs V) (j : V)
    (hP : P (.inr j) = range (D.patch a j)) (hv : (D.chartBridge a j).valid (Real.sqrt τ))
    (reg : heightsRegular (D.chartBridge a j) (Real.sqrt τ)) (hsep : separateShells A τ)
    (loc : ∀ i : Fin 2, ∀ q ∈ baseAway A (Real.sqrt τ),
      centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
      q ∈ collarPatch A τ r' (A.boundaryAngle j) ∧
        0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1)
    (far : ∀ f, f ≠ .inr j → 40*Real.sqrt τ ≤ ‖centrePoint A (.inr j)-centrePoint A f‖) :
    seamChartedBy A τ d P (.inr j) halfPlane fun i y => halfFrame c (A.boundaryAngle j)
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
  refine ⟨_,T.surface set hc hc1 hρ halfPlane_convex halfPlane_fat hy h₀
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

/-- **The heights of the half bridges are regular** in the window of the doubling parameters. -/
theorem window_half_heights {G K : ℝ} (hg : 0 < G) (hK : 0 < K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ →
      (∀ q, poleSeparated A τ q → ∀ i : Fin 2,
        ∃ Φ, sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ ∧
          Function.Injective (fderiv ℝ Φ (cylinderLift q q))) →
      ∀ {r s : ℝ} (_ : wideAtlas A τ d s) (a : collarAtlas A τ d r) (D : HalfInputs V),
      D.valid a K → ∀ j : V, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j) →
      (∀ i, ContinuousOn (a.height i j) (halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      heightsRegular (D.chartBridge a j) (Real.sqrt τ) := by
  obtain ⟨ε,hε,gap⟩ := doubling_gap_regular (U := U) (V := V)
  filter_upwards [window_framed (U := U) (V := V) hg,baseAway_separated (U := U) (V := V) hg,
    waist_eventually hg (eventually_halfBridge_normal hK),
    waist_eventually_small hg (show 0 < min ε (1/8) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d fr away nor hs hd hd1 u hu τ A ha hp hw hb hsep im r s w a D hD j hgap hh
  change 0 < d at hd
  let ρ := Real.sqrt τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨s1,s2⟩ := le_min_iff.mp (hs u hu)
  change ρ ≤ _ at s1 s2
  have reg (i : Fin 2) : edgeRegular ρ (a.height i j) := by
    intro y hy
    obtain ⟨Φ,hΦ,_⟩ := im _ (away u hu A ha _ (a.source_spec i j hy).1.1.1) i
    obtain ⟨H,_,hH,_,e,_⟩ := (fr u hu A ha hw hb w a i j).regular hρ (by linarith) hy hΦ.smooth hΦ.extends_
    exact ⟨H,hH,e⟩
  obtain ⟨hχ,he,hsχ,hn,hm,W⟩ := hD
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11⟩ := W j
  have N : (D.chartBridge a j).hasNormal ρ := by
    refine nor u hu D.χ hχ he hsχ hn hm _ _ D.α (D.B j) (D.v j) (a.outerData j) p1 p2 p3 p4 p5 p6
      p7 p11 p9 p8 (fun e => hh _) ?_ (fun x hx => (hgap x hx).1.of_le (by norm_num))
      (gap d hd hd1 τ ht s1 A hp hsep j _ _ hgap) (fun e _ => reg _)
    intro y hy
    have h1 := p10 y hy
    simpa only [collarAtlas.outerData,show (-1:ℝ) < 0 by norm_num,if_true,
      show ¬ (1:ℝ) < 0 by norm_num,if_false] using h1
  exact ⟨⟨_,_,le_rfl,p5⟩,N.1⟩

end SteklovLean.Realization.Finite.StackOuter
