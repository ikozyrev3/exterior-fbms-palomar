module

public import SteklovLean.Realization.Finite.DoublingHalfChart
public import SteklovLean.Realization.Finite.EdgeNeumannCollar
public import SteklovLean.Realization.Finite.EdgeNeumannGap
public import SteklovLean.Realization.Finite.EdgeNeumannSheet
public import SteklovLean.Realization.Finite.EdgeNeumannTail

@[expose] public section

/-!
# The Neumann condition on the collars of the half bridges of a doubling

The middle graph, the gap, the tails and the sheets of a half centre satisfy the Neumann condition, hence so do the two
collars of its half bridge (`window_half_neumann`).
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

/-- The Robin condition of the two sheets of a doubling away from the boundary centres. -/
theorem sheet_robin {d τ φ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1/2)
    (A : FiniteDoublingData (realizationCriticalParameter d) U V) (i : Fin 2)
    (sep : ∀ l, ((φ : ℝ) : AddCircle (2*Real.pi)) ≠ A.boundaryAngle l) :
    let c := realizationCriticalParameter d
    let f := fun t : ℝ => doublingSheets τ d A i (cylinderPoint (Real.artanh c) (t,φ))
    HasDerivWithinAt f (c*f (Real.artanh c)) (Ici (Real.artanh c)) (Real.artanh c) := by
  intro c f
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  have crit : criticality c ≠ 0 := by
    rw [show criticality c = d from realizationCriticalParameter_criticality (by linarith)]
    exact hd.ne'
  obtain ⟨m,hm⟩ : ∃ m : ℝ, ∀ q, doublingSheets τ d A i q = m*articleNativeFiniteField A.fullPole A.boundaryAngle
      A.fullWeight A.boundaryWeight (A.background/d) q := by
    have h (q) : finiteDoublingField τ d A q = τ*articleNativeFiniteField A.fullPole A.boundaryAngle
        A.fullWeight A.boundaryWeight (A.background/d) q := by
      unfold finiteDoublingField
      rw [normalizedFiniteDoublingField_eq_nativeField]
    fin_cases i
    · refine ⟨-τ,fun q => ?_⟩
      change -finiteDoublingField τ d A q = _
      rw [h]; ring
    · exact ⟨τ,h⟩
  have rob := (articleNativeFiniteField_robin hc2 hc.2 crit A.fullPole A.boundaryAngle A.fullWeight A.boundaryWeight
    (A.background/d) sep).const_mul m
  have e (t : ℝ) (ht : Real.artanh c ≤ t) : f t = m*articleNativeFiniteField A.fullPole A.boundaryAngle A.fullWeight
      A.boundaryWeight (A.background/d) (⟨t,ht⟩,(φ : AddCircle (2*Real.pi))) := by
    change doublingSheets τ d A i _ = _
    rw [cylinderPoint_eq (y := (t,φ)) ht,hm]
  have e₀ : f (Real.artanh c) = m*articleNativeFiniteField A.fullPole A.boundaryAngle A.fullWeight
      A.boundaryWeight (A.background/d) (boundaryCylinderPoint c (φ : AddCircle (2*Real.pi))) := e _ le_rfl
  rw [e₀]
  refine (rob.congr (fun t (ht : Real.artanh c ≤ t) => ?_) ?_).congr_deriv (by ring)
  · rw [e t ht,dite_eq_left ht]
  · rw [e _ le_rfl,dite_eq_left le_rfl]

/-- **The collars of the half bridges satisfy the Neumann condition** in the window of the doubling parameters. -/
theorem window_half_neumann {G K : ℝ} (hg : 0 < G) (hK : 0 < K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ →
      (∀ q, poleSeparated A τ q → ∀ i : Fin 2,
        ∃ Φ, sheetExt (doublingSheets τ d A i) (cylinderLift q q) Φ ∧
          Function.Injective (fderiv ℝ Φ (cylinderLift q q))) →
      (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      ∀ {r s : ℝ} (_ : wideAtlas A τ d s) (a : collarAtlas A τ d r) (_ : exactHalfFrontier A τ d r) (D : HalfInputs V),
      D.valid a K → ∀ j : V, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j) →
      markedGraph (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle j)) (Real.sqrt τ)
        (Function.uncurry (D.B j)) →
      (∀ i, ContinuousOn (a.height i j) (halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      (D.chartBridge a j).valid (Real.sqrt τ) →
      ∀ (i : Fin 2) (y : ℝ), D.a j*(Real.cosh 1+1) < |y| → |y| < 4*Real.sqrt τ →
        edgeNeumann ((D.chartBridge a j).collar (Real.sqrt τ) (sheetSign i)) y := by
  obtain ⟨ε₁,hε₁,middle⟩ := markedGraph_neumann
  obtain ⟨ε₂,hε₂,gapN⟩ := gap_neumann (U := U) (V := V)
  obtain ⟨ε₃,hε₃,sheet⟩ := framed_neumann
  filter_upwards [window_framed (U := U) (V := V) hg,baseAway_separated (U := U) (V := V) hg,
    window_half_heights (U := U) (V := V) hg hK,
    waist_eventually_small hg (show 0 < min (min ε₁ ε₂) (min (ε₃/2) (1/8)) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d fr away reg hs hd hd1 u hu τ A ha hp hw hb hsep im size r s w a fro D hD j hgap mk hh hv i
  change 0 < d at hd
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt τ
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp (hs u hu)
  obtain ⟨s₁,s₁'⟩ := le_min_iff.mp s₁
  obtain ⟨s₂,s₃⟩ := le_min_iff.mp s₂
  change ρ ≤ _ at s₁ s₁' s₂ s₃
  have H := reg u hu A ha hp hw hb hsep im w a D hD j hgap hh
  have R : articleInitialErrorMatchingRadius τ = 5/2*ρ := rfl
  let P := uncurry (D.B j)
  -- the middle graph
  have nB (z : ℝ) (hz : |z| < 4*ρ) : DifferentiableAt ℝ P (0,z) ∧ fderiv ℝ P (0,z) (1,0) = 0 ∧ edgeNeumann P z := by
    obtain ⟨_,_,_,_,h⟩ := mk (0,z) (by simpa [Prod.norm_def] using hz.le)
    have n := middle d hd hd1.le (A.boundaryAngle j) hρ s₁ mk z hz
    exact ⟨h.differentiableAt (by simp),n,P,h.of_le (by simp),EventuallyEq.rfl,n⟩
  have sg := sheetSign_abs i
  have ss : sheetSign i*sheetSign i = 1 := by nlinarith [sq_abs (sheetSign i)]
  obtain ⟨_,p⟩ := H
  have fy (z : ℝ) : flatRadius (0,z) = |z| := by
    unfold flatRadius articlePregluingRadiusSq
    rw [show ((0:ℝ),z).1^2+((0:ℝ),z).2^2 = z^2 by simp,Real.sqrt_sq_eq_abs]
  -- the plateau
  have nP (z : ℝ) (z₁ : ρ < |z|) (z₂ : |z| < 4*ρ) :
      edgeNeumann (articlePregluingPlateauGraph (sheetSign i) P (gapPlane (D.v j))) z := by
    have nb := halfCollar_mem hρ (x := (0,z)) (by rwa [fy]) (by rwa [fy])
    have m : ((0,z) : Plane) ∈ halfCollar ρ := mem_of_mem_nhdsWithin (le_refl (0:ℝ)) nb
    obtain ⟨Q,sQ,eQ⟩ := (p _ sg).1 _ m
    obtain ⟨_,_,_,_,sP⟩ := mk (0,z) (by simpa [Prod.norm_def] using z₂.le)
    have sP : ContDiffAt ℝ 2 P (0,z) := sP.of_le (by simp)
    have eg : gapPlane (D.v j) =ᶠ[𝓝[halfPlane] ((0,z) : Plane)] fun x => sheetSign i*(Q x-P x) := by
      filter_upwards [eQ.filter_mono (nhdsWithin_le_iff.mpr nb)] with x hx
      have hx' : P x+sheetSign i*gapPlane (D.v j) x = Q x := hx
      linear_combination sheetSign i*hx'-gapPlane (D.v j) x*ss
    have sg' : ContDiffAt ℝ 2 (fun x => sheetSign i*(Q x-P x)) (0,z) :=
      contDiffAt_const.mul ((sQ.of_le (by norm_num)).sub sP)
    have ng := gapN d hd hd1.le A hρ s₁' hsep j mk (fun x hx => by
      obtain ⟨_,w',a₁,a₂,a₃,_,a₄⟩ := hgap x hx
      exact ⟨w',a₁,a₂,a₃,a₄⟩) z z₁ z₂ sg' eg
    have ng' : edgeNeumann (gapPlane (D.v j)) z := ⟨_,sg',eg,ng⟩
    exact (nB z z₂).2.2.add ((edgeNeumann.const (sheetSign i)).mul ng')
  -- the sheet
  have nO (z : ℝ) (z₁ : 3*ρ < |z|) (z₂ : |z| < 4*ρ) : edgeNeumann ((D.chartBridge a j).outer (sheetSign i)) z := by
    change edgeNeumann (a.outerData j (sheetSign i)) z
    rw [outerData_sign]
    have fz : physicalRadiusFlatDisplacement (0,z) = |z| := by
      refine (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (abs_nonneg z)).mp
        ((physicalRadiusFlatDisplacement_sq _).trans ?_)
      simp
    have m : ((0,z) : Plane) ∈ halfAnnulus ρ := ⟨le_refl (0:ℝ),by rw [fz]; exact z₁.le,by rw [fz]; exact z₂.le⟩
    let q := a.source i j (0,z)
    have qs := (a.source_spec i j m).1.1
    obtain ⟨Φ,hΦ,_⟩ := im q (away u hu A ha _ qs.1) i
    obtain ⟨a',fro⟩ := fro
    have h₀ : (q.1 : ℝ) = Real.artanh c := ((fro i j).2 _ m).mp rfl
    have e := cylinderLift_coe q q
    refine sheet hc2 hc.2 (fr u hu A ha hw hb w a i j) hρ (by linarith) z₁ z₂ h₀ ((size i q qs).trans_lt (by linarith)) ?_
      hΦ.smooth hΦ.extends_
    have q0 : cylinderPoint (Real.artanh c) (Real.artanh c,(cylinderLift q q).2) = q := by
      rw [cylinderPoint_eq (y := (Real.artanh c,(cylinderLift q q).2)) (le_refl (Real.artanh c))]
      exact Prod.ext (Subtype.ext h₀.symm) (by have h := congrArg Prod.snd e; exact h)
    have rob := sheet_robin (τ := τ) (φ := (cylinderLift q q).2) hd hd1.le A i (fun l hl => by
      have h₁ : a.source i j (0,z) = boundaryCylinderPoint c (A.boundaryAngle l) := by
        refine e.symm.trans ?_
        exact Prod.ext (Subtype.ext h₀) hl
      have h₂ := qs.1 (.inr l)
      rw [h₁] at h₂
      have h₃ : centreDistance (seamPole A (.inr l)) (boundaryCylinderPoint c (A.boundaryAngle l)) = 0 := dist_self _
      rw [h₃] at h₂
      linarith)
    dsimp only at rob
    rw [q0] at rob
    exact rob
  have nT (z : ℝ) (z₁ : (D.chartBridge a j).a*(Real.cosh 1+1) < |z|) (z₂ : |z| ≤ 2*ρ) :=
    tail_neumann hv sg (r := 5/2*ρ) (α := D.α) le_rfl (hD.2.2.2.2.2 j).2.2.2.2.1
      (fun y hy => (nB y (by linarith)).1) (fun y hy => (nB y (by linarith)).2.1) z₁ z₂
  intro y y₁ y₂
  exact collar_neumann hv sg (reg u hu A ha hp hw hb hsep im w a D hD j hgap hh) nT nP nO y₁ y₂

end SteklovLean.Realization.Finite.StackOuter
