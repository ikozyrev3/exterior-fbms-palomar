module

public import SteklovLean.Realization.Finite.DoublingCollarPoints
public import SteklovLean.Realization.Finite.DoublingSeamSource
public import SteklovLean.Realization.Finite.DoublingSeamValues

@[expose] public section

/-!
# The seams of the half bridges of a doubling: all points

`doubling_half_seam` bounds the source at the points of the collar with `7/2 ρ ≤ |x| ≤ 4ρ` and at the points of the
sheets with horizontal radius at most `41/10 ρ` near a boundary centre.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- The lift of a point of the cylinder near the angle `θ`. -/
def angleLift {c : ℝ} (θ : Real.Angle) (q : HalfCylinder (Real.artanh c)) : Plane :=
  ((q.1 : ℝ),θ.toReal+(collarLift θ q).2)

theorem angleLift_point {c : ℝ} (θ : Real.Angle) (q : HalfCylinder (Real.artanh c)) :
    cylinderPoint (Real.artanh c) (angleLift θ q) = q := by
  rw [cylinderPoint_eq (show angleLift θ q ∈ upperHalf (Real.artanh c) from q.1.2)]
  refine Prod.ext rfl ?_
  change ((θ.toReal+Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ)) : ℝ) : Real.Angle) = q.2
  rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  exact add_sub_cancel (G := AddCircle (2*Real.pi)) _ _

theorem angleLift_dist {c : ℝ} (θ : Real.Angle) {q q' : HalfCylinder (Real.artanh c)}
    (hq : |(collarLift θ q).2| < 1) (hq' : |(collarLift θ q').2| < 1) :
    dist (angleLift θ q) (angleLift θ q') ≤ collarMetric q q' := by
  let x := Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))
  let y := Real.Angle.toReal (q'.2-(show AddCircle (2*Real.pi) from θ))
  have hx : |x| < 1 := hq
  have hy : |y| < 1 := hq'
  have he : ((y-x : ℝ) : Real.Angle) = q'.2-q.2 := by
    rw [Real.Angle.coe_sub,show (x : Real.Angle) = q.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,
      show (y : Real.Angle) = q'.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,sub_sub_sub_cancel_right]
  have ht : Real.Angle.toReal (q'.2-q.2) = y-x := by
    rw [← he,Real.Angle.toReal_coe_eq_self_iff]
    constructor <;> linarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2,(abs_lt.mp hy).1,(abs_lt.mp hy).2,Real.pi_gt_three]
  unfold collarMetric
  rw [ht,dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |(q'.1 : ℝ)-q.1| |(θ.toReal+y)-(θ.toReal+x)| ≤ _
  rw [add_sub_add_left_eq_sub]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem doubling_half_seam {δ α L : ℝ} (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) (hL : 0 ≤ L) :
    ∃ κ₀ C ε : ℝ, 0 < κ₀ ∧ 0 < C ∧ 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M E r r' : ℝ} {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ}
        {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ ε → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M →
      Real.sqrt τ*M ≤ ε*d^10 → doublingSetting A τ d P → doublingScale A τ d δ P s R →
      (∀ e f, e ≠ f → 4*δ < ‖centrePoint A e-centrePoint A f‖) → separateShells A τ →
      ∀ (w : wideAtlas A τ d r') (a : collarAtlas A τ d r) (D : HalfInputs V) (i : Fin 2) (j : V),
      (∀ q ∈ baseAway A (Real.sqrt τ),
        centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
        q ∈ collarPatch A τ r' (A.boundaryAngle j) ∧
          0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1) →
      P (.inr j) = range (D.patch a j) → halfBridgeScale D a j (s (.inr j)) →
      (D.chartBridge a j).valid (Real.sqrt τ) →
      (∃ f : ℂ → ℝ, ContDiffOn ℝ ∞ f (BridgeTail.ringP true (Real.sqrt τ)) ∧
        BridgeTail.RingBound true α (Real.sqrt τ) E (fun x => Real.sqrt τ^2*BridgeTail.graphCurv true f x) ∧
        ∀ y, planeC y ∈ BridgeTail.ringP true (Real.sqrt τ) → 2*Real.sqrt τ ≤ flatRadius y →
          (D.chartBridge a j).collar (Real.sqrt τ) (sheetSign i) y = f (planeC y)) →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      (∀ x ∈ halfPlane, 7/2*Real.sqrt τ ≤ flatRadius x → flatRadius x ≤ 4*Real.sqrt τ →
        let X := halfFrame c (A.boundaryAngle j) (collarGraph (D.chartBridge a j) (Real.sqrt τ) (sheetSign i) x)
        sourceBoundAt (doublingSurface A τ d P) (R X) α κ₀ (C*(E+d⁻¹^20*(τ^2*M^3)))
          (fun X => Ω X*(R X^2*H X)) X) ∧
      ∀ q ∈ verticalSheets A τ d i, centreDistance (seamPole A (.inr j)) q < 16*Real.sqrt τ →
        let X := outerSheet c (doublingSheets τ d A i) q
        centreRadius A (.inr j) X ≤ 41/10*Real.sqrt τ →
        sourceBoundAt (doublingSurface A τ d P) (R X) α κ₀ (C*(E+d⁻¹^20*(τ^2*M^3)))
          (fun X => Ω X*(R X^2*H X)) X := by
  obtain ⟨C₁,ε₁,hC₁,hε₁,vals⟩ := doubling_ring_values (U := U) (V := V) (N := 16) hδ ha ha1 hL (by norm_num)
  obtain ⟨K,hK,lip⟩ := halfCoord_lipschitz (U := U) (V := V)
  obtain ⟨C₂,κ₀,hC₂,hκ,main⟩ := seamChart.source (U := U) (V := V) (m := 1/(K+1)) (b := max 2 C₁) ha ha1
    (by positivity) ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  refine ⟨κ₀,C₁+C₂*(1+C₁),min ε₁ (min (δ/1000) (1/100000)),hκ,by positivity,by positivity,?_⟩
  filter_upwards [vals,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d vals hd hd1
  change 0 < d at hd
  intro c A src hm τ M E r r' P s R ht hε hM hCM hsm set hR sep hsep w a D i j loc hP hs hv rings ν H hν hH
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have e₁ : Real.sqrt τ ≤ δ/1000 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₂ : Real.sqrt τ ≤ 1/100000 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT : Real.artanh c ≤ realizationCriticalHeight d := by
    rw [realizationCriticalHeight]
    linarith [Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  let θ := A.boundaryAngle j
  let B := D.chartBridge a j
  let Lf := halfFrame c θ
  let g := w.source i j
  let F : Plane → ExteriorAmbient := fun y => Lf (collarGraph B (Real.sqrt τ) (sheetSign i) y)
  have T : seamChart A τ d P (.inr j) i halfPlane (halfCoord A j) g F :=
    half_seam hc.1 hc.2 hT ht (by linarith) set w a D i j hP hv hsep loc fun f hf =>
      (by linarith [sep (.inr j) f (Ne.symm hf)])
  let ring := domRing halfPlane (4*Real.sqrt τ) (9/2*Real.sqrt τ)
  let O := openRing (4*Real.sqrt τ) (9/2*Real.sqrt τ)
  have h4 : 0 < 4*Real.sqrt τ := by positivity
  obtain ⟨pre,clo⟩ := ring_ray h4 (by linarith : 4*Real.sqrt τ < 9/2*Real.sqrt τ)
  have wide (y : Plane) (hy : y ∈ ring) : y ∈ wideHalfAnnulus (Real.sqrt τ) := seamRing_wide hρ hy
  have small (y : Plane) (hy : y ∈ ring) : ‖collarLift θ (g y)‖ ≤ 1/2 := by
    have := (w.source_spec i j (wide y hy)).2.1
    exact this.trans (by linarith)
  have small₂ (y : Plane) (hy : y ∈ ring) : |(collarLift θ (g y)).2| < 1 :=
    ((norm_snd_le (collarLift θ (g y))).trans (small y hy)).trans_lt (by norm_num)
  have mr (y : Plane) (hy : y ∈ ring) : annulusRadius c (g y).1 ≤ 2 := by
    have h := radius_near (c := c) (t := Real.artanh c) (s := ((g y).1 : ℝ)) (r := 1/2) hc.1 hc.2 (by norm_num)
      ((norm_fst_le (collarLift θ (g y))).trans (small y hy))
    rw [annulusRadius_boundary hc.1 hc.2] at h
    linarith [hc.2]
  have ld (y : Plane) (hy : y ∈ ring) (z : Plane) (hz : z ∈ ring) :
      dist (angleLift θ (g y)) (angleLift θ (g z)) ≤ 8*dist y z := by
    refine (angleLift_dist θ (small₂ y hy) (small₂ z hz)).trans ?_
    have h := w.1 i θ _ (w.source_spec i j (wide y hy)).1 _ (w.source_spec i j (wide z hz)).1
    have ey : collarCoord c θ (outerSheet c (doublingSheets τ d A i) (g y)) = y := (w.source_spec i j (wide y hy)).2.2.2
    have ez : collarCoord c θ (outerSheet c (doublingSheets τ d A i) (g z)) = z := (w.source_spec i j (wide z hz)).2.2.2
    change collarMetric (g y) (g z)/8 ≤ ‖collarCoord c θ (outerSheet c (doublingSheets τ d A i) (g z))-
      collarCoord c θ (outerSheet c (doublingSheets τ d A i) (g y))‖ at h
    rw [ey,ez,← dist_eq_norm,dist_comm] at h
    linarith
  have W : 0 ≤ d⁻¹^20*(τ^2*M^3) := by
    have : 0 < M := by linarith
    positivity
  obtain ⟨f,sf,bf,ef⟩ := rings
  have E0 : 0 ≤ E := by
    have e : flatRadius (2*Real.sqrt τ,0) = 2*Real.sqrt τ := by
      unfold flatRadius articlePregluingRadiusSq
      rw [show (2*Real.sqrt τ)^2+(0:ℝ)^2 = (2*Real.sqrt τ)^2 by ring,Real.sqrt_sq (by positivity)]
    exact (abs_nonneg _).trans (bf (planeC (2*Real.sqrt τ,0)) ⟨by rw [planeC_norm,e]; linarith,
      by rw [planeC_norm,e]; linarith,fun _ => by rw [planeC_apply]; change 0 < 2*Real.sqrt τ; positivity⟩).1
  have Cle : C₁*(d⁻¹+|Real.log τ|) ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hCM
    have : 0 ≤ C₂*(1+C₁) := by positivity
    linarith
  have sheet := vals A src hm ht (hε.trans (min_le_left _ _)) hM Cle
    (hsm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) set hR sep T
    (l := fun y => angleLift θ (g y)) (O := O) (fun y hy => ⟨(g y).1.2,angleLift_point θ (g y)⟩)
    (LipschitzOnWith.of_dist_le_mul (K := 8) fun y hy z hz => ld y hy z hz).continuousOn
    (fun y hy z hz => by
      have := mul_le_mul (mr y hy) (ld y hy z hz) dist_nonneg (by norm_num)
      linarith) pre (fun y hy => ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩) (fun y hy => hy.2.1) clo hν hH
  -- the side of the bridge
  have a4 : B.a*(Real.cosh 1+1) ≤ Real.sqrt τ := hv.2.1.2.2.2
  have hs' := sheetSign_abs i
  obtain ⟨cont,mem,nr,_⟩ := collar_graph hv (by linarith) hs'
  have tail (y : Plane) (hy : y ∈ halfRing (3*Real.sqrt τ) (4*Real.sqrt τ)) : y ∈ tailPlane B.a (Real.sqrt τ) :=
    ⟨hy.1,by linarith [hy.2.1],hy.2.2⟩
  have col := ring_values hν hH Lf (h := B.collar (Real.sqrt τ) (sheetSign i)) (f := f) (R := Real.sqrt τ) (E := E)
    (α := α) (r₁ := 3*Real.sqrt τ) (r₂ := 4*Real.sqrt τ) ha hρ (by linarith) (by linarith) le_rfl (by linarith) sf bf
    (fun z hz => ef z ⟨by rw [planeC_norm]; linarith [hz.2.1],by rw [planeC_norm]; exact hz.2.2,
      fun _ => by rw [planeC_apply]; exact hz.1⟩ (by linarith [hz.2.1]))
    T.inner_cont (fun y hy => .inr (mem_iUnion.mpr ⟨.inr j,T.inner_mem y hy⟩))
    (fun y hy => by
      have hy' : y ∈ domRing halfPlane (3*Real.sqrt τ) (4*Real.sqrt τ) := ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
      have e₀ : 𝓝[halfPlane] y = 𝓝 y := nhdsWithin_eq_nhds.mpr (mem_of_superset
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hy.1) fun z (hz : (0:ℝ) < z.1) => (show (0:ℝ) ≤ z.1 from hz.le))
      have nb := set.patch_nhds (e := .inr j) (T.inner_mem y hy') (by
        rw [← T.radius,T.inner_coord y hy']; exact hy.2.2.ne)
      have eP : P (.inr j) = Lf '' range (B.rectangle (Real.sqrt τ)) := hP.trans (D.patch_range a j)
      have sP : P (.inr j) ⊆ doublingSurface A τ d P := fun X hX => .inr (mem_iUnion.mpr ⟨_,hX⟩)
      have e₂ : 𝓝[doublingSurface A τ d P] (F y) = 𝓝[Lf '' range (B.rectangle (Real.sqrt τ))] (F y) := by
        rw [← eP]
        exact le_antisymm (nhdsWithin_le_iff.mpr nb) (nhdsWithin_mono _ sP)
      have n₁ := nr y hy.1.le (by linarith [hy.2.1]) hy.2.2
      rw [e₀] at n₁
      change map (Lf ∘ collarGraph B (Real.sqrt τ) (sheetSign i)) (𝓝 y) = 𝓝[doublingSurface A τ d P] (F y)
      rw [e₂,← map_map,n₁]
      exact Lf.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _)
  -- the scale
  have near (y : Plane) (hy : y ∈ domRing halfPlane (3*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      ‖seamGlue A τ d i g F y-centrePoint A (.inr j)‖ ≤ 1/4 := by
    rcases le_total (flatRadius y) (4*Real.sqrt τ) with h | h
    · rw [seamGlue_inner h]
      refine (halfFrame_height hc.1 hc.2 θ (F y)).2.symm.le.trans ?_
      change ‖Lf.symm (Lf _)-_‖ ≤ _
      rw [Lf.symm_apply_apply]
      obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := id hv
      have side : sheetSign i = 1 ∨ sheetSign i = -1 := by
        unfold sheetSign
        split
        · exact .inr rfl
        · exact .inl rfl
      exact (half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 hρ (by linarith) hb
        (collar_patch hv side (tail y ⟨hy.1,hy.2.1,h⟩))).trans (by linarith)
    · have hy' : y ∈ ring := ⟨hy.1,h,hy.2.2⟩
      rw [T.sheet hy']
      have h₁ := (abs_le.mp (set.distance i (T.mem y hy').1
        (by linarith [(w.source_spec i j (wide y hy')).1.1.2]) (.inr j))).2
      have h₂ := T.close y hy'
      linarith
  have rad (y : Plane) (hy : y ∈ domRing halfPlane (3*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      R (seamGlue A τ d i g F y) = flatRadius y := by
    rcases le_total (flatRadius y) (4*Real.sqrt τ) with h | h
    · have side : sheetSign i = 1 ∨ sheetSign i = -1 := by
        unfold sheetSign
        split
        · exact .inr rfl
        · exact .inl rfl
      rw [seamGlue_inner h,hR.2.1 _ _ (T.inner_mem y ⟨hy.1,hy.2.1,h⟩),
        halfBridgeScale_collar hs hv side (tail y ⟨hy.1,hy.2.1,h⟩)]
      refine halfTailScale_outer hρ ?_
      have h0 : 0 ≤ articlePregluingRadiusSq y := by unfold articlePregluingRadiusSq; positivity
      rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (by positivity) (by change 2*Real.sqrt τ ≤ flatRadius y; linarith [hy.2.1]) 2
    · have hy' : y ∈ ring := ⟨hy.1,h,hy.2.2⟩
      have h₁ := (abs_le.mp (set.distance i (T.mem y hy').1
        (by linarith [(w.source_spec i j (wide y hy')).1.1.2]) (.inr j))).2
      have h₂ := T.close y hy'
      rw [T.sheet hy',((hR.2.2 i (g y) (T.mem y hy')).1 (.inr j) (by linarith)).1,← T.radius,T.coord y hy']
  let E' := (1+C₁)*(E+d⁻¹^20*(τ^2*M^3))
  have p₁ : 0 ≤ C₁*E := by positivity
  have p₂ : 0 ≤ C₁*(d⁻¹^20*(τ^2*M^3)) := by positivity
  have le₁ : E ≤ E' := by unfold E'; linarith
  have le₂ : C₁*d⁻¹^20*(τ^2*M^3) ≤ E' := by unfold E'; linarith
  have E0' : 0 ≤ E' := E0.trans le₁
  have res := main (E := E') (H := H) (R := R) hc.1 hc.2 ht (by linarith) E0' set halfPlane_convex T
    (fun y hy z hz => by
      have h := lip A j hc.1 hc.2 (near y hy) (near z hz)
      rw [(T.inverse hy).1,(T.inverse hz).1] at h
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
      linarith [norm_nonneg (seamGlue A τ d i g F y-seamGlue A τ d i g F z)]) rad
    (fun y hy => by
      obtain ⟨t₁,t₂⟩ := col y hy
      refine ⟨t₁.trans le₁,fun z hz => (t₂ z hz).trans (mul_le_mul le₁ (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hρ.le) dist_nonneg) ha.le)
        (by positivity) E0')⟩)
    (fun y hy => by
      obtain ⟨t₁,t₂⟩ := sheet y hy
      refine ⟨t₁.trans le₂,fun z hz => (t₂ z hz).trans (mul_le_mul le₂ (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hρ.le) dist_nonneg) ha.le)
        (by positivity) E0')⟩)
  have fin : C₂*E' ≤ (C₁+C₂*(1+C₁))*(E+d⁻¹^20*(τ^2*M^3)) := by unfold E'; linarith
  have up {X : ExteriorAmbient} (h0 : 0 < R X)
      (h : sourceBoundAt (doublingSurface A τ d P) (R X) α κ₀ (C₂*E') (fun X => Ω X*(R X^2*H X)) X) :
      sourceBoundAt (doublingSurface A τ d P) (R X) α κ₀ ((C₁+C₂*(1+C₁))*(E+d⁻¹^20*(τ^2*M^3)))
        (fun X => Ω X*(R X^2*H X)) X := h.mono h0 le_rfl fin
  constructor
  · intro x hx x₁ x₂ X
    have h := res x hx x₁ (by linarith)
    have hx' : x ∈ domRing halfPlane (3*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨hx,by linarith,by linarith⟩
    have h₀ : 0 < R (seamGlue A τ d i g F x) := by rw [rad x hx']; linarith
    have h₁ := up h₀ h
    rw [seamGlue_inner x₂] at h₁
    exact h₁
  · intro q hq hd' X hr
    obtain ⟨m,eq⟩ := T.unique q hq hd' (by rw [T.radius]; exact hr.trans (by linarith))
    have hr' : flatRadius (halfCoord A j X) ≤ 41/10*Real.sqrt τ := hr
    have m₁ : 4*Real.sqrt τ ≤ flatRadius (halfCoord A j X) := m.2.1
    have h := res (halfCoord A j X) m.1 (by linarith) hr'
    have hx' : halfCoord A j X ∈ domRing halfPlane (3*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨m.1,by linarith,by linarith⟩
    have h₀ : 0 < R (seamGlue A τ d i g F (halfCoord A j X)) := by rw [rad _ hx']; linarith
    have h₁ := up h₀ h
    have ex : seamGlue A τ d i g F (halfCoord A j X) = X :=
      (T.sheet m).trans (congrArg (outerSheet c (doublingSheets τ d A i)) eq.symm)
    rwa [ex] at h₁

end SteklovLean.Realization.Finite.StackOuter
