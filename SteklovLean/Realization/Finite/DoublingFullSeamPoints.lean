module

public import SteklovLean.Realization.Finite.DoublingFullSeam
public import SteklovLean.Realization.Finite.DoublingSeamSource
public import SteklovLean.Realization.Finite.DoublingSeamValues

@[expose] public section

/-!
# The seams of the full bridges of a doubling: all points

`doubling_full_seam` bounds the source at the points of the matching annulus with `7/2 ρ ≤ |x| ≤ 4ρ` and at the points
of the sheets with horizontal radius at most `41/10 ρ` near a full centre.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- The lift of a point of the cylinder in the coordinates at `p`. -/
def poleLift {T : ℝ} (p q : HalfCylinder T) : Plane := ((q.1 : ℝ),Real.Angle.toReal p.2+(cylinderPoleCoordinates p q).2)

theorem poleLift_point {T : ℝ} (p q : HalfCylinder T) : cylinderPoint T (poleLift p q) = q := by
  rw [cylinderPoint_eq (show poleLift p q ∈ upperHalf T from q.1.2)]
  refine Prod.ext rfl ?_
  change ((Real.Angle.toReal p.2+Real.Angle.toReal ((q.2 : Real.Angle)-(p.2 : Real.Angle)) : ℝ) : Real.Angle) = q.2
  rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  exact add_sub_cancel (G := AddCircle (2*Real.pi)) _ _

theorem poleLift_dist {T : ℝ} (p q z : HalfCylinder T) :
    dist (poleLift p q) (poleLift p z) = ‖cylinderPoleCoordinates p q-cylinderPoleCoordinates p z‖ := by
  rw [← dist_eq_norm,Prod.dist_eq,Prod.dist_eq]
  congr 1
  · change dist (q.1 : ℝ) z.1 = dist ((q.1 : ℝ)-p.1) ((z.1 : ℝ)-p.1)
    rw [dist_sub_right]
  · exact dist_add_left _ _ _

/-- **The seams of the full bridges.** -/
theorem doubling_full_seam {δ α L : ℝ} (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) (hL : 0 ≤ L) :
    ∃ κ₀ C ε : ℝ, 0 < κ₀ ∧ 0 < C ∧ 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M E : ℝ} {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ}
        {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ ε → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M →
      Real.sqrt τ*M ≤ ε*d^10 → doublingSetting A τ d P → doublingScale A τ d δ P s R →
      (∀ e f, e ≠ f → 4*δ < ‖centrePoint A e-centrePoint A f‖) → separateShells A τ →
      ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (i : Fin 2) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
      fullSheetBounds (A.fullPole k).val (Real.sqrt τ) (doublingSheets τ d A i) →
      let T := fullModel h hc hc1 k B gap χ
      P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) '' T.patch (Real.sqrt τ) →
      fullBridgeScale h hc hc1 k B gap χ (P (.inl k)) (s (.inl k)) → T.valid (Real.sqrt τ) →
      (∃ f : ℂ → ℝ, ContDiffOn ℝ ∞ f (BridgeTail.ringP false (Real.sqrt τ)) ∧
        BridgeTail.RingBound false α (Real.sqrt τ) E (fun x => Real.sqrt τ^2*BridgeTail.graphCurv false f x) ∧
        ∀ y, planeC y ∈ BridgeTail.ringP false (Real.sqrt τ) → 2*Real.sqrt τ ≤ flatRadius y →
          T.f (sheetSign i) y = f (planeC y)) →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      (∀ x : Plane, 7/2*Real.sqrt τ ≤ flatRadius x → flatRadius x ≤ 4*Real.sqrt τ →
        let X := centrePoint A (.inl k)+fullAxesAt A hc hc1 k (flatGraph (T.f (sheetSign i)) x)
        sourceBoundAt (doublingSurface A τ d P) (R X) α κ₀ (C*(E+d⁻¹^20*(τ^2*M^3)))
          (fun X => Ω X*(R X^2*H X)) X) ∧
      ∀ q ∈ verticalSheets A τ d i, centreDistance (seamPole A (.inl k)) q < 16*Real.sqrt τ →
        let X := outerSheet c (doublingSheets τ d A i) q
        centreRadius A (.inl k) X ≤ 41/10*Real.sqrt τ →
        sourceBoundAt (doublingSurface A τ d P) (R X) α κ₀ (C*(E+d⁻¹^20*(τ^2*M^3)))
          (fun X => Ω X*(R X^2*H X)) X := by
  obtain ⟨ε₂,hε₂,seam⟩ := full_seam (U := U) (V := V)
  obtain ⟨C₁,ε₁,hC₁,hε₁,vals⟩ := doubling_ring_values (U := U) (V := V) (N := 8) hδ ha ha1 hL (by norm_num)
  obtain ⟨m,m1,hm0⟩ : ∃ m : ℝ, m = 1 ∧ 0 < m := ⟨1,rfl,one_pos⟩
  obtain ⟨C₂,κ₀,hC₂,hκ,main⟩ := seamChart.source (U := U) (V := V) (m := m) (b := max 2 C₁) ha ha1
    hm0 ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  refine ⟨κ₀,C₁+C₂*(1+C₁),min (min ε₁ ε₂) (min (δ/1000) (1/100000)),hκ,by positivity,by positivity,?_⟩
  filter_upwards [vals,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d vals hd hd1
  change 0 < d at hd
  intro c A src hm τ M E P s R ht hε hM hCM hsm set hR sep hsep hc hc1 h i k B gap χ bd Tm hP hs hv rings ν H hν hH
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have e₁ : Real.sqrt τ ≤ δ/1000 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₂ : Real.sqrt τ ≤ 1/100000 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT : Real.artanh c ≤ realizationCriticalHeight d := by
    rw [realizationCriticalHeight]
    linarith [Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  let p := (A.fullPole k).val
  obtain ⟨g,T,gl⟩ := seam hc hc1 hn hT ht (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) set hsep h i k B gap χ
    bd hP hv fun f hf => (by linarith [sep (.inl k) f (Ne.symm hf)])
  set F : Plane → ExteriorAmbient := fun y =>
    centrePoint A (.inl k)+fullAxesAt A hc hc1 k (flatGraph (Tm.f (sheetSign i)) y) with eF
  let ring := domRing univ (4*Real.sqrt τ) (9/2*Real.sqrt τ)
  let O := openFullRing (4*Real.sqrt τ) (9/2*Real.sqrt τ)
  have h4 : 0 < 4*Real.sqrt τ := by positivity
  obtain ⟨pre,clo⟩ := full_ring_ray h4 (by linarith : 4*Real.sqrt τ < 9/2*Real.sqrt τ)
  have pos : 0 < annulusRadius c p.1 := annulusRadius_pos hc hc1 p.1
  have ld (y : Plane) (hy : y ∈ ring) (z : Plane) (hz : z ∈ ring) :
      annulusRadius c p.1*dist (poleLift p (g y)) (poleLift p (g z)) ≤ 4*dist y z := by
    rw [poleLift_dist]; exact (gl y hy).2 z hz
  have mr (y : Plane) (hy : y ∈ ring) : annulusRadius c (g y).1 ≤ 2*annulusRadius c p.1 := by
    have h := radius_near (c := c) (t := p.1) (s := ((g y).1 : ℝ)) (r := 1/2) hc hc1 (by norm_num)
      ((norm_fst_le (cylinderPoleCoordinates p (g y))).trans ((gl y hy).1.trans (by linarith)))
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
      by rw [planeC_norm,e]; linarith,fun h => by simp at h⟩).1
  have Cle : C₁*(d⁻¹+|Real.log τ|) ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hCM
    have : 0 ≤ C₂*(1+C₁) := by positivity
    linarith
  have sheet := vals A src hm ht (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) hM Cle
    (hsm.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity))) set hR sep T
    (l := fun y => poleLift p (g y)) (O := O) (fun y hy => ⟨(g y).1.2,poleLift_point p (g y)⟩)
    (LipschitzOnWith.of_dist_le_mul (K := ⟨4/annulusRadius c p.1,by positivity⟩) fun y hy z hz => by
      change _ ≤ 4/annulusRadius c p.1*dist y z
      rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm]
      exact ld y hy z hz).continuousOn
    (fun y hy z hz => by
      have h₁ := mul_le_mul_of_nonneg_right (mr y hy) (dist_nonneg (x := poleLift p (g y)) (y := poleLift p (g z)))
      linarith [ld y hy z hz]) pre (fun y hy => ⟨mem_univ _,hy.1.le,hy.2.le⟩) (fun y hy => hy.1)
    (fun y hy => clo ⟨hy.2.1,hy.2.2⟩) hν hH
  -- the side of the bridge
  have a4 : Tm.a*(Real.cosh 1+1) ≤ Real.sqrt τ := hv.2.1.2.2.2
  have hs' := sheetSign_abs i
  have side : sheetSign i = 1 ∨ sheetSign i = -1 := by
    unfold sheetSign
    split
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨_,mem,nh,_⟩ := full_collar_graph hv (full_model_tailed h hc hc1 k B gap χ hv) hs'
  have tail (y : Plane) (hy : y ∈ domRing univ (3*Real.sqrt τ) (4*Real.sqrt τ)) :
      y ∈ tailAnnulus Tm.a (Real.sqrt τ) := ⟨by linarith [hy.2.1],hy.2.2⟩
  let Q : ExteriorAmbient ≃ₜ ExteriorAmbient :=
    (fullAxesAt A hc hc1 k).toHomeomorph.trans (Homeomorph.addLeft (centrePoint A (.inl k)))
  have eP : P (.inl k) = Q '' Tm.patch (Real.sqrt τ) := hP
  have col := full_ring_values hν hH (centrePoint A (.inl k)) (fullAxesAt A hc hc1 k) (h := Tm.f (sheetSign i)) (f := f)
    (R := Real.sqrt τ) (E := E) (α := α) (r₁ := 3*Real.sqrt τ) (r₂ := 4*Real.sqrt τ) ha hρ (by linarith)
    (by linarith) le_rfl sf bf
    (fun z hz => ef z ⟨by rw [planeC_norm]; linarith [hz.1],by rw [planeC_norm]; exact hz.2,
      fun h => by simp at h⟩ (by linarith [hz.1]))
    (T.inner_cont.mono fun y hy => ⟨mem_univ _,hy.1,hy.2⟩)
    (fun y hy => .inr (mem_iUnion.mpr ⟨.inl k,T.inner_mem y ⟨mem_univ _,hy.1,hy.2⟩⟩))
    (fun y hy => by
      have hy' : y ∈ domRing univ (3*Real.sqrt τ) (4*Real.sqrt τ) := ⟨mem_univ _,hy.1.le,hy.2.le⟩
      have nb := set.patch_nhds (e := .inl k) (T.inner_mem y hy') (by
        rw [← T.radius,T.inner_coord y hy']; exact hy.2.ne)
      have sP : P (.inl k) ⊆ doublingSurface A τ d P := fun X hX => .inr (mem_iUnion.mpr ⟨_,hX⟩)
      have e₃ : 𝓝[doublingSurface A τ d P] (F y) = 𝓝[Q '' Tm.patch (Real.sqrt τ)] (F y) := by
        rw [← eP]
        exact le_antisymm (nhdsWithin_le_iff.mpr nb) (nhdsWithin_mono _ sP)
      change map (Q ∘ flatGraph (Tm.f (sheetSign i))) (𝓝 y) = 𝓝[doublingSurface A τ d P] (F y)
      rw [e₃,← map_map,nh y (by linarith [hy.1]) hy.2]
      exact Q.isEmbedding.map_nhdsWithin_eq _ _)
  -- the scale
  have rad (y : Plane) (hy : y ∈ domRing univ (3*Real.sqrt τ) (9/2*Real.sqrt τ)) :
      R (seamGlue A τ d i g F y) = flatRadius y := by
    rcases le_total (flatRadius y) (4*Real.sqrt τ) with h' | h'
    · rw [seamGlue_inner h',hR.2.1 _ _ (T.inner_mem y ⟨hy.1,hy.2.1,h'⟩)]
      refine (fullBridgeScale_collar hs hv side (tail y ⟨hy.1,hy.2.1,h'⟩)).trans ?_
      refine tailScale_outer hρ ?_
      have h0 : 0 ≤ articlePregluingRadiusSq y := by unfold articlePregluingRadiusSq; positivity
      rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (by positivity) (by change 2*Real.sqrt τ ≤ flatRadius y; linarith [hy.2.1]) 2
    · have hy' : y ∈ ring := ⟨hy.1,h',hy.2.2⟩
      have low : ((g y).1 : ℝ) ≤ realizationCriticalHeight d+3 := by
        have h₁ := (norm_fst_le (cylinderPoleCoordinates p (g y))).trans (gl y hy').1
        have h₂ := le_abs_self (((g y).1 : ℝ)-p.1)
        change |((g y).1 : ℝ)-p.1| ≤ _ at h₁
        have h₃ : (p.1 : ℝ) ≤ _ := set.top (.inl k)
        linarith
      have h₁ := (abs_le.mp (set.distance i (T.mem y hy').1 low (.inl k))).2
      have h₂ := T.close y hy'
      rw [T.sheet hy',((hR.2.2 i (g y) (T.mem y hy')).1 (.inl k) (by linarith)).1,← T.radius,T.coord y hy']
  let E' := (1+C₁)*(E+d⁻¹^20*(τ^2*M^3))
  have p₁ : 0 ≤ C₁*E := by positivity
  have p₂ : 0 ≤ C₁*(d⁻¹^20*(τ^2*M^3)) := by positivity
  have le₁ : E ≤ E' := by unfold E'; linarith
  have le₂ : C₁*d⁻¹^20*(τ^2*M^3) ≤ E' := by unfold E'; linarith
  have E0' : 0 ≤ E' := E0.trans le₁
  have res := main (E := E') (H := H) (R := R) hc hc1 ht (by linarith) E0' set convex_univ T
    (fun y hy z hz => by
      have h := fullCoord_lipschitz (A := A) hc hc1 k (seamGlue A τ d i g F y) (seamGlue A τ d i g F z)
      rw [(T.inverse hy).1,(T.inverse hz).1] at h
      rw [m1,one_mul]
      exact h) rad
    (fun y hy => by
      obtain ⟨t₁,t₂⟩ := col y ⟨hy.2.1,hy.2.2⟩
      refine ⟨t₁.trans le₁,fun z hz => (t₂ z ⟨hz.2.1,hz.2.2⟩).trans (mul_le_mul le₁ (Real.rpow_le_rpow (by positivity)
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
  · intro x x₁ x₂ X
    have h := res x (mem_univ _) x₁ (by linarith)
    have hx' : x ∈ domRing univ (3*Real.sqrt τ) (9/2*Real.sqrt τ) := ⟨mem_univ _,by linarith,by linarith⟩
    have h₀ : 0 < R (seamGlue A τ d i g F x) := by rw [rad x hx']; linarith
    have h₁ := up h₀ h
    rw [seamGlue_inner x₂] at h₁
    exact h₁
  · intro q hq hd' X hr
    obtain ⟨m,eq⟩ := T.unique q hq hd' (by rw [T.radius]; exact hr.trans (by linarith))
    have hr' : flatRadius (fullCoord A hc hc1 k X) ≤ 41/10*Real.sqrt τ := by rw [T.radius]; exact hr
    have m₁ : 4*Real.sqrt τ ≤ flatRadius (fullCoord A hc hc1 k X) := m.2.1
    have h := res (fullCoord A hc hc1 k X) (mem_univ _) (by linarith) hr'
    have hx' : fullCoord A hc hc1 k X ∈ domRing univ (3*Real.sqrt τ) (9/2*Real.sqrt τ) :=
      ⟨mem_univ _,by linarith,by linarith⟩
    have h₀ : 0 < R (seamGlue A τ d i g F (fullCoord A hc hc1 k X)) := by rw [rad _ hx']; linarith
    have h₁ := up h₀ h
    have ex : seamGlue A τ d i g F (fullCoord A hc hc1 k X) = X :=
      (T.sheet m).trans (congrArg (outerSheet c (doublingSheets τ d A i)) eq.symm)
    rwa [ex] at h₁

end SteklovLean.Realization.Finite.StackOuter
