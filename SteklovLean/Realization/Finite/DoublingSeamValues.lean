module

public import SteklovLean.Realization.Finite.DoublingScaleSeparation
public import SteklovLean.Realization.Finite.DoublingSeamMap
public import SteklovLean.Realization.Finite.DoublingSheetPatch
public import SteklovLean.Realization.Finite.SheetRingValues

@[expose] public section

/-!
# The curvature of the sheets of a doubling over the ring outside a seam

The estimate `doubling_patch` holds in balls of the size `κ₀ρ/λ` in the parameters, `λ` the radius of the annulus at the
point. With `sheet_ring_values` it gives a bound and a Hölder bound for the mean curvature over the closed ring
`4ρ ≤ |y| ≤ 9/2 ρ` in the coordinate of the bridge. The statement holds for every centre.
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
variable {U V : Type} [Fintype U] [Fintype V]

theorem doubling_ring_values {δ α L N : ℝ} (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) (hL : 0 ≤ L) (hN : 0 ≤ N) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M : ℝ} {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ}
        {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ ε → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M →
      Real.sqrt τ*M ≤ ε*d^10 → doublingSetting A τ d P → doublingScale A τ d δ P s R →
      (∀ e f, e ≠ f → 4*δ < ‖centrePoint A e-centrePoint A f‖) →
      ∀ {e : U ⊕ V} {i : Fin 2} {dom : Set Plane} {κ : ExteriorAmbient → Plane}
        {g : Plane → HalfCylinder (Real.artanh c)} {F : Plane → ExteriorAmbient}, seamChart A τ d P e i dom κ g F →
      let ring := domRing dom (4*Real.sqrt τ) (9/2*Real.sqrt τ)
      ∀ {l : Plane → Plane} {O : Set Plane},
        (∀ y ∈ ring, l y ∈ upperHalf (Real.artanh c) ∧ cylinderPoint (Real.artanh c) (l y) = g y) →
        ContinuousOn l ring →
        (∀ y ∈ ring, ∀ z ∈ ring, annulusRadius c (g y).1*dist (l y) (l z) ≤ N*dist y z) →
        IsPreconnected O → O ⊆ ring → (∀ y ∈ O, 4*Real.sqrt τ < flatRadius y) → ring ⊆ closure O →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ y ∈ ring, |Real.sqrt τ^2*H (outerSheet c (doublingSheets τ d A i) (g y))| ≤ C*d⁻¹^20*(τ^2*M^3) ∧
        ∀ z ∈ ring, |Real.sqrt τ^2*H (outerSheet c (doublingSheets τ d A i) (g y))-
          Real.sqrt τ^2*H (outerSheet c (doublingSheets τ d A i) (g z))| ≤
            C*d⁻¹^20*(τ^2*M^3)*(C/Real.sqrt τ*dist y z)^α := by
  obtain ⟨r₀,ε₁,C₁,K,hr₀,hr₁,hε₁,hC₁,hK,main⟩ := doubling_patch (I := U) (J := V) ha ha1
  obtain ⟨C₂,hC₂,vals⟩ := sheet_ring_values ha ha1
  let Λ := Real.exp (Real.artanh (Real.sqrt (1/2))+2)
  have hΛ : 0 < Λ := Real.exp_pos _
  let κ₀ := min (r₀/4) (min (1/56) (1/K))
  have K0 : 0 < K := by linarith
  have hκ₀ : 0 < κ₀ := by unfold κ₀; positivity
  have k₁ : 4*κ₀ ≤ r₀ := by linarith [min_le_left (r₀/4) (min (1/56) (1/K))]
  have k₂ : κ₀ ≤ 1/56 := (min_le_right _ _).trans (min_le_left _ _)
  have k₃ : K*κ₀ ≤ 1 := by
    have h : κ₀ ≤ 1/K := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ K0] at h
    linarith
  let β := κ₀/Λ
  have hβ : 0 < β := by unfold β; positivity
  let C₃ := C₂*(C₁*(1+1/β^2))/κ₀^2
  have hC₃ : 0 < C₃ := by unfold C₃; positivity
  refine ⟨C₃+C₁*L+N/κ₀,min (δ/1000) (min (1/100000) (min (ε₁*β) β)),by positivity,by positivity,?_⟩
  filter_upwards [main,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d main hd hd1
  change 0 < d at hd
  intro c A src hm τ M P s R ht hε hM hCM hsm set hR sep e i dom κ g F T ring l O hl cl ld pre sub gt clo ν H hν hH
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ρ2 : Real.sqrt τ^2 = τ := Real.sq_sqrt ht.le
  set ρ := Real.sqrt τ with eρ
  have e₁ : 1000*ρ ≤ δ := by linarith [hε.trans (min_le_left _ _)]
  have e₂ : ρ ≤ 1/100000 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d10 : 0 < d^10 := by positivity
  have e₃ : ρ*M ≤ ε₁*β*d^10 := hsm.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) d10.le)
  have e₄ : ρ ≤ β*d^10 := (le_mul_of_one_le_right hρ.le hM).trans (hsm.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) d10.le))
  have M0 : 0 < M := by linarith
  let E := outerSheet c (doublingSheets τ d A i)
  let m : Plane → ℝ := fun y => annulusRadius c (g y).1
  let r : Plane → ℝ := fun y => κ₀*ρ/m y
  have fa : |sheetFactor τ i| = τ := sheetFactor_abs ht.le i
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  let Q := (1+1/β^2)*d⁻¹^20
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (by linarith [show 0 < 1/β^2 by positivity]) (one_le_pow₀ di)
  -- heights
  have ht₁ (y : Plane) (hy : y ∈ ring) : ((g y).1 : ℝ) ≤ realizationCriticalHeight d+2 := by
    have h₁ := T.close y hy
    have h₂ := ambient_chord_lower hn (seamPole A e) (g y)
    have h₃ : |((g y).1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) (g y) :=
      le_add_of_nonneg_right (norm_nonneg _)
    have h₄ := (le_abs_self _).trans (h₃.trans h₂)
    change _ ≤ 8*centreDistance (seamPole A e) (g y) at h₄
    linarith [set.top e]
  -- the points of the open ring are interior
  have inn (y : Plane) (hy : y ∈ O) := by
    have hy' := sub hy
    have mem := T.mem y hy'
    refine set.nhds_of_gt (i := i) (q := g y) hc.1 hc.2 hρ (by linarith) (fun f => ?_) (by linarith [ht₁ y hy'])
    have D (f) := abs_le.mp (set.distance i mem.1 (by linarith [ht₁ y hy']) f)
    by_cases hf : f = e
    · subst hf
      have cr : centreRadius A f (E (g y)) = flatRadius y := by rw [← T.radius,T.coord y hy']
      have h₁ := T.close y hy'
      have h₂ : ‖E (g y)-centrePoint A f‖ ≤ δ := by
        have := (D f).2
        change ‖E (g y)-_‖-_ ≤ _ at this
        linarith
      obtain ⟨a₁,_,a₃⟩ := (hR.2.2 i (g y) mem).1 f h₂
      have g₀ := gt y hy
      refine ⟨?_,fun _ => by change _ < centreRadius A f (E (g y)); rw [cr]; exact g₀⟩
      have := (D f).2
      rw [a₁] at a₃
      change centreRadius A f (E (g y)) ≤ 2*‖E (g y)-_‖ at a₃
      change ‖E (g y)-_‖-_ ≤ _ at this
      rw [cr] at a₃
      linarith
    · have h₁ := T.close y hy'
      have h₂ := sep e f (Ne.symm hf)
      have h₃ := norm_sub_le_norm_sub_add_norm_sub (centrePoint A e) (annulusCylinderPosition c (g y)) (centrePoint A f)
      rw [norm_sub_rev (centrePoint A e) (annulusCylinderPosition c (g y)),← centreDistance_norm,
        ← centreDistance_norm] at h₃
      exact ⟨by linarith,fun h => absurd h (by push Not; linarith)⟩
  -- the local estimates
  have loc (y : Plane) (hy : y ∈ ring) : (0 < r y ∧ m y*r y = κ₀*ρ) ∧
      sheetEstimate α c (r y) (m y) K (C₁*Q*(sheetFactor τ i)^2*M^3) (sheetFactor τ i • StripJacobi.translated d A)
        (upperHalf (Real.artanh c) ∩ closedBall (l y) (r y)) ∧
      ContDiffAt ℝ 2 (sheetFactor τ i • StripJacobi.translated d A) (l y) ∧
      ∀ᶠ z in 𝓝[upperHalf (Real.artanh c)] (l y),
        auxSheet c (sheetFactor τ i • StripJacobi.translated d A) z = E (cylinderPoint (Real.artanh c) z) := by
    obtain ⟨hx,ex⟩ := hl y hy
    have m0 : 0 < m y := annulusRadius_pos hc.1 hc.2 _
    have m₁ : 1/4 ≤ m y := hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _))
    have mup : m y ≤ Λ*d⁻¹^10 :=
      (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl (g y).1.property (by
        have h := ht₁ y hy
        unfold realizationCriticalHeight at h
        rwa [one_div] at h)).2.1
    have hr : 0 < r y := by positivity
    have mr : m y*r y = κ₀*ρ := by unfold r; field_simp
    have r₁ : r y ≤ 4*κ₀*ρ := by
      unfold r
      rw [div_le_iff₀ m0]
      linarith [mul_le_mul_of_nonneg_left m₁ (by positivity : 0 ≤ 4*κ₀*ρ)]
    have r₂ : β*d^10*ρ ≤ r y := by
      unfold r
      rw [le_div_iff₀ m0]
      have h₁ := mul_le_mul_of_nonneg_left mup (by positivity : 0 ≤ β*d^10*ρ)
      have h₂ : β*d^10*ρ*(Λ*d⁻¹^10) = κ₀*ρ := by unfold β; field_simp
      linarith
    have r₃ : τ ≤ r y := by
      rw [← ρ2,sq]
      exact (mul_le_mul_of_nonneg_right e₄ hρ.le).trans r₂
    have r₄ : r y ≤ 1/1000 := by
      have := mul_le_mul k₂ e₂ hρ.le (by norm_num)
      linarith
    have xh : ((l y).1 : ℝ) = (g y).1 := by rw [← ex,cylinderPoint_eq hx]
    have sp (f) : 2*(4*r y) ≤ cylinderPoleChordSeparation (seamPole A f) (cylinderPoint (Real.artanh c) (l y)) := by
      rw [ex]
      by_contra! h
      have h₁ := pole_chord_upper hc.1 hc.2 hc2 (seamPole A f) (g y) (by linarith)
      have h₂ := (T.mem y hy).1 f
      have h₃ := mul_lt_mul_of_pos_left h m0
      have h₄ := mul_le_mul_of_nonneg_right k₂ hρ.le
      change _ ≤ 7*(m y*_) at h₁
      linarith
    have hlog : C₁*mass A*(d⁻¹+|Real.log (4*r y)|) ≤ M := by
      have h₁ : |Real.log (4*r y)| ≤ |Real.log τ| := by
        rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith)),
          abs_of_nonpos (Real.log_nonpos ht.le (by linarith))]
        exact neg_le_neg (Real.log_le_log ht (by linarith))
      have h₂ : 0 ≤ d⁻¹+|Real.log τ| := by positivity
      have h₃ : C₁*mass A ≤ C₁*L := mul_le_mul_of_nonneg_left hm hC₁.le
      have h₄ : 0 ≤ (C₃+N/κ₀)*(d⁻¹+|Real.log τ|) := by positivity
      calc _ ≤ C₁*L*(d⁻¹+|Real.log τ|) := mul_le_mul h₃ (by linarith) (by positivity) (by positivity)
        _ ≤ (C₃+C₁*L+N/κ₀)*(d⁻¹+|Real.log τ|) := by linarith
        _ ≤ M := hCM
    have small₁ : |sheetFactor τ i| ≤ Q*r y^2 := by
      rw [fa]
      have h₁ := pow_le_pow_left₀ (by positivity) r₂ 2
      have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1/β^2*d⁻¹^20)
      have h₃ : 1/β^2*d⁻¹^20*(β*d^10*ρ)^2 = τ := by rw [← ρ2]; field_simp
      rw [h₃] at h₂
      have h₄ : 0 ≤ d⁻¹^20*r y^2 := by positivity
      calc τ ≤ _ := h₂
        _ ≤ Q*r y^2 := by unfold Q; linarith
    have small₂ : |sheetFactor τ i| *M ≤ ε₁*r y := by
      rw [fa,← ρ2]
      have h₁ := mul_le_mul_of_nonneg_left e₃ hρ.le
      have h₂ := mul_le_mul_of_nonneg_left r₂ hε₁.le
      linarith
    obtain ⟨est,reg⟩ := main A src hx (by rw [xh]; exact ht₁ y hy) (by linarith : 4*r y ≤ 1) sp hr
      (by have := mul_le_mul_of_nonneg_left (e₂.trans (by norm_num : (1:ℝ)/100000 ≤ 1)) (by positivity : 0 ≤ 4*κ₀)
          linarith) le_rfl hlog hM hQ small₁ small₂
    rw [xh] at est
    obtain ⟨sm,ev⟩ := reg _ ⟨hx,mem_closedBall_self hr.le⟩
    refine ⟨⟨hr,mr⟩,est,sm,?_⟩
    filter_upwards [ev,self_mem_nhdsWithin] with z hz hz'
    exact (outerSheet_lift _ _ hz' (by rw [doublingSheets_factor]; exact hz)).symm
  have val (y : Plane) (hy : y ∈ ring) :
      auxSheet c (sheetFactor τ i • StripJacobi.translated d A) (l y) = E (g y) := by
    have h := (loc y hy).2.2.2.self_of_nhdsWithin (hl y hy).1
    rwa [(hl y hy).2] at h
  have cE : ContinuousOn (fun y => E (g y)) ring := (set.cont i).comp T.cont fun y hy => (T.mem y hy).1
  have inM (y : Plane) (hy : y ∈ ring) : E (g y) ∈ doublingSurface A τ d P :=
    .inl (mem_iUnion.mpr ⟨i,mem_image_of_mem _ (T.mem y hy)⟩)
  have res := vals hν hH (c := c) (s := κ₀*ρ) (K := K) (B := C₁*Q*(sheetFactor τ i)^2*M^3) (N := N/(κ₀*ρ))
    (f := sheetFactor τ i • StripJacobi.translated d A) (l := l) (r := r) (m := m) (O := O) (R := ring)
    hc.1 hc.2 (by positivity) (by
      have := mul_le_mul k₃ (e₂.trans (by norm_num : (1:ℝ)/100000 ≤ 13)) hρ.le (by norm_num)
      linarith) (by positivity) pre sub clo
    (fun y hy => ⟨(loc y hy).1.1,(loc y hy).1.2,(hl y hy).1,(loc y hy).2.2.1,(loc y hy).2.1⟩)
    (fun y hy z hz => by
      have m0 : 0 < m y := annulusRadius_pos hc.1 hc.2 _
      have h₁ : N/(κ₀*ρ)*r y*dist y z = N*dist y z/m y := by unfold r; field_simp
      rw [h₁,le_div_iff₀ m0]
      linarith [ld y hy z hz]) cl (cE.congr val) (fun y hy => by rw [val y hy]; exact inM y hy)
    (fun y hy => by
      obtain ⟨n₁,n₂⟩ := inn y hy
      have ep := (hl y (sub hy)).2
      exact sheet_nhds (sheet_closedEmbedding set.family i).isEmbedding (hl y (sub hy)).1 (by rw [ep]; exact n₁)
        (fun Y hY => .inl (mem_iUnion.mpr ⟨i,hY⟩)) (by rw [ep]; exact n₂) (loc y (sub hy)).2.2.2)
  have t2 : (sheetFactor τ i)^2 = τ^2 := by rw [← sq_abs,fa]
  have W : 0 ≤ d⁻¹^20*(τ^2*M^3) := by positivity
  have eB : 1/κ₀^2*(C₂*(C₁*Q*(sheetFactor τ i)^2*M^3)) = C₃*(d⁻¹^20*(τ^2*M^3)) := by
    rw [t2]; unfold C₃ Q; field_simp
  have up : 1/κ₀^2*(C₂*(C₁*Q*(sheetFactor τ i)^2*M^3)) ≤ (C₃+C₁*L+N/κ₀)*d⁻¹^20*(τ^2*M^3) := by
    rw [eB]
    have : 0 ≤ (C₁*L+N/κ₀)*(d⁻¹^20*(τ^2*M^3)) := by positivity
    linarith
  have er (h : ℝ) : ρ^2*h = 1/κ₀^2*((κ₀*ρ)^2*h) := by field_simp
  have p₀ : 0 ≤ 1/κ₀^2 := by positivity
  intro y hy
  obtain ⟨v₁,v₂⟩ := res y hy
  rw [val y hy] at v₁
  constructor
  · rw [er,abs_mul,abs_of_nonneg p₀]
    exact (mul_le_mul_of_nonneg_left v₁ p₀).trans up
  · intro z hz
    have h := v₂ z hz
    rw [val y hy,val z hz] at h
    rw [er,er (H (outerSheet c (doublingSheets τ d A i) (g z))),← mul_sub,abs_mul,abs_of_nonneg p₀]
    refine (mul_le_mul_of_nonneg_left h p₀).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul up (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ dist_nonneg) ha.le)
      (by positivity) (by positivity)
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    have : 0 ≤ C₃+C₁*L := by positivity
    linarith

end SteklovLean.Realization.Finite.StackOuter
