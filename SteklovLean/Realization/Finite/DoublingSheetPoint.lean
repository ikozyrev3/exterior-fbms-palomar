module

public import SteklovLean.Realization.Finite.DoublingScaleSeparation
public import SteklovLean.Realization.Finite.DoublingSheetPatch
public import SteklovLean.Realization.Finite.DoublingSheetSetting

@[expose] public section

/-!
# The source norm of a doubling at the points of its outer sheets

`doubling_sheet_point`: at a point of a sheet with `t ≤ T+2` outside the seams, a half-ball of size
`κ₀ R/λ(t)` in `(t,θ)` is an admissible chart. The normalized mean curvature has norm at most
`C d^{-20} τ² M³`, where `M ≍ d⁻¹+|log τ|`; the constants `κ`, `C` do not depend on `d`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- Bounds of the scale function on a sheet. -/
theorem doublingScale_bounds {c τ d δ : ℝ} {A : FiniteDoublingData c U V}
    {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hc2 : 1/2 ≤ c) (hn : 1/4 ≤ neckScale c) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (ht : 0 < τ) (hτ : Real.sqrt τ ≤ δ) (N : nearCentres A τ d)
    (top : ∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) (hR : doublingScale A τ d δ P s R)
    (i : Fin 2) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ verticalSheets A τ d i) :
    let X := outerSheet c (doublingSheets τ d A i) q
    Real.sqrt τ/16 ≤ R X ∧ R X ≤ 2*annulusRadius c q.1 ∧
      ((q.1 : ℝ) ≤ realizationCriticalHeight d+5/4 → R X ≤ 5*δ) := by
  intro X
  obtain ⟨_,_,H⟩ := hR
  obtain ⟨g₁,g₂,g₃,g₄⟩ := H i q hq
  have hρ := Real.sqrt_pos.mpr ht
  have low : 1/2 ≤ annulusRadius c q.1 := hc2.trans (annulusRadius_ge_boundary_radius hc hc1 q.1.2)
  have lower : Real.sqrt τ/16 ≤ R X := by
    by_cases ex : ∃ e, ‖X-centrePoint A e‖ ≤ δ
    · obtain ⟨e,he⟩ := ex
      obtain ⟨b₁,_,b₃⟩ := (N i q hq e).1 (he.trans (by linarith))
      have h₁ := (g₁ e he).2.1
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (annulusCylinderPosition c q) X (centrePoint A e)
      rw [← centreDistance_norm,norm_sub_rev _ X] at h₂
      change ‖X-annulusCylinderPosition c q‖ ≤ _ at b₃
      change ‖X-centrePoint A e‖/8 ≤ R X at h₁
      linarith
    · push Not at ex
      have := (g₃ fun e => (ex e).le).1
      change δ/8 ≤ R X at this
      linarith
  have small (h : (q.1 : ℝ) ≤ realizationCriticalHeight d+5/4) : R X ≤ 5*δ := by
    have hl : baseScale c (realizationCriticalHeight d) δ q.1 = δ := baseScale_low h
    by_cases ex : ∃ f, ‖X-centrePoint A f‖ ≤ 2*δ
    · obtain ⟨f,hf⟩ := ex
      have e₁ : R X = _ := g₄ f hf
      rw [hl] at e₁
      obtain ⟨b₀,b₁⟩ := centreCut_mem δ (centrePoint A f) X
      have cr : centreRadius A f X ≤ 2*‖X-centrePoint A f‖ :=
        (N.radius hc hc1 hn ht hq f (hf.trans hδ1)).2.2.1
      have k₁ := mul_le_mul_of_nonneg_left (cr.trans (by linarith : _ ≤ 4*δ)) b₀
      have k₂ := mul_le_mul_of_nonneg_right b₁ (by linarith : 0 ≤ 4*δ)
      have k₃ := mul_nonneg hδ.le b₀
      rw [e₁]
      change δ*(1-centreCut δ (centrePoint A f) X)+centreCut δ (centrePoint A f) X*centreRadius A f X ≤ _
      linarith
    · push Not at ex
      have h₂ : R X = _ := g₂ fun f => (ex f).le
      rw [h₂,hl]
      linarith
  refine ⟨lower,?_,small⟩
  by_cases h : (q.1 : ℝ) ≤ realizationCriticalHeight d+5/4
  · linarith [small h]
  · push Not at h
    have h₂ := (g₃ fun e => ?_).2
    · change R X ≤ _ at h₂
      linarith
    · by_contra! hlt
      have h4 := ((N i q hq e).1 (hlt.le.trans (by linarith))).2.1
      have h5 := ambient_chord_lower hn (seamPole A e) q
      have h6 : |(q.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) q :=
        le_add_of_nonneg_right (norm_nonneg _)
      change dist _ _ ≤ _ at h4
      linarith [(abs_le.mp (h6.trans h5)).2,top e]

/-- **The surface of a doubling at the points of its sheets below the ends, outside the seams.** -/
theorem doubling_sheet_point {δ α L : ℝ} (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1)
    (hL : 0 ≤ L) :
    ∃ κ C ε : ℝ, 0 < κ ∧ 0 < C ∧ 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M : ℝ} {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ}
        {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ ε → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M →
      Real.sqrt τ*M ≤ ε*d^10 → doublingSetting A τ d P → nearCentres A τ d → doublingScale A τ d δ P s R →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ i, ∀ q : HalfCylinder (Real.artanh c), doublingCleared A τ d i 2 (41/10) q →
        (q.1 : ℝ) ≤ realizationCriticalHeight d+2 →
        0 < R (outerSheet c (doublingSheets τ d A i) q) ∧
        sourceBoundAt (doublingSurface A τ d P) (R (outerSheet c (doublingSheets τ d A i) q)) α κ
          (C*d⁻¹^20*(τ^2*M^3)) (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X)
          (outerSheet c (doublingSheets τ d A i) q) := by
  obtain ⟨r₀,ε₁,C₁,K,hr₀,hr₁,hε₁,hC₁,hK,main⟩ := doubling_patch (I := U) (J := V) ha ha1
  obtain ⟨K₃,hK₃,lipR⟩ := doublingScale_lipschitz (U := U) (V := V) hδ hδ1
  obtain ⟨L₄,hL₄,rad⟩ := centreRadius_lipschitz (U := U) (V := V)
  let Λ := Real.exp (Real.artanh (Real.sqrt (1/2))+2)
  have hΛ : 0 < Λ := Real.exp_pos _
  -- the size of the charts relative to the scale
  let κ₀ := min (r₀/2) (1/(1000*(K*(L₄+1))))
  have KL : 1 ≤ K*(L₄+1) := one_le_mul_of_one_le_of_one_le hK (by linarith)
  have hκ₀ : 0 < κ₀ := by unfold κ₀; positivity
  have k₁ : 2*κ₀ ≤ r₀ := by linarith [min_le_left (r₀/2) (1/(1000*(K*(L₄+1))))]
  have k₂ : κ₀*(K*(L₄+1)) ≤ 1/1000 := by
    have h := min_le_right (r₀/2) (1/(1000*(K*(L₄+1))))
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ K*(L₄+1))
    refine h'.trans (le_of_eq ?_)
    field_simp
  have k₃ : κ₀ ≤ 1/1000 := (le_mul_of_one_le_right hκ₀.le KL).trans k₂
  have k₄ : κ₀*K ≤ 1/1000 := by
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : 0 ≤ K) (by linarith : 1 ≤ L₄+1)) hκ₀.le
    linarith
  have k₅ : L₄*(κ₀*K) ≤ 1/1000 := by
    have h₀ : 0 ≤ κ₀*K := by positivity
    linarith [show κ₀*(K*(L₄+1)) = L₄*(κ₀*K)+κ₀*K by ring]
  let K₁ := 1/κ₀+K₃
  have hK₁ : 1 ≤ K₁ := by have : 0 < 1/κ₀ := by positivity
                          linarith
  let β := κ₀/(16*Λ)
  have hβ : 0 < β := by unfold β; positivity
  let C₅ := 4*K^2*K₁*(3*(4*K*K₁)^2*(C₁*(1+1/β^2)))
  have hC₅ : 0 < C₅ := by unfold C₅; positivity
  refine ⟨1/(8*K^2*K₁),C₅+C₁*L,min (δ/1000) (min (1/100000) (min (ε₁*β) β)),by positivity,by positivity,
    by positivity,?_⟩
  filter_upwards [main,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d main hd hd1
  change 0 < d at hd
  intro c A src hm τ M P s R ht hε hM hCM hsm set N hR ν H hν hH i q hq top
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  set ρ := Real.sqrt τ with eρ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ^2 = τ := Real.sq_sqrt ht.le
  have e₁ : 1000*ρ ≤ δ := by linarith [hε.trans (min_le_left _ _)]
  have e₂ : ρ ≤ 1/100000 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d10 : 0 < d^10 := by positivity
  have e₃ : ρ*M ≤ ε₁*β*d^10 := hsm.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) d10.le)
  have e₄ : ρ ≤ β*d^10 := (le_mul_of_one_le_right hρ.le hM).trans (hsm.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) d10.le))
  let E := outerSheet c (doublingSheets τ d A i)
  set X := E q with eX
  have hb := set.base (by norm_num) hq
  have qmem : q ∈ verticalSheets A τ d i := set.mem hc.1 hc.2 (by linarith) hb (by linarith) fun e he =>
    (mul_le_mul_of_nonneg_right (by norm_num) hρ.le).trans ((hq e).2 (by linarith))
  obtain ⟨R₁,R₂,R₃⟩ := doublingScale_bounds hc.1 hc.2 hc2 hn hδ hδ1 ht (by linarith) N set.top hR i qmem
  change ρ/16 ≤ R X at R₁
  change R X ≤ _ at R₂
  change _ → R X ≤ _ at R₃
  have R0 : 0 < R X := by linarith
  set l := annulusRadius c q.1 with el
  have l0 : 0 < l := annulusRadius_pos hc.1 hc.2 _
  have lup : l ≤ Λ*d⁻¹^10 :=
    (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl q.1.property (by
      have h := top
      unfold realizationCriticalHeight at h
      rwa [one_div] at h)).2.1
  let r := κ₀*R X/l
  have hr : 0 < r := by positivity
  have lr : l*r = κ₀*R X := by unfold r; field_simp
  have r₁ : r ≤ 2*κ₀ := by
    unfold r
    rw [div_le_iff₀ l0]
    linarith [mul_le_mul_of_nonneg_left R₂ hκ₀.le]
  have r₂ : β*d^10*ρ ≤ r := by
    unfold r
    rw [le_div_iff₀ l0]
    have h₁ := mul_le_mul_of_nonneg_left lup (by positivity : 0 ≤ β*d^10*ρ)
    have h₂ : β*d^10*ρ*(Λ*d⁻¹^10) = κ₀*(ρ/16) := by unfold β; field_simp
    have h₃ := mul_le_mul_of_nonneg_left R₁ hκ₀.le
    linarith
  have r₃ : τ ≤ r := by
    rw [← ρ2,sq]
    exact (mul_le_mul_of_nonneg_right e₄ hρ.le).trans r₂
  -- the lifted point
  let x : Plane := (q.1,Real.Angle.toReal q.2)
  have hx : x ∈ upperHalf (Real.artanh c) := q.1.2
  have ex : cylinderPoint (Real.artanh c) x = q := by
    rw [cylinderPoint_eq hx]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  have sep (e) : 2*(4*r) ≤ cylinderPoleChordSeparation (seamPole A e) (cylinderPoint (Real.artanh c) x) := by
    rw [ex]
    have h := doublingScale_separation hc.1 hc.2 hc2 hn hδ hδ1 ht (by linarith) N set.top hR i qmem e
    change R X ≤ 44*(l*_) at h
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*κ₀)
    have σ0 : 0 ≤ cylinderPoleChordSeparation (seamPole A e) q := add_nonneg (abs_nonneg _) (norm_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right (by linarith : 352*κ₀ ≤ 1) (mul_nonneg l0.le σ0)
    refine le_of_mul_le_mul_left ?_ l0
    linarith
  have hlog : C₁*mass A*(d⁻¹+|Real.log (4*r)|) ≤ M := by
    have h₁ : |Real.log (4*r)| ≤ |Real.log τ| := by
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith)),
        abs_of_nonpos (Real.log_nonpos ht.le (by linarith))]
      exact neg_le_neg (Real.log_le_log ht (by linarith))
    have h₂ : 0 ≤ d⁻¹+|Real.log τ| := by positivity
    have h₃ : C₁*mass A ≤ C₁*L := mul_le_mul_of_nonneg_left hm hC₁.le
    have h₄ := mul_nonneg hC₅.le h₂
    calc _ ≤ C₁*L*(d⁻¹+|Real.log τ|) := mul_le_mul h₃ (by linarith) (by positivity) (by positivity)
      _ ≤ (C₅+C₁*L)*(d⁻¹+|Real.log τ|) := by linarith
      _ ≤ M := hCM
  let Q := (1+1/β^2)*d⁻¹^20
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (by linarith [show 0 < 1/β^2 by positivity]) (one_le_pow₀ di)
  have fa : |sheetFactor τ i| = τ := sheetFactor_abs ht.le i
  have small₁ : |sheetFactor τ i| ≤ Q*r^2 := by
    rw [fa]
    have h₁ := pow_le_pow_left₀ (by positivity) r₂ 2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1/β^2*d⁻¹^20)
    have h₃ : 1/β^2*d⁻¹^20*(β*d^10*ρ)^2 = τ := by rw [← ρ2]; field_simp
    rw [h₃] at h₂
    have h₄ : 0 ≤ d⁻¹^20*r^2 := by positivity
    calc τ ≤ _ := h₂
      _ ≤ Q*r^2 := by unfold Q; linarith
  have small₂ : |sheetFactor τ i| *M ≤ ε₁*r := by
    rw [fa,← ρ2]
    have h₁ := mul_le_mul_of_nonneg_left e₃ hρ.le
    have h₂ := mul_le_mul_of_nonneg_left r₂ hε₁.le
    linarith
  obtain ⟨est,reg⟩ := main A src hx top (by linarith : 4*r ≤ 1) sep hr (r₁.trans k₁) le_rfl hlog hM hQ small₁ small₂
  have near (y : Plane) (hy : y ∈ upperHalf (Real.artanh c) ∩ closedBall x r) :
      ‖X-E (cylinderPoint (Real.artanh c) y)‖ ≤ κ₀*K*R X := by
    have val (y : Plane) (hy : y ∈ upperHalf (Real.artanh c) ∩ closedBall x r) :
        E (cylinderPoint (Real.artanh c) y) = auxSheet c (sheetFactor τ i • StripJacobi.translated d A) y :=
      outerSheet_lift _ _ hy.1 (by
        rw [doublingSheets_factor]
        exact (reg y hy).2.self_of_nhdsWithin hy.1)
    have hxT : x ∈ upperHalf (Real.artanh c) ∩ closedBall x r := ⟨hx,mem_closedBall_self hr.le⟩
    have h := (est.2.1 x hxT y hy).2
    rw [← val x hxT,← val y hy,ex] at h
    have h₂ : dist x y ≤ r := mem_closedBall'.mp hy.2
    refine h.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K*l)
    calc _ ≤ K*l*r := h₃
      _ = κ₀*K*R X := by rw [mul_assoc,lr]; ring
  have height (y : Plane) (hy : y ∈ upperHalf (Real.artanh c) ∩ closedBall x r) : |y.1-(q.1 : ℝ)| ≤ r :=
    (le_max_left _ _).trans (mem_closedBall.mp hy.2)
  have clear (y : Plane) (hy : y ∈ upperHalf (Real.artanh c) ∩ closedBall x r) :
      doublingCleared A τ d i (3/2) (81/20) (cylinderPoint (Real.artanh c) y) := by
    intro e
    set p := cylinderPoint (Real.artanh c) y with ep
    have p1 : (p.1 : ℝ) = y.1 := by rw [ep,cylinderPoint_eq hy.1]
    have ny := near y hy
    have base : ‖annulusCylinderPosition c p-annulusCylinderPosition c q‖ ≤ 14*(κ₀*R X) := by
      have h₁ := separation_lipschitz q hy.1 hx
      rw [ex] at h₁
      have z : cylinderPoleChordSeparation q q = 0 := by
        unfold cylinderPoleChordSeparation
        rw [sub_self,sub_self,abs_zero,angleChord_zero,add_zero]
      have h₂ := (abs_le.mp h₁).2
      rw [z,sub_zero] at h₂
      have h₃ : dist y x ≤ r := mem_closedBall.mp hy.2
      have sym : cylinderPoleChordSeparation p q = cylinderPoleChordSeparation q p := by
        unfold cylinderPoleChordSeparation
        rw [abs_sub_comm]
        congr 1
        obtain ⟨u,hu⟩ := Quotient.exists_rep q.2
        obtain ⟨v,hv⟩ := Quotient.exists_rep p.2
        rw [← hu,← hv]
        exact angleChord_lift_sub_symmetric u v
      have h₄ := pole_chord_upper hc.1 hc.2 hc2 p q (by rw [sym]; linarith)
      rw [sym] at h₄
      change dist _ _ ≤ 7*(l*_) at h₄
      rw [dist_eq_norm] at h₄
      have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (by linarith : _ ≤ 2*r)) l0.le
      linarith
    have cd := abs_le.mp ((abs_norm_sub_norm_le (annulusCylinderPosition c p-centrePoint A e)
      (annulusCylinderPosition c q-centrePoint A e)).trans
        (show _ ≤ 14*(κ₀*R X) by rw [sub_sub_sub_cancel_right]; exact base))
    rw [← centreDistance_norm,← centreDistance_norm] at cd
    have ds := abs_le.mp (set.distance i hb (by linarith) e)
    change _ ≤ ‖X-centrePoint A e‖-_ ∧ ‖X-centrePoint A e‖-_ ≤ _ at ds
    obtain ⟨g₁,_⟩ := hR.2.2 i q qmem
    by_cases hj : ‖X-centrePoint A e‖ ≤ δ
    · obtain ⟨a₁,a₂,a₃⟩ := g₁ e hj
      change R X = centreRadius A e X at a₁
      change ‖X-centrePoint A e‖/8 ≤ R X at a₂
      change R X ≤ 2*‖X-centrePoint A e‖ at a₃
      have h₂ := (hq e).1
      have cr : 41/10*ρ ≤ centreRadius A e X := by
        by_cases h : centreDistance (seamPole A e) q ≤ 40*ρ
        · exact (hq e).2 h
        · push Not at h
          rw [← a₁]
          linarith
      have kR := mul_le_mul_of_nonneg_right k₃ R0.le
      refine ⟨by linarith,fun _ => ?_⟩
      have kK := mul_le_mul_of_nonneg_right k₄ R0.le
      have t := norm_sub_le_norm_sub_add_norm_sub (E p) X (centrePoint A e)
      rw [norm_sub_rev _ X] at t
      have lr' := (abs_le.mp (rad hc.1 hc.2 A e X (E p) (by linarith) (by linarith)).2).2
      have h₃ := mul_le_mul_of_nonneg_left ny hL₄
      have h₄ := mul_le_mul_of_nonneg_right k₅ R0.le
      change 81/20*ρ ≤ centreRadius A e (E p)
      linarith
    · push Not at hj
      have far : 40*ρ < centreDistance (seamPole A e) p := by
        by_cases hl : (q.1 : ℝ) ≤ realizationCriticalHeight d+5/4
        · have h₁ := mul_le_mul_of_nonneg_left (R₃ hl) hκ₀.le
          have h₂ := mul_le_mul_of_nonneg_right k₃ hδ.le
          linarith
        · push Not at hl
          have h5 := ambient_chord_lower hn (seamPole A e) p
          have h6 : |(p.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) p :=
            le_add_of_nonneg_right (norm_nonneg _)
          have h7 := (le_abs_self _).trans (h6.trans h5)
          rw [p1] at h7
          change _ ≤ 8*centreDistance (seamPole A e) p at h7
          linarith [(abs_le.mp (height y hy)).1,set.top e]
      exact ⟨by linarith,fun h => absurd h (not_le.mpr far)⟩
  have low (y : Plane) (hy : y ∈ upperHalf (Real.artanh c) ∩ closedBall x r) :
      ((cylinderPoint (Real.artanh c) y).1 : ℝ) < realizationCriticalHeight d+3 := by
    rw [cylinderPoint_eq hy.1]
    linarith [(abs_le.mp (height y hy)).2]
  have M0 : 0 < M := by linarith
  have res := field_sheet_source (K₁ := K₁) (κ := 1/(8*K^2*K₁)) hc.1 hc.2 est hν hH
    (cut := verticalSheets A τ d i) (sheet_closedEmbedding set.family i).isEmbedding
    (fun Y hY => .inl (mem_iUnion.mpr ⟨i,hY⟩)) ha ha1 (by positivity) hr l0 hK hx
    (R := R) (fun y hy => by
      obtain ⟨n₁,n₂⟩ := set.nhds hc.1 hc.2 hρ (by linarith) (clear y hy) (low y hy)
      refine ⟨(reg y hy).1,?_,n₁,n₂⟩
      filter_upwards [(reg y hy).2] with z hz
      rw [doublingSheets_factor]
      exact hz) hK₁ (by field_simp; norm_num) (by positivity) (by rw [ex]; exact R0) (by
      rw [ex]
      change R X ≤ K₁*(l*r)
      rw [lr]
      have : (1/κ₀)*(κ₀*R X) = R X := by field_simp
      have := mul_nonneg (by linarith : 0 ≤ K₃) (mul_nonneg hκ₀.le R0.le)
      unfold K₁
      linarith) (fun y hy => by
      rw [ex]
      have cy := clear y hy
      have my : cylinderPoint (Real.artanh c) y ∈ verticalSheets A τ d i :=
        mem_of_mem_nhds (set.nhds hc.1 hc.2 hρ (by linarith) cy (low y hy)).1
      have py : ((cylinderPoint (Real.artanh c) y).1 : ℝ) = y.1 := by rw [cylinderPoint_eq hy.1]
      have h := lipR hc.1 hc.2 hn N set.top hR i q qmem _ my (by rw [py]; linarith [height y hy])
      refine h.trans ?_
      rw [py]
      have h₁ : |y.1-(q.1 : ℝ)| ≤ dist x y := by
        rw [abs_sub_comm]
        exact le_max_left _ _
      have h₂ : K₃ ≤ K₁ := by unfold K₁; linarith [show 0 < 1/κ₀ by positivity]
      exact mul_le_mul h₂ (add_le_add_right (mul_le_mul_of_nonneg_left h₁ l0.le) _) (by positivity) (by linarith))
  rw [ex] at res
  refine ⟨R0,res.mono R0 le_rfl ?_⟩
  have t2 : (sheetFactor τ i)^2 = τ^2 := by rw [← sq_abs,fa]
  rw [t2]
  have h₁ : 4*K^2*K₁*(3*(4*K*K₁)^2*(C₁*Q*τ^2*M^3)) = C₅*d⁻¹^20*(τ^2*M^3) := by unfold C₅ Q; ring
  rw [h₁]
  have : 0 ≤ C₁*L*d⁻¹^20*(τ^2*M^3) := by positivity
  linarith

end SteklovLean.Realization.Finite.StackOuter
