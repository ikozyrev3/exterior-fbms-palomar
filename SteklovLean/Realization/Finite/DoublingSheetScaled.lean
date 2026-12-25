module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.DoublingSheetCases
public import SteklovLean.Realization.Finite.DoublingSheetPoint
public import SteklovLean.Realization.Finite.EndGraphScale
public import SteklovLean.Realization.Finite.GraphScale
public import SteklovLean.Realization.Finite.SheetSecond

@[expose] public section

/-!
# The sheets of a doubling have bounded geometry

`doubling_sheet_scaled`: at the points of the sheets with `t ≤ T+2` outside the seams there is a chart of the doubling with
a constant which does not depend on `d`, at the scale `R`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature AnnulusGraph InitialError FieldChord ScaledHolder FreeBoundary
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- **The sheets of a doubling below the ends, outside the seams.** -/
theorem doubling_sheet_scaled {δ L : ℝ} (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) (hL : 0 ≤ L) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M : ℝ} {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ}
        {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ ε → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M →
      Real.sqrt τ*M ≤ ε*d^10 → doublingSetting A τ d P → nearCentres A τ d → doublingScale A τ d δ P s R →
      ∀ i, ∀ q ∈ verticalSheets A τ d i, (q.1 : ℝ) ≤ realizationCriticalHeight d+2 →
      (∀ e, centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ →
        4*Real.sqrt τ < centreRadius A e (outerSheet c (doublingSheets τ d A i) q)) →
      ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = outerSheet c (doublingSheets τ d A i) q ∧
        chartScale Φ y (R (outerSheet c (doublingSheets τ d A i) q)) C := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ha1 : (1/2:ℝ) < 1 := by norm_num
  obtain ⟨r₀,ε₁,C₁,K,hr₀,hr₁,hε₁,hC₁,hK,main⟩ := doubling_patch (I := U) (J := V) ha ha1
  obtain ⟨ρ₂,ε₂,K₂,hρ₂,hε₂,hK₂,second⟩ := aux_second ha ha1
  obtain ⟨C₂,hC₂,hold⟩ := region_holder (I := U) (J := V) 2 ha ha1
  let Λ := Real.exp (Real.artanh (Real.sqrt (1/2))+2)
  have hΛ : 0 < Λ := Real.exp_pos _
  let κ₀ := min (r₀/2) (min (1/1000) (ρ₂/4))
  have hκ₀ : 0 < κ₀ := by unfold κ₀; positivity
  have k₁ : 2*κ₀ ≤ r₀ := by linarith [min_le_left (r₀/2) (min (1/1000) (ρ₂/4))]
  have k₃ : κ₀ ≤ 1/1000 := (min_le_right _ _).trans (min_le_left _ _)
  have k₂ : 4*κ₀ ≤ ρ₂ := by linarith [(min_le_right (r₀/2) (min (1/1000) (ρ₂/4))).trans (min_le_right _ _)]
  let β := κ₀/(16*Λ)
  have hβ : 0 < β := by unfold β; positivity
  let ε₃ := min ε₁ ε₂
  have hε₃ : 0 < ε₃ := lt_min hε₁ hε₂
  refine ⟨K+K₂/κ₀+(C₁+C₂)*L,min (δ/1000) (min (1/10000000) (min (ε₃*β) β)),by positivity,by positivity,?_⟩
  filter_upwards [main,hold,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d main hold hd hd1
  change 0 < d at hd
  intro c A src hm τ M P s R ht hε hM hCM hsm set N hR i q qmem top far
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  set ρ := Real.sqrt τ with eρ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ^2 = τ := Real.sq_sqrt ht.le
  have e₁ : 1000*ρ ≤ δ := by linarith [hε.trans (min_le_left _ _)]
  have e₂ : ρ ≤ 1/10000000 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d10 : 0 < d^10 := by positivity
  have e₃ : ρ*M ≤ ε₃*β*d^10 := hsm.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) d10.le)
  have e₄ : ρ ≤ β*d^10 := (le_mul_of_one_le_right hρ.le hM).trans (hsm.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) d10.le))
  let E := outerSheet c (doublingSheets τ d A i)
  set X := E q with eX
  obtain ⟨R₁,R₂,R₃⟩ := doublingScale_bounds hc.1 hc.2 hc2 hn hδ hδ1 ht (by linarith) N set.top hR i qmem
  change ρ/16 ≤ R X at R₁
  change R X ≤ _ at R₂
  have R0 : 0 < R X := by linarith
  set l := annulusRadius c q.1 with el
  have l0 : 0 < l := annulusRadius_pos hc.1 hc.2 _
  have l1 : 1/2 ≤ l := hc2.trans (annulusRadius_ge_boundary_radius hc.1 hc.2 q.1.2)
  have lup : l ≤ Λ*d⁻¹^10 :=
    (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl q.1.property (by
      have h := top
      unfold realizationCriticalHeight at h
      rwa [one_div] at h)).2.1
  let r := κ₀*R X/l
  have hr : 0 < r := by positivity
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
    have lr : l*r = κ₀*R X := by unfold r; field_simp
    refine le_of_mul_le_mul_left ?_ l0
    linarith
  have mA := mass_nonneg A
  have hlog : (C₁+C₂)*mass A*(d⁻¹+|Real.log (4*r)|) ≤ M := by
    have h₁ : |Real.log (4*r)| ≤ |Real.log τ| := by
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith)),
        abs_of_nonpos (Real.log_nonpos ht.le (by linarith))]
      exact neg_le_neg (Real.log_le_log ht (by linarith))
    have h₂ : 0 ≤ d⁻¹+|Real.log τ| := by positivity
    have h₃ : (C₁+C₂)*mass A ≤ (C₁+C₂)*L := mul_le_mul_of_nonneg_left hm (by linarith)
    have h₄ := mul_nonneg (by positivity : 0 ≤ K+K₂/κ₀) h₂
    calc _ ≤ (C₁+C₂)*L*(d⁻¹+|Real.log τ|) := mul_le_mul h₃ (by linarith) (by positivity) (by positivity)
      _ ≤ (K+K₂/κ₀+(C₁+C₂)*L)*(d⁻¹+|Real.log τ|) := by linarith
      _ ≤ M := hCM
  have log0 : 0 ≤ mass A*(d⁻¹+|Real.log (4*r)|) := by positivity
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
  have small₂ : |sheetFactor τ i| *M ≤ ε₃*r := by
    rw [fa,← ρ2]
    have h₁ := mul_le_mul_of_nonneg_left e₃ hρ.le
    have h₂ := mul_le_mul_of_nonneg_left r₂ hε₃.le
    linarith
  obtain ⟨est,reg⟩ := main A src hx top (by linarith : 4*r ≤ 1) sep hr (r₁.trans k₁) le_rfl
    (by linarith [mul_nonneg hC₂.le log0]) hM hQ small₁
    (small₂.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))
  let Ψ := auxSheet c (sheetFactor τ i • StripJacobi.translated d A)
  obtain ⟨ho,hv,hT,hb,hdi,hxT⟩ := half_ball hr hx
  have smooth : ContDiffAt ℝ 2 Ψ x := (est.1 x hxT).2.1
  -- the second derivative
  have reg' : interior (upperHalf (Real.artanh c) ∩ closedBall x r) ⊆ chordRegion A (4*r) := by
    intro y hy
    obtain ⟨y₁,y₂⟩ := interior_subset hy
    have y₃ : |y.1-x.1| ≤ r := (le_max_left _ _).trans (mem_closedBall.mp y₂)
    refine ⟨y₁,?_,fun e => ?_⟩
    · have : x.1 ≤ realizationCriticalHeight d+2 := top
      linarith [(abs_le.mp y₃).2]
    · have h := (abs_le.mp (separation_lipschitz (seamPole A e) hx y₁)).2
      have h₁ : dist x y ≤ r := mem_closedBall'.mp y₂
      linarith [sep e]
  obtain ⟨mem,nor⟩ := hold A src (4*r) r hr (by linarith) (by linarith) _ ho hv reg' hdi
  have hu : ContDiffAt ℝ 2 (StripJacobi.translated d A) x := by
    have a0 : sheetFactor τ i ≠ 0 := by
      intro h
      rw [h,abs_zero] at fa
      exact ht.ne fa
    have h := (reg x hxT).1.const_smul (sheetFactor τ i)⁻¹
    have e : (fun y => (sheetFactor τ i)⁻¹ • (sheetFactor τ i • StripJacobi.translated d A) y) =
        StripJacobi.translated d A := by
      funext y
      exact inv_smul_smul₀ a0 _
    rwa [e] at h
  have two : ‖iteratedFDeriv ℝ 2 Ψ x‖ ≤ K₂*(l/r) :=
    second hc.1 hc.2 hx l1 ho hv (hb.trans (ball_subset_ball (by linarith))) (hT hxT) hdi (by linarith) mem
      (nor.trans (by linarith [mul_nonneg hC₁.le log0])) hu
      (small₂.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)) smooth
  have one (v : Plane) : l/K*‖v‖ ≤ ‖fderiv ℝ Ψ x v‖ ∧ ‖fderiv ℝ Ψ x v‖ ≤ K*l*‖v‖ :=
    ⟨half_deriv_lower hr hx (smooth.differentiableAt (by norm_num)) (fun y hy => (est.2.1 y hy x hxT).1) v,
      half_deriv_upper hr hx (smooth.differentiableAt (by norm_num)) (fun y hy => (est.2.1 y hy x hxT).2) v⟩
  -- the chart
  have ev : ∀ᶠ z in 𝓝[upperHalf (Real.artanh c)] x, Ψ z = E (cylinderPoint (Real.artanh c) z) := by
    filter_upwards [(reg x hxT).2,self_mem_nhdsWithin] with z hz hz'
    exact (outerSheet_lift _ _ hz' (by rw [doublingSheets_factor]; exact hz)).symm
  have nb := set.nhds_of_gt hc.1 hc.2 hρ (by linarith) (q := q) (i := i) (fun e => ⟨by
    by_contra! h
    have h₁ := far e (by linarith)
    have h₂ := (abs_le.mp (set.distance i qmem.1 (by linarith) e)).2
    change ‖X-centrePoint A e‖-_ ≤ _ at h₂
    have h₃ := centreRadius_upper hc.1 hc.2 A e (X := X) (by linarith)
    linarith,far e⟩) (by linarith)
  have inj : Injective (fderiv ℝ Ψ x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := (one v).1
    rw [hv,norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by positivity))
  have ch : surfaceChart (doublingSurface A τ d P) Ψ (upperHalf (Real.artanh c)) x :=
    ⟨smooth,inj,upperHalf_convex _,upperHalf_fat _,hx,
      sheet_nhds (sheet_closedEmbedding set.family i).isEmbedding hx (by rw [ex]; exact nb.1)
        (fun Y hY => .inl (mem_iUnion.mpr ⟨i,hY⟩)) (by rw [ex]; exact nb.2) ev⟩
  have ho' : 0 < R X/l := by positivity
  obtain ⟨j₀,j₁,j₂⟩ := rescaled_jet (R X/l) smooth
  have C0 : 0 < K+K₂/κ₀+(C₁+C₂)*L := by positivity
  have CK : K ≤ K+K₂/κ₀+(C₁+C₂)*L := by linarith [show 0 ≤ K₂/κ₀ by positivity,show 0 ≤ (C₁+C₂)*L by positivity]
  have CK' : K₂/κ₀ ≤ K+K₂/κ₀+(C₁+C₂)*L := by linarith [show 0 ≤ (C₁+C₂)*L by positivity]
  have K0 : 0 < K := by linarith
  refine ⟨_,_,0,ch.rescale ho',?_,j₀,fun v => ?_,fun v => ?_,fun v w => ?_⟩
  · change Ψ (x+(R X/l) • (0:Plane)) = X
    rw [smul_zero,add_zero,ev.self_of_nhdsWithin hx,ex]
  · rw [j₁,norm_smul,Real.norm_eq_abs,abs_of_pos ho']
    have h₁ := mul_le_mul_of_nonneg_left (one v).1 ho'.le
    have h₂ : R X/l*(l/K*‖v‖) = R X/K*‖v‖ := by field_simp
    rw [h₂] at h₁
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left R0.le K0 CK) (norm_nonneg v)).trans h₁
  · rw [j₁,norm_smul,Real.norm_eq_abs,abs_of_pos ho']
    have h₁ := mul_le_mul_of_nonneg_left (one v).2 ho'.le
    have h₂ : R X/l*(K*l*‖v‖) = K*R X*‖v‖ := by field_simp
    rw [h₂] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CK R0.le) (norm_nonneg v))
  · rw [j₂,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ho']
    have h₀ : ‖fderiv ℝ (fderiv ℝ Ψ) x v w‖ ≤ K₂*(l/r)*(‖v‖*‖w‖) := by
      have h := ((fderiv ℝ (fderiv ℝ Ψ) x).le_opNorm₂ v w)
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] at h
      rw [mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right two (by positivity))
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ ho'.le) ho'.le
    have h₂ : R X/l*(R X/l*(K₂*(l/r)*(‖v‖*‖w‖))) = K₂/κ₀*R X*(‖v‖*‖w‖) := by unfold r; field_simp
    rw [h₂] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CK' R0.le) (by positivity))

end SteklovLean.Realization.Finite.StackOuter
