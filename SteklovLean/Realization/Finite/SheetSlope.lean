module

public import SteklovLean.Realization.Finite.DoublingFreeBoundary
public import SteklovLean.Realization.Finite.SheetPointJet

@[expose] public section

/-!
# The normal part of the position vector on the sheets of a doubling

`doubling_sheet_slope`: at the points of the sheets with `t ≤ T+2` outside the seams, `|⟨X,N⟩| ≤ C(1+1/R)(|X|-1)`. Let `r` be
the radius of the patch in the parameters. If the height above the edge is at most `θr`, the curve of `curve_slope` is the
segment to the edge, and `|X|-1` grows linearly along it. Otherwise `|X|-1` is at least a multiple of `r`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature AnnulusGraph InitialError FieldChord ScaledHolder FreeBoundary
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- **The sheets of a doubling below the ends, outside the seams**, at bounded radius of the annulus. -/
theorem doubling_sheet_slope {δ L : ℝ} (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) (hL : 0 ≤ L) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      mass A ≤ L → ∀ {τ M : ℝ} {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ}
        {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ ε → 1 ≤ M → C*(d⁻¹+|Real.log τ|) ≤ M →
      Real.sqrt τ*M ≤ ε → doublingSetting A τ d P → nearCentres A τ d → doublingScale A τ d δ P s R →
      freeBoundary (doublingSurface A τ d P) →
      ∀ i, ∀ q ∈ verticalSheets A τ d i, (q.1 : ℝ) ≤ realizationCriticalHeight d+2 →
      (∀ e, centreDistance (seamPole A e) q ≤ 40*Real.sqrt τ →
        4*Real.sqrt τ < centreRadius A e (outerSheet c (doublingSheets τ d A i) q)) → annulusRadius c q.1 ≤ 8 →
      slopeAt (doublingSurface A τ d P) (outerSheet c (doublingSheets τ d A i) q)
        (C*(1+1/R (outerSheet c (doublingSheets τ d A i) q))) := by
  obtain ⟨r₀,ε₁,K,C₁,hr₀,hr₁,hε₁,hK,hC₁,jet⟩ := sheet_point_jet (U := U) (V := V)
  obtain ⟨ε₂,hε₂,position⟩ := sheet_position
  obtain ⟨ε₃,hε₃,sphere⟩ := sphere_endpoint
  obtain ⟨δ₄,C₄,hδ₄,hC₄,disp⟩ := endpoint_displacement
  let θ := 1/(64*K)
  have K0 : 0 < K := by linarith
  have hθ : 0 < θ := by unfold θ; positivity
  have θ1 : θ ≤ 1 := by unfold θ; rw [div_le_one (by positivity)]; linarith
  have θK : K*θ = 1/64 := by unfold θ; field_simp
  let κ := min (r₀/2) (1/1000)
  have hκ : 0 < κ := by unfold κ; positivity
  have κ₁ : 2*κ ≤ r₀ := by linarith [min_le_left (r₀/2) (1/1000)]
  have κ₂ : κ ≤ 1/1000 := min_le_right _ _
  let η := min ε₁ (min (ε₂/2) (min (ε₃/2) (min δ₄ (θ/(48*C₄)))))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨η₁,η₂,η₃,η₄,η₅⟩ : η ≤ ε₁ ∧ η ≤ ε₂/2 ∧ η ≤ ε₃/2 ∧ η ≤ δ₄ ∧ η ≤ θ/(48*C₄) := by
    have h : η ≤ min ε₁ (min (ε₂/2) (min (ε₃/2) (min δ₄ (θ/(48*C₄))))) := le_rfl
    simpa only [le_min_iff] using h
  have η₆ : C₄*η ≤ θ/48 := by
    have := mul_le_mul_of_nonneg_left η₅ hC₄.le
    rwa [show C₄*(θ/(48*C₄)) = θ/48 by field_simp] at this
  let C₅ := 256*K+48/θ+1
  have hC₅ : 0 < C₅ := by unfold C₅; positivity
  refine ⟨C₅*(8/κ)+C₁*L,min δ (min (1/10000000) (min (κ/128) (η*κ/128))),by positivity,by positivity,?_⟩
  filter_upwards [jet,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d jet hd hd1
  change 0 < d at hd
  intro c A src hm τ M P s R ht hε hM hCM hsm set' N hR free i q qmem top far l8
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  set ρ := Real.sqrt τ with eρ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨e₁,e₂,e₃,_⟩ : ρ ≤ δ ∧ ρ ≤ 1/10000000 ∧ ρ ≤ κ/128 ∧ ρ ≤ η*κ/128 := by simpa only [le_min_iff] using hε
  have e₄ : ρ*M ≤ η*κ/128 := hsm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let a₀ := Real.artanh c
  let E := outerSheet c (doublingSheets τ d A i)
  set X := E q with eX
  obtain ⟨R₁,R₂,_⟩ := doublingScale_bounds hc.1 hc.2 hc2 hn hδ hδ1 ht e₁ N set'.top hR i qmem
  change ρ/16 ≤ R X at R₁
  change R X ≤ _ at R₂
  have R0 : 0 < R X := by linarith
  set l := annulusRadius c q.1 with el
  have l1 : 1/2 ≤ l := hc2.trans (annulusRadius_ge_boundary_radius hc.1 hc.2 q.1.2)
  have l0 : 0 < l := by linarith
  let r := κ*R X/l
  have hr : 0 < r := by positivity
  have r₁ : r ≤ 2*κ := by
    unfold r
    rw [div_le_iff₀ l0]
    linarith [mul_le_mul_of_nonneg_left R₂ hκ.le]
  have r₂ : κ*R X/8 ≤ r := div_le_div_of_nonneg_left (by positivity) l0 l8
  have r₃ : κ*ρ/128 ≤ r := by linarith [mul_le_mul_of_nonneg_left R₁ hκ.le]
  have r₄ : τ ≤ r := by
    rw [← ρ2]
    linarith [mul_le_mul_of_nonneg_right e₃ hρ.le]
  have r1 : r ≤ 1 := by linarith
  have invr : 1/r ≤ 8/κ*(1/R X) := by
    rw [div_mul_div_comm,mul_one]
    rw [div_le_div_iff₀ hr (by positivity)]
    linarith
  let a := sheetFactor τ i
  have fa : |a| = τ := sheetFactor_abs ht.le i
  have small : |a| *M ≤ η*r := by
    rw [fa,← ρ2]
    have h₁ := mul_le_mul_of_nonneg_left e₄ hρ.le
    have h₂ := mul_le_mul_of_nonneg_left r₃ hη.le
    linarith
  have small' : |a| *M ≤ η := small.trans (mul_le_of_le_one_right hη.le r1)
  have hlog : C₁*mass A*(d⁻¹+|Real.log (4*r)|) ≤ M := by
    have h₁ : |Real.log (4*r)| ≤ |Real.log τ| := by
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith)),
        abs_of_nonpos (Real.log_nonpos ht.le (by linarith))]
      exact neg_le_neg (Real.log_le_log ht (by linarith))
    have h₂ : 0 ≤ d⁻¹+|Real.log τ| := by positivity
    calc _ ≤ C₁*L*(d⁻¹+|Real.log τ|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm hC₁.le) (by linarith) (by positivity) (by positivity)
      _ ≤ (C₅*(8/κ)+C₁*L)*(d⁻¹+|Real.log τ|) :=
          mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C₅*(8/κ) by positivity]) h₂
      _ ≤ M := hCM
  let φ := Real.Angle.toReal q.2
  let x : Plane := (q.1,φ)
  have hx : x ∈ upperHalf a₀ := q.1.2
  have ex : cylinderPoint a₀ x = q := by
    rw [cylinderPoint_eq hx]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  have sep (e) : 10*r ≤ cylinderPoleChordSeparation (seamPole A e) (cylinderPoint a₀ x) := by
    rw [ex]
    have h := doublingScale_separation hc.1 hc.2 hc2 hn hδ hδ1 ht e₁ N set'.top hR i qmem e
    change R X ≤ 44*(l*_) at h
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 10*κ)
    have σ0 : 0 ≤ cylinderPoleChordSeparation (seamPole A e) q := add_nonneg (abs_nonneg _) (norm_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right (by linarith : 440*κ ≤ 1) (mul_nonneg l0.le σ0)
    have lr : l*r = κ*R X := by unfold r; field_simp
    refine le_of_mul_le_mul_left ?_ l0
    linarith
  let f := a • StripJacobi.translated d A
  let Ψ := auxSheet c f
  -- the estimates at the points close to `x` and below it
  have point {y : Plane} (hy : y ∈ upperHalf a₀) (yx : y.1 ≤ x.1) (dy : dist x y ≤ r) :
      ContDiffAt ℝ 2 Ψ y ∧ (∀ v, ‖fderiv ℝ Ψ y v‖ ≤ 8*K*‖v‖) ∧
      (∀ v w, r*‖fderiv ℝ (fderiv ℝ Ψ) y v w‖ ≤ 8*K*(‖v‖*‖w‖)) ∧
      (∀ᶠ z in 𝓝[upperHalf a₀] y, Ψ z = E (cylinderPoint a₀ z)) ∧ |f y| ≤ η*r ∧ |f y| ≤ η ∧
        doublingSheets τ d A i (cylinderPoint a₀ y) = f y := by
    obtain ⟨j₁,j₂,j₃,j₄,j₅⟩ := jet A src hy (yx.trans top) hr (r₁.trans κ₁) (fun e => by
      have := (abs_le.mp (separation_lipschitz (seamPole A e) hx hy)).2
      linarith [sep e]) hlog hM (small.trans (mul_le_mul_of_nonneg_right η₁ hr.le))
    have a0 : 0 ≤ a₀ := Real.artanh_nonneg hc.1.le
    have ly : annulusRadius c y.1 ≤ 8 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ neckScale c)) l8
      have hy' : a₀ ≤ y.1 := hy
      rw [Real.cosh_le_cosh,abs_of_nonneg (a0.trans hy'),abs_of_nonneg (a0.trans hx)]
      exact yx
    have k : K*annulusRadius c y.1 ≤ 8*K := by linarith [mul_le_mul_of_nonneg_left ly K0.le]
    refine ⟨j₁,fun v => (j₂ v).trans (mul_le_mul_of_nonneg_right k (norm_nonneg v)),
      fun v w => (j₃ v w).trans (mul_le_mul_of_nonneg_right k (by positivity)),?_,j₅.trans small,j₅.trans small',?_⟩
    · filter_upwards [j₄,self_mem_nhdsWithin] with z hz hz'
      exact (outerSheet_lift _ _ hz' (by rw [doublingSheets_factor]; exact hz)).symm
    · rw [doublingSheets_factor]
      exact j₄.self_of_nhdsWithin hy
  let T := x.1-a₀
  have T0 : 0 ≤ T := sub_nonneg.mpr hx
  obtain ⟨_,_,_,evx,fx,fx',_⟩ := point hx le_rfl (by rw [dist_self]; exact hr.le)
  have Xx : X = Ψ x := by
    have := evx.self_of_nhdsWithin hx
    rw [ex] at this
    exact this.symm
  -- both cases give a constant of the form `C₅(1+1/r)`
  suffices key : slopeAt (doublingSurface A τ d P) X (C₅*(1+1/r)) ∧ 1 ≤ ‖X‖ by
    refine key.1.le key.2 ?_
    have k1 : 1 ≤ 8/κ := by rw [le_div_iff₀ hκ]; linarith
    have h₁ : 1+1/r ≤ 8/κ*(1+1/R X) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hC₅.le
    have h₃ : 0 ≤ C₁*L*(1+1/R X) := by positivity
    linarith
  have ir : 0 < 1/r := by positivity
  rcases le_total (θ*r) T with big | near
  · -- far from the sphere
    have W := annulus_growth (φ := φ) hc.1 hc.2 hn (by positivity : 0 ≤ θ*r) ((mul_le_of_le_one_left hr.le θ1).trans r1) big
    have hN : ‖annulusNormal x.1 φ‖ = 1 := by
      have h : ⟪annulusNormal x.1 φ,annulusNormal x.1 φ⟫ = 1 := annulusNormal_unit _ _
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (annulusNormal x.1 φ)]
    have D := disp (annulusPosition c x.1 φ) (annulusNormal x.1 φ) (f x) (by linarith [show 0 ≤ θ*r by positivity]) hN
      (fx'.trans η₄)
    have D' : ‖Ψ x-annulusPosition c x.1 φ‖ ≤ θ*r/48 := by
      refine D.trans ((mul_le_mul_of_nonneg_left fx hC₄.le).trans ?_)
      have := mul_le_mul_of_nonneg_right η₆ hr.le
      linarith
    have low : θ*r/48 ≤ ‖X‖-1 := by
      rw [Xx]
      have := norm_sub_norm_le (annulusPosition c x.1 φ) (Ψ x)
      rw [norm_sub_rev] at this
      linarith
    have k0 : 0 < θ*r/48 := by positivity
    refine ⟨(slopeAt_of_far k0 low).le (by linarith) ?_,by linarith⟩
    have h₁ : 1/(θ*r/48) = 48/θ*(1/r) := by field_simp
    rw [h₁]
    have h₂ : 0 ≤ 256*K*(1/r) := by positivity
    have h₃ : 0 ≤ 48/θ := by positivity
    unfold C₅
    linarith
  -- close to the sphere: the segment to the edge
  have rT : T ≤ r := near.trans (mul_le_of_le_one_left hr.le θ1)
  let p : Plane := (a₀,φ)
  let v : Plane := (1,0)
  have nv : ‖v‖ = 1 := by simp [v,Prod.norm_def]
  have pt (s : ℝ) : p+s • v = (a₀+s,φ) := by ext <;> simp [p,v]
  have ptT : p+T • v = x := by
    rw [pt]
    exact Prod.ext (show a₀+(x.1-a₀) = x.1 by ring) rfl
  have pt0 : p+(0:ℝ) • v = p := by simp
  have seg {s : ℝ} (hs : s ∈ Icc 0 T) := point (y := p+s • v) (by rw [pt]; change a₀ ≤ a₀+s; linarith [hs.1])
    (by rw [pt]; change a₀+s ≤ x.1; linarith [hs.2,show T = x.1-a₀ from rfl]) (by
      rw [← ptT,dist_eq_norm,show p+T • v-(p+s • v) = (T-s) • v from
        (add_sub_add_left_eq_sub _ _ _).trans (sub_smul T s v).symm,norm_smul,nv,mul_one,
        Real.norm_eq_abs,abs_of_nonneg (by linarith [hs.2])]
      linarith [hs.1])
  obtain ⟨p₁,_,_,p₄,p₅,p₆,p₇⟩ := seg (s := 0) ⟨le_rfl,T0⟩
  rw [pt0] at p₁ p₄ p₅ p₆ p₇
  have hp : p ∈ upperHalf a₀ := le_refl a₀
  have n0 : ‖Ψ p‖ = 1 := sphere hc.1 hc.2 (by linarith : |f p| < ε₃)
  rcases T0.lt_or_eq with T0' | T0'
  swap
  · have : X = Ψ p := by rw [Xx,← ptT,← T0',pt0]
    have nX : ‖X‖ = 1 := by rw [this,n0]
    refine ⟨fun N' hN' _ => ?_,nX.ge⟩
    rw [free X (.inl (mem_iUnion.mpr ⟨i,q,qmem,rfl⟩)) nX N' hN',nX]
    simp
  -- the direction at the start
  let q₀ : HalfCylinder a₀ := boundaryCylinderPoint c q.2
  have lift₀ : cylinderLift q₀ q₀ = p := by
    refine Prod.ext rfl ?_
    change Real.Angle.toReal q.2+Real.Angle.toReal (q.2-q.2) = φ
    rw [sub_self,Real.Angle.toReal_zero,add_zero]
  have q₀p : cylinderPoint a₀ p = q₀ := by
    rw [cylinderPoint_eq hp]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  have rob := sheet_robin (τ := τ) (φ := φ) hd hd1.le A i (fun j hj => by
    have h₁ := (abs_le.mp (separation_lipschitz (seamPole A (.inr j)) hx hp)).2
    have h₂ : dist x p ≤ r := by
      rw [← ptT,dist_eq_norm,add_sub_cancel_left,norm_smul,nv,mul_one,Real.norm_eq_abs,abs_of_nonneg T0]
      exact rT
    have h₃ : cylinderPoleChordSeparation (seamPole A (.inr j)) (cylinderPoint a₀ p) = 0 := by
      have : cylinderPoint a₀ p = seamPole A (.inr j) := by
        rw [cylinderPoint_eq hp]
        exact Prod.ext rfl hj
      rw [this]
      simp [cylinderPoleChordSeparation,angleChord]
    linarith [sep (.inr j)])
  obtain ⟨w₀,hw,dir⟩ := position (f := doublingSheets τ d A i) (q := q₀) hc2 hc.2 rfl
    (by rw [← q₀p,p₇]; linarith) (by
      dsimp only at rob
      rw [lift₀]
      rw [show cylinderPoint (Real.artanh c) (Real.artanh c,φ) = q₀ from q₀p] at rob
      exact rob) (Φ := Ψ) (by rw [lift₀]; exact p₁.differentiableAt (by norm_num)) (by
      rw [lift₀]
      filter_upwards [eventually_nhdsWithin_iff.mp p₄] with z hz h
      rw [hz h,cylinderPoint_eq h])
  rw [lift₀] at dir
  let γ := fun s : ℝ => Ψ (p+s • v)
  have start : HasDerivWithinAt γ (w₀ • γ 0) (Icc 0 T) 0 := by
    have g := (line_jet (Φ := Ψ) (p := p) (v := v) (s := 0) (by rw [pt0]; exact p₁))
    have h := (g.1.differentiableAt (by norm_num)).hasDerivAt
    rw [g.2.1,pt0,dir] at h
    simp only [γ,pt0]
    exact h.hasDerivWithinAt
  have loc : tameCurve γ T (8*K) (8*K/r) := by
    intro s hs
    obtain ⟨j₁,j₂,j₃,_⟩ := seg hs
    obtain ⟨g₀,g₁,g₂⟩ := line_jet j₁
    refine ⟨γ,g₀,.rfl,?_,?_⟩
    · rw [show deriv γ s = _ from g₁]
      have := j₂ v
      rwa [nv,mul_one] at this
    · rw [show deriv (deriv γ) s = _ from g₂,le_div_iff₀ hr]
      have := j₃ v v
      rw [nv,mul_one,mul_one] at this
      linarith
  have mem : ∀ᶠ s in 𝓝[Icc 0 T] T, γ s ∈ doublingSurface A τ d P := by
    have nb := (set'.nhds_of_gt hc.1 hc.2 hρ (by linarith) (q := q) (i := i) (fun e => ⟨by
      by_contra! h
      have h₁ := far e (by linarith)
      have h₂ := (abs_le.mp (set'.distance i qmem.1 (by linarith) e)).2
      change ‖X-centrePoint A e‖-_ ≤ _ at h₂
      have h₃ := centreRadius_upper hc.1 hc.2 A e (X := X) (by linarith)
      linarith,far e⟩) (by linarith)).1
    have cp : Continuous (cylinderPoint a₀) := by
      unfold cylinderPoint
      exact (Continuous.subtype_mk (continuous_const.max continuous_fst) _).prodMk
        ((AddCircle.continuous_mk' (2*Real.pi)).comp continuous_snd)
    have lim : Tendsto (fun s : ℝ => p+s • v) (𝓝[Icc 0 T] T) (𝓝[upperHalf a₀] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have c : Continuous (fun s : ℝ => p+s • v) := by fun_prop
        have := c.continuousAt.tendsto (x := T)
        rw [ptT] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [pt]; change a₀ ≤ a₀+s; linarith [hs.1]
    have nb' : ∀ᶠ z in 𝓝[upperHalf a₀] x, cylinderPoint a₀ z ∈ verticalSheets A τ d i := by
      refine (cp.continuousAt.eventually ?_).filter_mono nhdsWithin_le_nhds
      rw [ex]; exact nb
    filter_upwards [lim.eventually evx,lim.eventually nb'] with s h₁ h₂
    exact .inl (mem_iUnion.mpr ⟨i,_,h₂,h₁.symm⟩)
  have γT : γ T = X := by simp only [γ]; rw [ptT,Xx]
  have γ0 : ‖γ 0‖ = 1 := by simp only [γ]; rw [pt0]; exact n0
  have curv : 8*K/r*T ≤ 1/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    have := mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ 8*K)
    rw [show 8*K*(θ*r) = 8*(K*θ)*r by ring,θK] at this
    linarith
  have grow := curve_growth T0' loc (by linarith) start γ0
  rw [γT] at grow
  have grow' : T/8 ≤ ‖X‖-1 := by
    have h₁ := mul_le_mul_of_nonneg_right curv T0
    have h₂ := mul_le_mul_of_nonneg_right hw T0
    linarith
  refine ⟨fun N' hN' n' => ?_,by linarith⟩
  have main := curve_slope T0' loc (show 0 < w₀ by linarith).ne' start mem (N := N') (by rw [γT]; exact hN') n'
  rw [γT,abs_of_pos (show 0 < w₀ by linarith)] at main
  have b₁ : 8*K/r/w₀ ≤ 32*K*(1/r) := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 32*K*(1/r))
    calc 8*K/r = 32*K*(1/r)*(1/4) := by ring
      _ ≤ _ := this
  refine main.trans ?_
  calc (8*K+8*K/r/w₀)*T ≤ (32*K*(1+1/r))*T := mul_le_mul_of_nonneg_right (by linarith) T0
    _ ≤ (32*K*(1+1/r))*(8*(‖X‖-1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 256*K*(1+1/r)*(‖X‖-1) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith)
      unfold C₅
      linarith [show 0 ≤ 48/θ by positivity]

end SteklovLean.Realization.Finite.StackOuter
