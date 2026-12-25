module

public import SteklovLean.Realization.Embedding.BaseTube
public import SteklovLean.Realization.Embedding.DoublingSameSheet
public import SteklovLean.Realization.Embedding.ParamNormal
public import SteklovLean.Realization.Embedding.TubeLower

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The two outer sheets of a doubling: the tube condition on one sheet with the normal of the surface, and the distance
between the two sheets. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.InitialError
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient
variable {U V : Type} [Fintype U] [Fintype V]

omit [Fintype U] [Fintype V] in
theorem clear_ball {d w : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V} {x y : Plane}
    (hx : x ∈ clearRegion A (2*w)) (hy : Real.artanh (realizationCriticalParameter d) ≤ y.1) (h : 2*dist x y ≤ w) :
    y ∈ clearRegion A w := by
  refine ⟨hy,fun e => ?_⟩
  have lip := (abs_le.mp (separation_lipschitz (seamPole A e) hx.1 hy)).2
  linarith [hx.2 e]

/-- The field of one sheet in the coordinates of the half plane, at the points clear from the centres: it is smooth and
small together with its gradient, relative to the radius of the annulus. -/
theorem doubling_clear {G L κ ε : ℝ} (hG : 0 < G) (hL : 0 < L) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      let w := κ'*d^10*Real.sqrt τ
      (0 < w ∧ w ≤ 1 ∧ τ ≤ w) ∧ ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) →
      (∀ x : Plane, Real.artanh c ≤ x.1 → cylinderPoint (Real.artanh c) x ∈ baseAway A (κ*Real.sqrt τ) →
        x ∈ clearRegion A (2*w)) ∧ ∀ i : Fin 2, ∀ x ∈ clearRegion A w,
        let f := sheetFactor τ i • StripJacobi.translated d A
        outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) x) = auxSheet c f x ∧
        doublingSheets τ d A i (cylinderPoint (Real.artanh c) x) = f x ∧ ContDiffAt ℝ ∞ f x ∧
        |f x| ≤ ε*annulusRadius c x.1 ∧ ‖fderiv ℝ f x‖ ≤ ε*annulusRadius c x.1 := by
  let K₀ := Real.exp (Real.artanh (Real.sqrt (1/2))+2)
  have hK₀ : 1 ≤ K₀ := by
    have : 0 ≤ Real.artanh (Real.sqrt (1/2)) := Real.artanh_nonneg (Real.sqrt_nonneg _)
    exact Real.one_le_exp (by linarith)
  let κ' := κ/(14*K₀)
  have hκ' : 0 < κ' := by positivity
  obtain ⟨H₀,hH₀,jets₀⟩ := clear_jets (U := U) (V := V) 0 hL
  obtain ⟨H₁,hH₁,jets₁⟩ := clear_jets (U := U) (V := V) 1 hL
  let ε' := min 1 (min (ε/H₀) (ε/H₁))
  have hε' : 0 < ε' := by unfold ε'; positivity
  have e₁ : ε' ≤ 1 := min_le_left _ _
  have e₂ : H₀*ε' ≤ ε := by
    have h : ε' ≤ ε/H₀ := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hH₀] at h; linarith
  have e₃ : H₁*ε' ≤ ε := by
    have h : ε' ≤ ε/H₁ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hH₁] at h; linarith
  refine ⟨κ',hκ',?_⟩
  filter_upwards [jets₀,jets₁,doubling_scale hG hκ' hε',waist_eventually_small hG (show 0 < 1/κ by positivity),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d jets₀ jets₁ scale sm₁ hd hd1
  change 0 < d at hd
  intro v hv c τ w
  let ρ := Real.sqrt τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos v d
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc1 : c ≤ 4/5 := critical_le hd hd1
  obtain ⟨w₀,w1,_,small,_⟩ := scale v hv
  change 0 < w at w₀
  change w ≤ 1 at w1
  change τ*(d⁻¹+|Real.log w|) ≤ ε'*w at small
  have s₁ : κ*ρ ≤ 1 := by
    have h : ρ ≤ 1/κ := sm₁ v hv
    rw [le_div_iff₀ hκ] at h; rw [mul_comm]; exact h
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have S0 : 0 ≤ τ*(d⁻¹+|Real.log w|) := by positivity
  have tw : τ ≤ w := by
    have h₁ : τ ≤ τ*(d⁻¹+|Real.log w|) := le_mul_of_one_le_right ht.le (by linarith [abs_nonneg (Real.log w)])
    have h₂ : ε'*w ≤ w := mul_le_of_le_one_left w₀.le e₁
    linarith
  refine ⟨⟨w₀,w1,tw⟩,fun A hp hm top => ⟨fun x hx hxV => ⟨hx,fun j => ?_⟩,fun i x hx => ?_⟩⟩
  · have low := separation_lower hc hc1 (show 0 < κ*ρ by positivity) s₁
      (show 1 ≤ K₀*d⁻¹^10 from one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ di))
      (seamPole A j) (cylinderPoint (Real.artanh c) x) (fun h => ?_) (hxV j)
    · have e : κ*ρ/(7*(K₀*d⁻¹^10)) = 2*w := by
        change κ*ρ/(7*(K₀*d⁻¹^10)) = 2*(κ/(14*K₀)*d^10*ρ)
        field_simp; norm_num
      rwa [e] at low
    · refine (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl
        (cylinderPoint (Real.artanh c) x).1.2 ?_).2.1
      have h' := top j
      unfold realizationCriticalHeight at h'
      rw [one_div] at h'
      change _ ≤ Real.artanh (realizationCriticalParameter d)+_+2
      linarith
  · intro f
    obtain ⟨h₁,h₂,h₃⟩ := jets₀ A hp hm top w w₀ w1 x hx
    obtain ⟨_,_,h₄⟩ := jets₁ A hp hm top w w₀ w1 x hx
    have hr : 0 < annulusRadius c x.1 := annulusRadius_pos (by linarith) (by linarith) _
    have val : doublingSheets τ d A i (cylinderPoint (Real.artanh c) x) = f x := by
      rw [doublingSheets_factor]
      exact congrArg (sheetFactor τ i*·) h₁.symm
    refine ⟨outerSheet_lift _ _ hx.1 val,val,contDiffAt_const.smul h₂,?_,?_⟩
    · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,div_one] at h₃
      change |sheetFactor τ i*StripJacobi.translated d A x| ≤ _
      rw [abs_mul,sheetFactor_abs ht.le]
      calc τ*|StripJacobi.translated d A x| ≤ τ*(H₀*(d⁻¹+|Real.log w|)*annulusRadius c x.1) :=
            mul_le_mul_of_nonneg_left h₃ ht.le
        _ = H₀*(τ*(d⁻¹+|Real.log w|))*annulusRadius c x.1 := by ring
        _ ≤ H₀*(ε'*1)*annulusRadius c x.1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (small.trans (mul_le_mul_of_nonneg_left w1 hε'.le)) hH₀.le) hr.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rwa [mul_one]) hr.le
    · rw [norm_iteratedFDeriv_one,pow_one] at h₄
      have ef : fderiv ℝ f x = sheetFactor τ i • fderiv ℝ (StripJacobi.translated d A) x :=
        fderiv_const_smul (h₂.differentiableAt (by simp)) _
      rw [ef,norm_smul,Real.norm_eq_abs,sheetFactor_abs ht.le]
      calc τ*‖fderiv ℝ (StripJacobi.translated d A) x‖ ≤ τ*(H₁*(d⁻¹+|Real.log w|)/w*annulusRadius c x.1) :=
            mul_le_mul_of_nonneg_left h₄ ht.le
        _ = H₁*(τ*(d⁻¹+|Real.log w|))/w*annulusRadius c x.1 := by ring
        _ ≤ H₁*(ε'*w)/w*annulusRadius c x.1 := by gcongr
        _ = H₁*ε'*annulusRadius c x.1 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right e₃ hr.le

theorem upperHalf_unique {T : ℝ} {x : Plane} (hx : T ≤ x.1) : UniqueDiffWithinAt ℝ (upperHalf T) x := by
  refine uniqueDiffOn_convex (upperHalf_convex _) ⟨(T+1,0),?_⟩ x hx
  have o : IsOpen {z : Plane | T < z.1} := isOpen_lt continuous_const continuous_fst
  have sub : {z : Plane | T < z.1} ⊆ upperHalf T := fun z hz => le_of_lt (show T < z.1 from hz)
  exact interior_maximal sub o (show T < T+1 by linarith)

/-- **The tube condition on one outer sheet of a doubling, read with the normal of the surface.** The surface `M`
contains the sheet near the two points. -/
theorem doubling_sheet_normal {G L κ : ℝ} (hG : 0 < G) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) → ∀ i : Fin 2,
      let u := doublingSheets τ d A i
      ∀ {M : Set E} {ν : E → E}, unitNormalOn M ν →
      ∀ p ∈ baseAway A (κ*Real.sqrt τ), ∀ p' ∈ baseAway A (κ*Real.sqrt τ),
        (∀ᶠ y in 𝓝 p, outerSheet c u y ∈ M) → (∀ᶠ y in 𝓝 p', outerSheet c u y ∈ M) →
        ‖outerSheet c u p-outerSheet c u p'‖ ≤ c₀*d^10*Real.sqrt τ →
        tubePair (C*|Real.log τ|^21) (outerSheet c u p) (outerSheet c u p')
          (ν (outerSheet c u p)) (ν (outerSheet c u p')) := by
  obtain ⟨c₀,m₀,r₀,C,hc₀,hm₀,hr₀,hC,same⟩ := doubling_same_sheet (U := U) (V := V) hG hL hκ
  obtain ⟨η,hη,imm⟩ := sheet_immersed
  obtain ⟨κ',hκ',clear⟩ := doubling_clear (U := U) (V := V) hG hL hκ hη
  refine ⟨c₀,C,hc₀,hC,?_⟩
  filter_upwards [same,clear,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d same clear hd hd1
  change 0 < d at hd
  intro v hv c τ A hp hm top i u M ν hν p hpV p' hpV' ev ev' near
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc1 : c ≤ 4/5 := critical_le hd hd1
  obtain ⟨⟨w₀,_,_⟩,clear⟩ := clear v hv
  obtain ⟨reg,field⟩ := clear A hp hm top
  set w := κ'*d^10*Real.sqrt (finiteDoublingWaistScale v d)
  let f := sheetFactor τ i • StripJacobi.translated d A
  have at_ {x : Plane} (hx : Real.artanh c ≤ x.1) {p : HalfCylinder (Real.artanh c)}
      (e : cylinderPoint (Real.artanh c) x = p) (hp : p ∈ baseAway A (κ*Real.sqrt τ))
      (ev : ∀ᶠ y in 𝓝 p, outerSheet c u y ∈ M) :
      HasFDerivWithinAt (auxSheet c f) (fderiv ℝ (auxSheet c f) x) (upperHalf (Real.artanh c)) x ∧
      Function.Injective (fderiv ℝ (auxSheet c f) x) ∧
      (∀ᶠ y in 𝓝[upperHalf (Real.artanh c)] x, auxSheet c f y ∈ M) := by
    have rg := reg x hx (by rw [e]; exact hp)
    obtain ⟨_,_,h₁,h₂,_⟩ := field i x (clear_ball rg hx (by simp [w₀.le]))
    obtain ⟨i₁,i₂⟩ := imm hc hc1 hx h₂ (h₁.of_le (by simp))
    refine ⟨(i₁.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt,i₂,?_⟩
    have t : Tendsto (cylinderPoint (Real.artanh c)) (𝓝[upperHalf (Real.artanh c)] x) (𝓝 p) := by
      rw [← e]; exact (cylinderPoint_nhds (T := Real.artanh c) hx).le
    filter_upwards [t.eventually ev,self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds x (show 0 < w/2 by positivity))] with y h₁ h₂ h₃
    rw [mem_ball,dist_comm] at h₃
    have h := (field i y (clear_ball rg h₂ (by linarith))).1
    exact h ▸ h₁
  obtain ⟨x,y,hx,hy,ex,ey,_,e₁,e₂,_,tube⟩ := same v hv A hp hm top i p hpV p' hpV' near
  obtain ⟨a₁,a₂,a₃⟩ := at_ hx ex hpV ev
  obtain ⟨b₁,b₂,b₃⟩ := at_ hy ey hpV' ev'
  have m₁ := ev.self_of_nhds
  have m₂ := ev'.self_of_nhds
  rw [e₁] at m₁
  rw [e₂] at m₂
  rw [e₁,e₂] at tube ⊢
  exact unitNormalOn.pair hν m₁ m₂ a₁ b₁ (upperHalf_unique hx) (upperHalf_unique hy) a₂ b₂ a₃ b₃ tube

/-- **The two outer sheets of a doubling have distance at least `c₀ τ`** if their auxiliary heights over one point differ
by at least `κ₀ τ`. The base points of the two points may be different. -/
theorem doubling_sheets_apart {G L κ₀ : ℝ} (hG : 0 < G) (hL : 0 < L) (hκ₀ : 0 < κ₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) →
      let u := doublingSheets τ d A
      (∀ q ∈ baseAway A (Real.sqrt τ), κ₀*τ ≤ baseOmega c q*u 1 q-baseOmega c q*u 0 q) →
      ∀ p ∈ baseAway A (Real.sqrt τ), ∀ p' ∈ baseAway A (Real.sqrt τ),
        c₀*τ ≤ ‖outerSheet c (u 0) p-outerSheet c (u 1) p'‖ := by
  obtain ⟨η,hη,lower⟩ := tube_lower
  obtain ⟨κ',hκ',clear⟩ := doubling_clear (U := U) (V := V) (ε := min η (1/78)) hG hL one_pos (by positivity)
  let c₀ := min (κ₀/6) (min (η/2) (1/104))
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  refine ⟨c₀,hc₀,?_⟩
  filter_upwards [clear,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d clear hd hd1
  change 0 < d at hd
  intro v hv c τ A hp hm top u gap p hpV p' hpV'
  by_contra! near
  have ht : 0 < τ := finiteDoublingWaistScale_pos v d
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc1 : c ≤ 4/5 := critical_le hd hd1
  obtain ⟨⟨w₀,w1,tw⟩,clear⟩ := clear v hv
  obtain ⟨reg,field⟩ := clear A hp hm top
  set w := κ'*d^10*Real.sqrt (finiteDoublingWaistScale v d)
  change τ ≤ w at tw
  let f := fun i => sheetFactor τ i • StripJacobi.translated d A
  set e := ‖outerSheet c (u 0) p-outerSheet c (u 1) p'‖
  have e0 : 0 ≤ e := norm_nonneg _
  have E₁ : e < κ₀/6*τ := near.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  have E₂ : e ≤ η/2*τ := near.le.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) ht.le)
  have E₃ : e ≤ 1/104*τ := near.le.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) ht.le)
  obtain ⟨x,hx,_,ex⟩ := cylinder_lift p
  obtain ⟨y,hy,_,ey⟩ := cylinder_lift p'
  have rx := reg x hx (by rw [ex,one_mul]; exact hpV)
  have ry := reg y hy (by rw [ey,one_mul]; exact hpV')
  have rx' := clear_ball rx hx (by simp [w₀.le])
  have ry' := clear_ball ry hy (by simp [w₀.le])
  set R := annulusRadius c x.1
  have R2 : 1/2 ≤ R := hc.trans (annulusRadius_ge_boundary_radius (by linarith) (by linarith) hx)
  have pos {x : Plane} : 0 < annulusRadius c x.1 := annulusRadius_pos (by linarith) (by linarith) _
  obtain ⟨a₁,a₂,_,a₄,_⟩ := field 0 x rx'
  obtain ⟨b₁,b₂,_,b₄,_⟩ := field 1 y ry'
  have a₃ := (field 1 x rx').2.1
  rw [ex] at a₁ a₂ a₃
  rw [ey] at b₁ b₂
  change outerSheet c (u 0) p = endpoint (normalPhase c x,f 0 x) at a₁
  change outerSheet c (u 1) p' = endpoint (normalPhase c y,f 1 y) at b₁
  change u 0 p = f 0 x at a₂
  change u 1 p' = f 1 y at b₂
  change u 1 p = f 1 x at a₃
  have ee : e = ‖endpoint (normalPhase c x,f 0 x)-endpoint (normalPhase c y,f 1 y)‖ := by rw [← a₁,← b₁]
  obtain ⟨_,θ,hθ,h1,h2,h3⟩ := lower hc hc1 hx hy
    (a₄.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le))
    (b₄.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le)) (by
    rw [← ee]
    refine E₂.trans ?_
    have h := mul_le_mul_of_nonneg_left (show τ ≤ 1 by linarith) (half_pos hη).le
    have h' := mul_le_mul_of_nonneg_left R2 hη.le
    linarith)
  rw [← ee] at h2 h3
  let y' : Plane := (y.1,θ)
  have ey' : cylinderPoint (Real.artanh c) y' = p' := by
    rw [← ey]
    exact Prod.ext rfl hθ
  have gp : κ₀*τ ≤ f 1 x-f 0 x := by
    have h := gap p hpV
    rw [← a₃,← a₂]
    obtain ⟨o₁,o₂⟩ := baseOmega_bounds (c := c) (by linarith) (by linarith) p
    rw [← mul_sub] at h
    have hp0 : 0 < u 1 p-u 0 p := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ baseOmega c p) hn
      have : 0 < κ₀*τ := by positivity
      linarith
    exact h.trans (mul_le_of_le_one_left hp0.le o₂)
  let r := dist x y'
  have r0 : 0 ≤ r := dist_nonneg
  have h2 : R*r ≤ 26*e := h2
  have r2 : 2*r ≤ w := by
    have h₁ := mul_le_mul_of_nonneg_right R2 r0
    linarith
  let T := upperHalf (Real.artanh c) ∩ closedBall x r
  have cT : Convex ℝ T := (upperHalf_convex _).inter (convex_closedBall _ _)
  have inT {z : Plane} (hz : z ∈ T) : z ∈ clearRegion A w := by
    have h : dist x z ≤ r := by rw [dist_comm]; exact hz.2
    exact clear_ball rx hz.1 (by linarith)
  have memy : y' ∈ T := ⟨hy,mem_closedBall'.mpr le_rfl⟩
  have var := cT.norm_image_sub_le_of_norm_fderiv_le (f := f 1) (C := 1/78*(3*R))
    (fun z hz => (field 1 z (inT hz)).2.2.1.differentiableAt (by simp)) (fun z hz => ?_)
    (show x ∈ T from ⟨hx,mem_closedBall_self r0⟩) memy
  · have hyl : f 1 y' = f 1 y := by
      have h := (field 1 y' (inT memy)).2.1
      rw [ey'] at h
      exact h.symm.trans b₂
    rw [hyl,Real.norm_eq_abs,← dist_eq_norm,dist_comm] at var
    change |_| ≤ 1/78*(3*R)*r at var
    have a₁ := (abs_le.mp var).1
    have a₂ := (abs_le.mp h3).1
    linarith
  · refine (field 1 z (inT hz)).2.2.2.2.trans ?_
    have h : |z.1-x.1| ≤ 1 := by
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans ((show dist z x ≤ r from hz.2).trans h1)
    have := StackOuter.radius_near (c := c) (by linarith) (by linarith) le_rfl h
    exact mul_le_mul (min_le_right _ _) (by linarith) pos.le (by norm_num)

end SteklovLean.Realization.Embedding
