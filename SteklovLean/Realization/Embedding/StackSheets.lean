module

public import SteklovLean.Realization.Embedding.Ordering
public import SteklovLean.Realization.Embedding.ParamNormal
public import SteklovLean.Realization.Embedding.StackSameSheet
public import SteklovLean.Realization.Embedding.TubeLower

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The outer sheets of the stacking: the tube condition on one sheet, read with the normal of the surface, and a
lower bound for the distance of two different sheets. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- Lifts of base points at distance `κ√τ` from the centres. -/
theorem base_wall {κ : ℝ} (hκ : 0 < κ) : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ 1 ∧ ∀ {ρ : ℝ}, 0 < ρ → κ*ρ ≤ 1 →
    ∀ {n : ℕ → ℕ} {ell k : ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle) {x : Plane}, T₀ ≤ x.1 →
    cylinderPoint T₀ x ∈ stackBase a ell (κ*ρ) k → x ∈ wallRegion (markAngle (ell := ell) (k := k) a) (2*(κ'*ρ)) := by
  let R := annulusRadius (4/5) T₀
  have hR : 0 < R := annulusRadius_pos (by norm_num) (by norm_num) _
  let Λ := 1+3/2*R
  have hΛ : 1 ≤ Λ := by unfold Λ; linarith
  refine ⟨min 1 (κ/(14*Λ)),by positivity,min_le_left _ _,?_⟩
  intro ρ hρ s₁ n ell k a x hx hxV
  refine ⟨hx,fun j => ?_⟩
  have low := separation_lower (c := 4/5) (by norm_num) le_rfl (show 0 < κ*ρ by positivity) s₁ hΛ
    (stackCentre a j) (cylinderPoint T₀ x) (fun h => ?_) (hxV j)
  · rw [← wall_separation a j hx]
    refine le_trans ?_ low
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (κ/(14*Λ))) hρ.le
    have e : κ*ρ/(7*Λ) = 2*(κ/(14*Λ)*ρ) := by field_simp; norm_num
    rw [e]
    linarith
  · have h' : ((stackCentre a j).1 : ℝ) = T₀ := rfl
    have h₀ : T₀ ≤ ((cylinderPoint T₀ x).1 : ℝ) := (cylinderPoint T₀ x).1.2
    rw [h'] at h
    have := StackOuter.radius_near (c := 4/5) (by norm_num) (by norm_num) (by norm_num : (1/4:ℝ) ≤ 1)
      (show |((cylinderPoint T₀ x).1 : ℝ)-T₀| ≤ 1/4 by rw [abs_of_nonneg (by linarith)]; linarith)
    change _ ≤ 1+3/2*R
    change _ ≤ (1+2*(1/4))*R at this
    linarith

/-- Near a point of the wall region the smaller region contains the upper half plane. -/
theorem wall_ball {J : Type} {v : J → ℝ} {δ : ℝ} {x z : Plane} (hx : x ∈ wallRegion v (2*δ)) (hz : T₀ ≤ z.1)
    (h : 2*dist x z ≤ δ) : z ∈ wallRegion v δ := by
  refine ⟨hz,fun j => ?_⟩
  let p : HalfCylinder T₀ := (⟨T₀,mem_Ici.mpr le_rfl⟩,((v j : ℝ) : AddCircle (2*Real.pi)))
  have e {y : Plane} (hy : T₀ ≤ y.1) : cylinderPoleChordSeparation p (cylinderPoint T₀ y) =
      y.1-T₀+angleChord ((-v j+y.2 : ℝ) : Real.Angle) := by
    rw [cylinderPoint_eq hy]
    change |y.1-T₀|+angleChord ((y.2 : Real.Angle)-(v j : Real.Angle)) = _
    rw [abs_of_nonneg (by linarith)]
    congr 2
    rw [Real.Angle.coe_add,Real.Angle.coe_neg]
    abel
  have lip := (abs_le.mp (separation_lipschitz p hx.1 hz)).2
  rw [e hx.1,e hz] at lip
  linarith [hx.2 j]

theorem wall_gradient {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) : ∃ G : ℝ, 0 < G ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ), |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ →
    ∀ x ∈ wallRegion v (κ*Real.sqrt τ),
      ‖fderiv ℝ (wallField b v w) x‖ ≤ G*(Real.sqrt τ*|Real.log τ|^2)*annulusRadius (4/5) x.1 := by
  obtain ⟨C₀,hC₀,j₀⟩ := wallField_jets 1
  let M := 4+|Real.log κ|
  have hM : 0 < M := by positivity
  refine ⟨C₀*(32*L*M/κ),by positivity,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < min 1 (1/κ) by positivity)),
    self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ h₂ ht hl
  change 0 < τ at ht
  intro J _ b v w hb hw x hx
  let s := |Real.log τ|
  let ρ := Real.sqrt τ
  let r := annulusRadius (4/5) x.1
  have s1 : 1 ≤ s := by change 1 ≤ |Real.log τ|; rw [abs_of_nonpos (by linarith)]; linarith
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have δ0 : 0 < κ*ρ := by positivity
  have δ1 : κ*ρ ≤ 1 := by
    have h := (h₂.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hκ] at h
    rw [mul_comm]; exact h
  have lg : 3+|Real.log (κ*ρ)| ≤ M*s := by
    rw [Real.log_mul hκ.ne' hρ.ne']
    have h := abs_add_le (Real.log κ) (Real.log ρ)
    have h' : |Real.log ρ| ≤ s := by
      change |Real.log (Real.sqrt τ)| ≤ s
      rw [Real.log_sqrt ht.le,abs_div,abs_two]
      exact half_le_self (abs_nonneg _)
    have h'' : |Real.log κ| ≤ |Real.log κ| * s := le_mul_of_one_le_right (abs_nonneg _) s1
    unfold M; linarith
  obtain ⟨_,bd⟩ := j₀ b v w δ0 δ1 x hx
  rw [norm_iteratedFDeriv_one] at bd
  refine bd.trans ?_
  have x0 : 0 ≤ x.1 := (Real.artanh_nonneg (by norm_num)).trans hx.1
  have x1 : 1+x.1 ≤ 16*r := height_le_radius (by norm_num) le_rfl x0 (by linarith)
  have hr : 0 < r := annulusRadius_pos (by norm_num) (by norm_num) _
  have h₃ : |b| *(1+x.1)+∑ j, |w j| ≤ 32*L*(τ*s)*r := by
    have a₁ := mul_le_mul hb x1 (by linarith) (by positivity)
    have a₂ : L*τ ≤ L*(τ*s)*(16*r) := by
      have a₃ : τ ≤ τ*s := le_mul_of_one_le_right ht.le s1
      have a₄ := mul_le_mul_of_nonneg_left a₃ hL.le
      exact a₄.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    change |b| *(1+x.1) ≤ L*(τ*s)*(16*r) at a₁
    linarith
  have h₄ : sharp (κ*ρ) 1 ≤ M*s/(κ*ρ) := by
    unfold sharp; rw [pow_one]; exact div_le_div_of_nonneg_right lg δ0.le
  have h₅ : 0 ≤ sharp (κ*ρ) 1 := by unfold sharp; positivity
  have h₆ : 0 ≤ |b| *(1+x.1)+∑ j, |w j| := by positivity
  calc C₀*(|b| *(1+x.1)+∑ j, |w j|)*sharp (κ*ρ) 1 ≤ C₀*(32*L*(τ*s)*r)*(M*s/(κ*ρ)) := by gcongr
    _ = C₀*(32*L*M/κ)*(ρ*s^2)*r := by rw [← ρ2]; field_simp

theorem half_plane_unique {x : Plane} (hx : T₀ ≤ x.1) : UniqueDiffWithinAt ℝ (upperHalf T₀) x := by
  refine uniqueDiffOn_convex (upperHalf_convex _) ⟨(T₀+1,0),?_⟩ x hx
  have o : IsOpen {z : Plane | T₀ < z.1} := isOpen_lt continuous_const continuous_fst
  have sub : {z : Plane | T₀ < z.1} ⊆ upperHalf T₀ := fun z hz => le_of_lt (show T₀ < z.1 from hz)
  exact interior_maximal sub o (show T₀ < T₀+1 by linarith)

/-- **The tube condition on one outer sheet, read with the normal of the surface.** The surface `M` contains the
sheet near the two points. -/
theorem stacking_sheet_normal (n : ℕ → ℕ) (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m),
        0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| →
        stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
        let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
          (stackingPhysicalHeightOffset n m v z) |Real.log τ|
        let a := stackingPhysicalAngle n m v z
        let s := stackingPhysicalWaist n m v q τ z
        ∀ k ∈ Finset.Icc 1 (m+2),
          let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s β k
          ∀ {M : Set E} {ν : E → E}, unitNormalOn M ν →
          ∀ p ∈ stackBase a (m+2) (κ*Real.sqrt τ) k, ∀ p' ∈ stackBase a (m+2) (κ*Real.sqrt τ) k,
            (∀ᶠ y in 𝓝 p, outerSheet (4/5) u y ∈ M) → (∀ᶠ y in 𝓝 p', outerSheet (4/5) u y ∈ M) →
            ‖outerSheet (4/5) u p-outerSheet (4/5) u p'‖ ≤ c₀*Real.sqrt τ →
            tubePair (C*|Real.log τ|^2) (outerSheet (4/5) u p) (outerSheet (4/5) u p')
              (ν (outerSheet (4/5) u p)) (ν (outerSheet (4/5) u p')) := by
  obtain ⟨c₀,m₀,r₀,C,hc₀,hm₀,hr₀,hC,same⟩ := stacking_same_sheet n m hκ
  obtain ⟨κ',hκ',_,wall⟩ := base_wall hκ
  obtain ⟨η,hη,imm⟩ := sheet_immersed
  obtain ⟨L,hL,params⟩ := stack_field_bounds n m
  obtain ⟨G,hG,height⟩ := wall_height hL hκ'
  refine ⟨c₀,C,hc₀,hC,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [same,params,height,sqrt_log_small (show 0 < η/G by positivity),self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (show 0 < min (1/κ) 1 by positivity))] with τ same params height small ht sm
  change 0 < τ at ht
  intro v q z hq hq1 hz data β a s k hk u M ν hν p hp p' hp' ev ev' near
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have s₁ : κ*ρ ≤ 1 := by
    have h := (sm.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ hκ] at h; rw [mul_comm]; exact h
  have s₂ : ρ ≤ 1 := (sm.trans_le (min_le_right _ _)).le
  have w₀ : 0 < κ'*ρ := by positivity
  obtain ⟨hb,hw⟩ := params v q z hq hq1 hz data k hk
  let f := wallField (β k) (markAngle (ell := m+2) (k := k) a) (markWeight s)
  have heights : G*(τ*|Real.log τ|^2) ≤ η := by
    have h : ρ*|Real.log τ|^2 ≤ η/G := small
    rw [le_div_iff₀ hG] at h
    calc G*(τ*|Real.log τ|^2) = ρ*|Real.log τ|^2*G*ρ := by rw [← ρ2]; ring
      _ ≤ η*1 := mul_le_mul h s₂ hρ.le hη.le
      _ = _ := mul_one _
  have eq {x : Plane} (hx : x ∈ wallRegion (markAngle (ell := m+2) (k := k) a) (κ'*ρ)) :
      outerSheet (4/5) u (cylinderPoint T₀ x) = auxSheet (4/5) f x := by
    rw [cylinderPoint_eq hx.1]
    exact outerSheet_planar u f x hx.1 (sheet_wallField a s β w₀ hx)
  have at_ {x : Plane} (hx : T₀ ≤ x.1) {p : HalfCylinder T₀} (e : cylinderPoint T₀ x = p)
      (hp : p ∈ stackBase a (m+2) (κ*ρ) k) (ev : ∀ᶠ y in 𝓝 p, outerSheet (4/5) u y ∈ M) :
      HasFDerivWithinAt (auxSheet (4/5) f) (fderiv ℝ (auxSheet (4/5) f) x) (upperHalf T₀) x ∧
      Function.Injective (fderiv ℝ (auxSheet (4/5) f) x) ∧
      (∀ᶠ y in 𝓝[upperHalf T₀] x, auxSheet (4/5) f y ∈ M) := by
    have reg := wall hρ s₁ a hx (by rw [e]; exact hp)
    have reg' : x ∈ wallRegion (markAngle (ell := m+2) (k := k) a) (κ'*ρ) := wall_ball reg hx (by simp [w₀.le])
    obtain ⟨h₁,h₂⟩ := height (β k) (markAngle (ell := m+2) (k := k) a) (markWeight s) hb hw x reg'
    obtain ⟨i₁,i₂⟩ := imm (c := 4/5) (by norm_num) le_rfl hx
      (h₂.trans (mul_le_mul_of_nonneg_right heights (annulusRadius_pos (by norm_num) (by norm_num) _).le))
      (h₁.of_le (by simp))
    refine ⟨(i₁.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt,i₂,?_⟩
    have t : Tendsto (cylinderPoint T₀) (𝓝[upperHalf T₀] x) (𝓝 p) := by
      rw [← e]; exact (cylinderPoint_nhds (T := T₀) hx).le
    filter_upwards [t.eventually ev,self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds x (show 0 < κ'*ρ/2 by positivity))] with y h₁ h₂ h₃
    rw [mem_ball,dist_comm] at h₃
    rwa [eq (wall_ball reg h₂ (by linarith))] at h₁
  obtain ⟨x,y,hx,hy,ex,ey,_,e₁,e₂,_,tube⟩ := same v q z hq hq1 hz data k hk p hp p' hp' near
  obtain ⟨a₁,a₂,a₃⟩ := at_ hx ex hp ev
  obtain ⟨b₁,b₂,b₃⟩ := at_ hy ey hp' ev'
  have m₁ := ev.self_of_nhds
  have m₂ := ev'.self_of_nhds
  rw [e₁] at m₁
  rw [e₂] at m₂
  rw [e₁,e₂] at tube ⊢
  exact unitNormalOn.pair hν m₁ m₂ a₁ b₁ (half_plane_unique hx) (half_plane_unique hy) a₂ b₂ a₃ b₃ tube

/-- **Two different outer sheets have distance at least `c₀ τ |log τ|`.** The base points may be different. -/
theorem stacking_sheets_apart (n : ℕ → ℕ) (m : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput n m), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated n m v z.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ z) α
      ∀ k l, 0 < k → l ≤ m+2 → k < l →
        ∀ p ∈ stackBase a (m+2) (3/2*Real.sqrt τ) k, ∀ p' ∈ stackBase a (m+2) (3/2*Real.sqrt τ) l,
          c₀*(τ*|Real.log τ|) ≤ ‖outerSheet (4/5) (u k) p-outerSheet (4/5) (u l) p'‖ := by
  obtain ⟨c₁,hc₁,order⟩ := stacking_ordering n m (C := C) hq hq1 hd
  obtain ⟨κ',hκ',_,wall⟩ := base_wall one_pos
  obtain ⟨η,hη,lower⟩ := tube_lower
  obtain ⟨L,hL,params⟩ := stack_field_bounds n m
  obtain ⟨G,hG,height⟩ := wall_height hL hκ'
  obtain ⟨G',hG',grad⟩ := wall_gradient hL hκ'
  let c₀ := min (c₁/6) (min (η/2) (min (1/10) (κ'/208)))
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  refine ⟨c₀,hc₀,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [order,params,height,grad,sqrt_log_small (show 0 < min 1 (min (η/G) (1/(78*G'))) by positivity),
    self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 1 C))]
    with τ order params height grad small ht sm hl
  change 0 < τ at ht
  intro v z hz sep data α a u k l hk hl' hkl p hp p' hp'
  by_contra! near
  set s := |Real.log τ|
  let ρ := Real.sqrt τ
  have s1 : max 1 C ≤ s := by change _ ≤ |Real.log τ|; linarith [neg_le_abs (Real.log τ)]
  obtain ⟨s1,sC⟩ := max_le_iff.mp s1
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ1 : ρ < 1/2 := sm
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have small' : ρ*s^2 ≤ min 1 (min (η/G) (1/(78*G'))) := small
  obtain ⟨S₁,S₂⟩ := le_min_iff.mp small'
  obtain ⟨S₂,S₃⟩ := le_min_iff.mp S₂
  rw [le_div_iff₀ hG] at S₂
  rw [le_div_iff₀ (by positivity)] at S₃
  have τs : τ*s ≤ ρ := by
    calc τ*s ≤ ρ*(ρ*s^2) := by
          rw [← ρ2]
          have : s ≤ s^2 := by rw [pow_two]; exact le_mul_of_one_le_right (by linarith) s1
          calc ρ*ρ*s ≤ ρ*ρ*s^2 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ ≤ ρ*1 := mul_le_mul_of_nonneg_left S₁ hρ.le
      _ = ρ := mul_one _
  have τs0 : 0 < τ*s := by positivity
  have hzs : ‖z.2.2‖ < |Real.log τ| := lt_of_lt_of_le hz sC
  have mk : k ∈ Finset.Icc 1 (m+2) := Finset.mem_Icc.mpr ⟨hk,by omega⟩
  have ml : l ∈ Finset.Icc 1 (m+2) := Finset.mem_Icc.mpr ⟨by omega,hl'⟩
  set e := ‖outerSheet (4/5) (u k) p-outerSheet (4/5) (u l) p'‖
  have e0 : 0 ≤ e := norm_nonneg _
  have E₁ : e < c₁/6*(τ*s) := near.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) τs0.le)
  have E₂ : e ≤ η/2*(τ*s) := near.le.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) τs0.le)
  have E₃ : e ≤ 1/10*(τ*s) := near.le.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) τs0.le)
  have E₄ : e ≤ κ'/208*(τ*s) := near.le.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) τs0.le)
  let w := stackingPhysicalWaist n m v q τ z
  let f := fun k => wallField (α k) (markAngle (ell := m+2) (k := k) a) (markWeight w)
  have w₀ : 0 < κ'*ρ := by positivity
  have mono {r : ℝ} (hr : r ≤ 3/2*ρ) {k : ℕ} {p : stackCylinder} (h : p ∈ stackBase a (m+2) (3/2*ρ) k) :
      p ∈ stackBase a (m+2) r k := fun j => hr.trans (h j)
  have reg {k : ℕ} {p : stackCylinder} {x : Plane} (hx : T₀ ≤ x.1) (e : cylinderPoint T₀ x = p)
      (hp : p ∈ stackBase a (m+2) ρ k) : x ∈ wallRegion (markAngle (ell := m+2) (k := k) a) (2*(κ'*ρ)) :=
    wall hρ (by linarith) a hx (by rw [e,one_mul]; exact hp)
  have val {k : ℕ} {x : Plane} (hx : x ∈ wallRegion (markAngle (ell := m+2) (k := k) a) (κ'*ρ)) :
      u k (cylinderPoint T₀ x) = f k x := by
    rw [cylinderPoint_eq hx.1]; exact sheet_wallField a w α w₀ hx
  have sheet {k : ℕ} {x : Plane} (hx : x ∈ wallRegion (markAngle (ell := m+2) (k := k) a) (κ'*ρ)) :
      outerSheet (4/5) (u k) (cylinderPoint T₀ x) = endpoint (normalPhase (4/5) x,f k x) := by
    have h := val hx
    rw [cylinderPoint_eq hx.1] at h ⊢
    exact outerSheet_planar (u k) (f k) x hx.1 h
  have bound {k : ℕ} (mk : k ∈ Finset.Icc 1 (m+2)) {x : Plane}
      (hx : x ∈ wallRegion (markAngle (ell := m+2) (k := k) a) (κ'*ρ)) :
      ContDiffAt ℝ ∞ (f k) x ∧ |f k x| ≤ η*annulusRadius (4/5) x.1 ∧
        ‖fderiv ℝ (f k) x‖ ≤ G'*(ρ*s^2)*annulusRadius (4/5) x.1 := by
    obtain ⟨hb,hw⟩ := params v q z hq hq1 hzs data k mk
    obtain ⟨h₁,h₂⟩ := height (α k) (markAngle (ell := m+2) (k := k) a) (markWeight w) hb hw x hx
    refine ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right ?_ (annulusRadius_pos (by norm_num) (by norm_num) _).le),
      grad (α k) (markAngle (ell := m+2) (k := k) a) (markWeight w) hb hw x hx⟩
    change G*(τ*s^2) ≤ η
    calc G*(τ*s^2) = ρ*s^2*G*ρ := by rw [← ρ2]; ring
      _ ≤ η*1 := mul_le_mul S₂ (by linarith) hρ.le hη.le
      _ = _ := mul_one _
  obtain ⟨x,hx,_,ex⟩ := cylinder_lift p
  obtain ⟨y,hy,_,ey⟩ := cylinder_lift p'
  have rx := reg hx ex (mono (by linarith) hp)
  have ry := reg hy ey (mono (by linarith) hp')
  have rx' := wall_ball rx hx (by simp [w₀.le])
  have ry' := wall_ball ry hy (by simp [w₀.le])
  have ee : e = ‖endpoint (normalPhase (4/5) x,f k x)-endpoint (normalPhase (4/5) y,f l y)‖ := by
    rw [← sheet rx',← sheet ry',ex,ey]
  set R := annulusRadius (4/5) x.1
  have R2 : 4/5 ≤ R := annulusRadius_ge_boundary_radius (by norm_num) (by norm_num) hx
  obtain ⟨D,θ,hθ,h1,h2,h3⟩ := lower (c := 4/5) (by norm_num) le_rfl hx hy (bound mk rx').2.1 (bound ml ry').2.1 (by
    rw [← ee]
    refine E₂.trans ?_
    have h := mul_le_mul_of_nonneg_left (show τ*s ≤ 1 by linarith) (half_pos hη).le
    have h' := mul_le_mul_of_nonneg_left R2 hη.le
    linarith)
  rw [← ee] at D h2 h3
  let y' : Plane := (y.1,θ)
  have ey' : cylinderPoint T₀ y' = p' := by
    rw [← ey]
    exact Prod.ext rfl hθ
  -- the first point lies over the domain of the second sheet
  have hpl : p ∈ stackBase a (m+2) ρ l := by
    intro j
    have h₁ : 3/2*ρ ≤ centreDistance (stackCentre a j) p' := hp' j
    have h₂ := dist_triangle (annulusCylinderPosition (4/5) (stackCentre a j)) (annulusCylinderPosition (4/5) p)
      (annulusCylinderPosition (4/5) p')
    have h₃ : dist (annulusCylinderPosition (4/5) p) (annulusCylinderPosition (4/5) p') ≤ 5*e := by
      rw [dist_eq_norm,← ex,← ey,cylinderPoint_eq hx,cylinderPoint_eq hy,annulusCylinderPosition_coe,
        annulusCylinderPosition_coe]
      exact D
    change centreDistance (stackCentre a j) p' ≤ centreDistance (stackCentre a j) p+_ at h₂
    linarith
  have ord := (order v z hz sep data).1 k l hk hl' hkl p (mono (by linarith) hp) hpl
  have pos : c₁*(τ*s) ≤ f l x-f k x := by
    have h := ord.2
    change c₁*(τ*s) ≤ baseOmega (4/5) p*u l p-baseOmega (4/5) p*u k p at h
    have rxl := wall_ball (reg hx ex hpl) hx (by simp [w₀.le])
    rw [← val rxl,← val rx',ex]
    obtain ⟨o₁,o₂⟩ := baseOmega_bounds (c := 4/5) (by norm_num) (by norm_num) p
    rw [← mul_sub] at h
    have hp0 : 0 < u l p-u k p := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ baseOmega (4/5) p) hn
      have : 0 < c₁*(τ*s) := by positivity
      linarith
    exact h.trans (mul_le_of_le_one_left hp0.le o₂)
  -- the second field varies little
  let r := dist x y'
  have r0 : 0 ≤ r := dist_nonneg
  have h2 : R*r ≤ 26*e := h2
  have r2 : 2*r ≤ κ'*ρ := by
    have h₁ := mul_le_mul_of_nonneg_right R2 r0
    have h₂ : κ'/208*(τ*s) ≤ κ'/208*ρ := mul_le_mul_of_nonneg_left τs (by positivity)
    have : 0 ≤ κ'*ρ := w₀.le
    linarith
  have rl := reg hx ex hpl
  let T := upperHalf T₀ ∩ closedBall x r
  have cT : Convex ℝ T := (upperHalf_convex _).inter (convex_closedBall _ _)
  have inT {w : Plane} (hw : w ∈ T) : w ∈ wallRegion (markAngle (ell := m+2) (k := l) a) (κ'*ρ) := by
    have h : dist x w ≤ r := by rw [dist_comm]; exact hw.2
    exact wall_ball rl hw.1 (by linarith)
  have var := cT.norm_image_sub_le_of_norm_fderiv_le (f := f l) (C := G'*(ρ*s^2)*(3*R))
    (fun w hw => ((bound ml (inT hw)).1.differentiableAt (by simp))) (fun w hw => ?_)
    (show x ∈ T from ⟨hx,mem_closedBall_self r0⟩) (show y' ∈ T from ⟨hy,mem_closedBall'.mpr le_rfl⟩)
  · have hyl : f l y' = f l y := by
      rw [← val (inT (show y' ∈ T from ⟨hy,mem_closedBall'.mpr le_rfl⟩)),← val ry',ey',ey]
    rw [hyl,Real.norm_eq_abs,← dist_eq_norm,dist_comm] at var
    change |_| ≤ G'*(ρ*s^2)*(3*R)*r at var
    have h₁ : G'*(ρ*s^2)*(3*R)*r ≤ e := by
      calc _ = ρ*s^2*(3*G')*(R*r) := by ring
        _ ≤ ρ*s^2*(3*G')*(26*e) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ρ*s^2*(78*G')*e := by ring
        _ ≤ 1*e := mul_le_mul_of_nonneg_right S₃ e0
        _ = e := one_mul _
    have a₁ := (abs_le.mp var).1
    have a₂ := (abs_le.mp h3).1
    linarith
  · refine (bound ml (inT hw)).2.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h : |w.1-x.1| ≤ 1 := by
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans ((show dist w x ≤ r from hw.2).trans h1)
    have := StackOuter.radius_near (c := 4/5) (by norm_num) (by norm_num) le_rfl h
    linarith

end SteklovLean.Realization.Embedding
