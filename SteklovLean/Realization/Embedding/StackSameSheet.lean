module

public import SteklovLean.Realization.Embedding.SameSheet
public import SteklovLean.Realization.Finite.DoublingSheetPatch

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Two close points of one outer sheet of the constructed stacking satisfy the tube condition. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev Plane := ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- `√τ |log τ|²` is small. -/
theorem sqrt_log_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ*|Real.log τ|^2 ≤ ε := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1/4 by norm_num)).pow 2
  rw [zero_pow two_ne_zero] at h
  filter_upwards [h.eventually_lt_const hε,self_mem_nhdsWithin] with τ h ht
  change 0 < τ at ht
  refine le_trans (le_of_eq ?_) h.le
  rw [mul_pow,sq_abs,Real.sqrt_eq_rpow,← Real.rpow_natCast (τ^(1/4:ℝ)) 2,← Real.rpow_mul ht.le,mul_comm]
  norm_num

/-- The chord distance to a centre in the lifted coordinates. -/
theorem wall_separation {ell k : ℕ} {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle)
    (j : stackMarks ell n k) {x : Plane} (hx : T₀ ≤ x.1) :
    cylinderPoleChordSeparation (stackCentre a j) (cylinderPoint T₀ x) =
      x.1-T₀+angleChord ((-markAngle a j+x.2 : ℝ) : Real.Angle) := by
  rw [cylinderPoint_eq hx]
  change |x.1-T₀|+angleChord ((x.2 : Real.Angle)-a j.1.val.val j.2) = _
  rw [abs_of_nonneg (by linarith)]
  congr 2
  unfold markAngle
  rw [Real.Angle.coe_add,Real.Angle.coe_neg,Real.Angle.coe_toReal]
  abel

/-- **Two close points of one outer sheet of the stacking.** The points have distance at least `κ√τ` from the
centres of the sheet. If their distance is at most `c₀√τ`, they satisfy the tube condition with the constant
`C|log τ|²`, and they agree only if the base points agree. -/
theorem stacking_same_sheet (n : ℕ → ℕ) (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₀ m₀ r₀ C : ℝ, 0 < c₀ ∧ 0 < m₀ ∧ 0 < r₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m),
        0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| →
        stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
        let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
          (stackingPhysicalHeightOffset n m v z) |Real.log τ|
        let a := stackingPhysicalAngle n m v z
        let s := stackingPhysicalWaist n m v q τ z
        ∀ k ∈ Finset.Icc 1 (m+2),
          let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s β k
          let f := wallField (β k) (markAngle (ell := m+2) (k := k) a) (markWeight s)
          ∀ p ∈ stackBase a (m+2) (κ*Real.sqrt τ) k, ∀ p' ∈ stackBase a (m+2) (κ*Real.sqrt τ) k,
            ‖outerSheet (4/5) u p-outerSheet (4/5) u p'‖ ≤ c₀*Real.sqrt τ →
            pairTube (4/5) m₀ (r₀*Real.sqrt τ) (C*|Real.log τ|^2) u f p p' := by
  obtain ⟨Cp,hCp,pair⟩ := pair_of_patches
  let R := annulusRadius (4/5) T₀
  have hR : 0 < R := annulusRadius_pos (by norm_num) (by norm_num) _
  let Λ := 1+3/2*R
  have hΛ : 1 ≤ Λ := by unfold Λ; linarith
  let κ' := κ/(14*Λ)
  have hκ' : 0 < κ' := by positivity
  obtain ⟨L,hL,params⟩ := stack_field_bounds n m
  obtain ⟨δ,m₀,C,hδ,hm₀,hC,tube⟩ := stacking_sheet_tube n m hκ'
  obtain ⟨G,hG,height⟩ := wall_height hL hκ'
  let c₁ := κ'/(4*Cp)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁/2,m₀/2,κ'/4,2*C,by positivity,by positivity,by positivity,by positivity,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [params,tube,height,sqrt_log_small (show 0 < c₁/G by positivity),self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (show 0 < min (1/κ) (min (1/κ') (δ/κ')) by positivity))]
    with τ params tube height small ht sm
  change 0 < τ at ht
  intro v q z hq hq1 hz data β a s k hk u f p hp p' hp' near
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have s₁ : κ*ρ ≤ 1 := by
    have h := (sm.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ hκ] at h; rw [mul_comm]; exact h
  have s₂ : κ'*ρ ≤ 1 := by
    have h := (sm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rw [le_div_iff₀ hκ'] at h; rw [mul_comm]; exact h
  have s₃ : κ'*ρ < δ := by
    have h := sm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hκ'] at h; rw [mul_comm]; exact h
  have w₀ : 0 < κ'*ρ := by positivity
  obtain ⟨hb,hw⟩ := params v q z hq hq1 hz data k hk
  obtain ⟨_,patch⟩ := tube v q z hq hq1 hz data k hk
  have Ce : Cp*(c₁*ρ) = κ'/4*ρ := by unfold c₁; field_simp
  have heights : G*(τ*|Real.log τ|^2) ≤ c₁*ρ := by
    have h : ρ*|Real.log τ|^2 ≤ c₁/G := small
    rw [le_div_iff₀ hG] at h
    calc G*(τ*|Real.log τ|^2) = ρ*|Real.log τ|^2*G*ρ := by rw [← ρ2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hρ.le
  have R1 : 1/2 ≤ annulusRadius (4/5) p.1 :=
    le_trans (by norm_num) (annulusRadius_ge_boundary_radius (by norm_num) (by norm_num) p.1.2)
  have res := pair (c := 4/5) (by norm_num) le_rfl (u := u) (f := f)
    (S := wallRegion (markAngle (ell := m+2) (k := k) a) (κ'*ρ)) (V := stackBase a (m+2) (κ*ρ) k)
    (δ := δ) (m := m₀) (κ := C*|Real.log τ|^2) (r := κ'/4*ρ) (e := c₁*ρ) hm₀.le (by positivity)
    (by linarith) (by positivity) Ce.le (by rw [Ce]; linarith) patch
    (fun x hx => ?_) (fun x hx hxV y hy => ⟨hy.1,fun j => ?_⟩) p hp p' hp' ?_
  · rw [show 2*C*|Real.log τ|^2 = 2*(C*|Real.log τ|^2) by ring]; exact res
  · obtain ⟨h₁,h₂⟩ := height (β k) (markAngle (ell := m+2) (k := k) a) (markWeight s) hb hw x hx
    refine ⟨hx.1,h₁.of_le (by simp),
      h₂.trans (mul_le_mul_of_nonneg_right heights (annulusRadius_pos (by norm_num) (by norm_num) _).le),?_⟩
    rw [cylinderPoint_eq hx.1]
    exact sheet_wallField a s β w₀ hx
  · have low := separation_lower (c := 4/5) (by norm_num) le_rfl (show 0 < κ*ρ by positivity) s₁ hΛ
      (stackCentre a j) (cylinderPoint T₀ x) (fun h => ?_) (hxV j)
    · have lip := (abs_le.mp (separation_lipschitz (stackCentre a j) hx hy.1)).2
      have dxy : dist x y ≤ κ'/4*ρ := by rw [dist_comm]; exact hy.2
      rw [← wall_separation a j hy.1]
      have e : κ*ρ/(7*Λ) = 2*(κ'*ρ) := by unfold κ'; field_simp; norm_num
      rw [e] at low
      linarith
    · have h' : ((stackCentre a j).1 : ℝ) = T₀ := rfl
      have h₀ : T₀ ≤ ((cylinderPoint T₀ x).1 : ℝ) := (cylinderPoint T₀ x).1.2
      rw [h'] at h
      have := StackOuter.radius_near (c := 4/5) (by norm_num) (by norm_num) (by norm_num : (1/4:ℝ) ≤ 1)
        (show |((cylinderPoint T₀ x).1 : ℝ)-T₀| ≤ 1/4 by rw [abs_of_nonneg (by linarith)]; linarith)
      change _ ≤ 1+3/2*R
      change _ ≤ (1+2*(1/4))*R at this
      linarith
  · refine near.trans ?_
    have := mul_le_mul_of_nonneg_left R1 (by positivity : 0 ≤ c₁*ρ)
    change c₁/2*ρ ≤ _
    linarith

end SteklovLean.Realization.Embedding
