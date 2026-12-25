module

public import SteklovLean.Realization.Embedding.SheetTube
public import SteklovLean.Realization.Finite.SheetNhds
public import SteklovLean.Realization.Finite.StackSheetSource

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on the actual outer sheets of the stacking, at distance at least `κ √τ`
from the marks and up to infinity. The constant is `C |log τ|²` in the unit `λ(t)`. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.StripJacobi

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- The conclusion on a patch `T` of the sheet of `f`: the chord is bounded below by `m`, and the two
tube conditions hold with `κ`. -/
def patchTube (c m κ : ℝ) (f : Plane → ℝ) (T : Set Plane) : Prop :=
  ∃ D : Plane → Plane →L[ℝ] E, (∀ x ∈ T, HasFDerivWithinAt (auxSheet c f) (D x) T x) ∧
    ∀ x ∈ T, ∀ y ∈ T, m*‖x-y‖ ≤ ‖auxSheet c f x-auxSheet c f y‖ ∧
      tubeCondition κ (auxSheet c f x) (auxSheet c f y) (unitCross (D x)) (unitCross (D y))

/-- `sheet_tube` for a smooth field. -/
theorem sheet_tube_smooth : ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 →
    ∀ {t₁ θ₁ : ℝ}, Real.artanh c ≤ t₁ → |θ₁| ≤ Real.pi →
    ∀ {T : Set Plane} {f : Plane → ℝ} {Λ : ℝ}, Convex ℝ T → 0 ≤ Λ → T ⊆ ball (t₁,θ₁) δ →
      (∀ x ∈ T, ContDiffAt ℝ 2 f x) → (∀ x ∈ T, |f x| < δ*annulusRadius c t₁) →
      (∀ x ∈ T, ‖iteratedFDeriv ℝ 1 f x‖ ≤ δ*annulusRadius c t₁) →
      (∀ x ∈ T, ‖iteratedFDeriv ℝ 2 f x‖ ≤ Λ*annulusRadius c t₁) →
      patchTube c (m*annulusRadius c t₁) (C*(1+Λ)/annulusRadius c t₁) f T := by
  obtain ⟨δ,m,C,hδ,hm,hC,key⟩ := sheet_tube
  refine ⟨δ,m,C,hδ,hm,hC,?_⟩
  intro c hc hc1 t₁ θ₁ ht hθ T f Λ hT hΛ sub sm h₀ h₁ h₂
  refine key hc hc1 ht hθ (l := fderiv ℝ f) hT hΛ sub
    (fun x hx => ((sm x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) h₀
    (fun x hx => ?_) (fun x hx y hy => ?_)
  · rw [← norm_iteratedFDeriv_one]; exact h₁ x hx
  · refine hT.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fderiv ℝ f)
      (f' := fun z => fderiv ℝ (fderiv ℝ f) z) (fun z hz =>
        ((((sm z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by simp)).hasFDerivAt).hasFDerivWithinAt) (fun z hz => ?_) hy hx
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact h₂ z hz

/-- `√τ |log τ|²` tends to zero. -/
theorem root_log_sq {e : ℝ} (he : 0 < e) : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ*|Real.log τ|^2 < e := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1/4) (by norm_num)).pow 2
  rw [zero_pow two_ne_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he),self_mem_nhdsWithin] with τ h ht
  change 0 < τ at ht
  have e₁ : (Real.log τ*τ^(1/4:ℝ))^2 = Real.sqrt τ*|Real.log τ|^2 := by
    rw [mul_pow,← Real.rpow_natCast (τ^(1/4:ℝ)),← Real.rpow_mul ht.le,sq_abs,Real.sqrt_eq_rpow]
    norm_num
    ring
  rwa [e₁] at h

/-- The growth of the fields is slower than that of the radius. -/
theorem height_le_radius {c t s : ℝ} (hc : 1/2 ≤ c) (hc1 : c ≤ 4/5) (ht : 0 ≤ t) (hs : s ≤ t+1) :
    1+s ≤ 16*annulusRadius c t := by
  have n4 := neckScale_window hc hc1
  have h₁ := Real.add_one_le_exp t
  have h₂ := Real.exp_pos (-t)
  have h₃ : 1/4*Real.cosh t ≤ annulusRadius c t :=
    mul_le_mul_of_nonneg_right n4 (Real.cosh_pos _).le
  rw [Real.cosh_eq] at h₃
  linarith

theorem wall_tube {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ →
      ∀ {t₁ θ₁ : ℝ}, T₀ ≤ t₁ → |θ₁| ≤ Real.pi → ∀ T : Set Plane, Convex ℝ T → T ⊆ ball (t₁,θ₁) δ →
        T ⊆ wallRegion v (κ*Real.sqrt τ) →
        patchTube (4/5) (m*annulusRadius (4/5) t₁)
          (C*|Real.log τ|^2/annulusRadius (4/5) t₁) (wallField b v w) T := by
  obtain ⟨δ,m,C,hδ,hm,hC,key⟩ := sheet_tube_smooth
  obtain ⟨C₀,hC₀,j₀⟩ := wallField_jets 0
  obtain ⟨C₁,hC₁,j₁⟩ := wallField_jets 1
  obtain ⟨C₂,hC₂,j₂⟩ := wallField_jets 2
  let M := 4+|Real.log κ|
  have hM : 0 < M := by positivity
  let G := (C₀+C₁+C₂)*(32*L*M)
  have hG : 0 < G := by positivity
  let e := min (δ/(2*G)) (κ*δ/G)
  have he : 0 < e := by positivity
  refine ⟨min δ 1,m,C*(1+G/κ^2),by positivity,hm,by positivity,?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [root_log_sq he,hlim.eventually (gt_mem_nhds (show 0 < min 1 (1/κ) by positivity)),
    self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ h₁ h₂ ht hl
  change 0 < τ at ht
  intro J _ b v w hb hw t₁ θ₁ ht₁ hθ T hT sub reg
  let s := |Real.log τ|
  let ρ := Real.sqrt τ
  let r := annulusRadius (4/5) t₁
  have es : s = -Real.log τ := abs_of_nonpos (by linarith)
  have s1 : 1 ≤ s := by rw [es]; linarith
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have ρ1 : ρ ≤ 1 := (h₂.trans_le (min_le_left _ _)).le
  have δ0 : 0 < κ*ρ := by positivity
  have δ1 : κ*ρ ≤ 1 := by
    have h := (h₂.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hκ] at h
    rw [mul_comm]; exact h
  have hr : 0 < r := annulusRadius_pos (by norm_num) (by norm_num) t₁
  have t0 : 0 ≤ t₁ := (Real.artanh_nonneg (by norm_num)).trans ht₁
  have lg : 3+|Real.log (κ*ρ)| ≤ M*s := by
    rw [Real.log_mul hκ.ne' hρ.ne']
    have h := abs_add_le (Real.log κ) (Real.log ρ)
    have h' : |Real.log ρ| ≤ s := by
      change |Real.log (Real.sqrt τ)| ≤ s
      rw [Real.log_sqrt ht.le,abs_div,abs_two]
      exact half_le_self (abs_nonneg _)
    have h'' : |Real.log κ| ≤ |Real.log κ| * s := le_mul_of_one_le_right (abs_nonneg _) s1
    unfold M; linarith
  -- one derivative
  have jet (n : ℕ) (A : ℝ) (hA : 0 ≤ A) (hA' : A ≤ C₀+C₁+C₂)
      (j : ∀ x ∈ wallRegion v (κ*ρ), ContDiffAt ℝ ∞ (wallField b v w) x ∧
        ‖iteratedFDeriv ℝ n (wallField b v w) x‖ ≤ A*(|b| *(1+x.1)+∑ j, |w j|)*sharp (κ*ρ) n)
      (x : Plane) (hx : x ∈ T) :
      ‖iteratedFDeriv ℝ n (wallField b v w) x‖ ≤ G*(τ*s^2)/(κ*ρ)^n*r := by
    refine (j x (reg hx)).2.trans ?_
    have x0 : 0 ≤ x.1 := (Real.artanh_nonneg (by norm_num)).trans (reg hx).1
    have x1 : 1+x.1 ≤ 16*r := by
      refine height_le_radius (by norm_num) le_rfl t0 ?_
      have h := (mem_ball.mp (sub hx)).trans_le (min_le_right _ _)
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq] at h
      linarith [le_abs_self (x.1-t₁),h.1]
    have h₃ : |b| *(1+x.1)+∑ j, |w j| ≤ 32*L*(τ*s)*r := by
      have a₁ := mul_le_mul hb x1 (by linarith) (by positivity)
      have a₂ : L*τ ≤ L*(τ*s)*(16*r) := by
        have a₃ : τ ≤ τ*s := le_mul_of_one_le_right ht.le s1
        have a₄ := mul_le_mul_of_nonneg_left a₃ hL.le
        exact a₄.trans (le_mul_of_one_le_right (by positivity) (by linarith))
      change |b| *(1+x.1) ≤ L*(τ*s)*(16*r) at a₁
      linarith
    have h₄ : sharp (κ*ρ) n ≤ M*s/(κ*ρ)^n := by unfold sharp; gcongr
    calc A*(|b| *(1+x.1)+∑ j, |w j|)*sharp (κ*ρ) n
        ≤ (C₀+C₁+C₂)*(32*L*(τ*s)*r)*(M*s/(κ*ρ)^n) := by
          have : 0 ≤ sharp (κ*ρ) n := by unfold sharp; positivity
          have : 0 ≤ |b| *(1+x.1)+∑ j, |w j| := by positivity
          gcongr
      _ = _ := by unfold G; ring
  have small₀ : G*(τ*s^2) < δ := by
    have h := (lt_div_iff₀ (by positivity)).mp (h₁.trans_le (min_le_left _ _))
    change ρ*s^2*(2*G) < δ at h
    have : τ*s^2 ≤ ρ*s^2 := by
      rw [← ρ2]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hρ.le ρ1) (sq_nonneg _)
    have := mul_le_mul_of_nonneg_left this hG.le
    have : 0 ≤ G*(ρ*s^2) := by positivity
    linarith
  have small₁ : G*(τ*s^2)/(κ*ρ)^1 ≤ δ := by
    have h := ((lt_div_iff₀ hG).mp (h₁.trans_le (min_le_right _ _))).le
    change ρ*s^2*G ≤ κ*δ at h
    rw [pow_one,div_le_iff₀ δ0,← ρ2]
    have := mul_le_mul_of_nonneg_right h hρ.le
    linarith
  have small₂ : G*(τ*s^2)/(κ*ρ)^2 = G/κ^2*s^2 := by
    rw [mul_pow,sq ρ,ρ2]; field_simp
  have res := key (c := 4/5) (by norm_num) le_rfl ht₁ hθ (f := wallField b v w)
    (Λ := G/κ^2*s^2) hT (by positivity)
    (sub.trans (ball_subset_ball (min_le_left _ _)))
    (fun x hx => (j₀ b v w δ0 δ1 x (reg hx)).1.of_le (by simp)) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · obtain ⟨D,d₁,d₂⟩ := res
    refine ⟨D,d₁,fun x hx y hy => ⟨(d₂ x hx y hy).1,(d₂ x hx y hy).2.mono ?_⟩⟩
    have : 1 ≤ s^2 := one_le_pow₀ s1
    change C*(1+G/κ^2*s^2)/r ≤ C*(1+G/κ^2)*s^2/r
    rw [mul_assoc C]
    gcongr
    linarith
  · have h := jet 0 C₀ hC₀.le (by linarith) (j₀ b v w δ0 δ1) x hx
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,div_one] at h
    exact h.trans_lt (mul_lt_mul_of_pos_right small₀ hr)
  · exact (jet 1 C₁ hC₁.le (by linarith) (j₁ b v w δ0 δ1) x hx).trans
      (mul_le_mul_of_nonneg_right small₁ hr.le)
  · have h := jet 2 C₂ hC₂.le (by linarith) (j₂ b v w δ0 δ1) x hx
    rwa [small₂] at h

/-- The coefficients of the sheet fields of the constructed stacking. -/
theorem stack_field_bounds (n : ℕ → ℕ) (m : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m),
      0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let s := stackingPhysicalWaist n m v q τ z
      ∀ k ∈ Finset.Icc 1 (m+2), |β k| ≤ L*(τ*|Real.log τ|) ∧
        ∑ j, |markWeight (ell := m+2) (k := k) s j| ≤ L*τ := by
  let K := ∑ k ∈ Finset.Icc 1 (m+2), (Fintype.card (stackMarks (m+2) (stackingHeightSourceCount n) k) : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  let L := 8*((m+2 : ℕ) : ℝ)+K*(stackSize n m*Real.exp 1)
  have hN := stackSize_pos n m
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ ht hl
  change 0 < τ at ht
  intro v q z hq hq1 hz data β s k hk
  have et : Real.exp (-|Real.log τ|) = τ := by
    rw [abs_of_nonpos (by linarith),neg_neg,Real.exp_log ht]
  obtain ⟨mass,growth⟩ := stack_physical_bounds hq hq1 ht hz et data
  have hb : |β k| ≤ L*(τ*|Real.log τ|) := by
    refine (growth k hk).trans ?_
    have : 0 ≤ K*(stackSize n m*Real.exp 1)*(τ*|Real.log τ|) := by positivity
    simp only [L]; linarith
  have hw : ∑ j, |markWeight (ell := m+2) (k := k) s j| ≤ L*τ := by
    refine (mark_mass s (A := stackSize n m*(τ*Real.exp 1)) fun j => ?_).trans ?_
    · refine le_trans ?_ (mass j.1.val.val ⟨j.1.2.1,j.1.val.2⟩)
      exact Finset.single_le_sum (f := fun l => |s j.1.val.val l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j.2)
    · have h : (Fintype.card (stackMarks (m+2) (stackingHeightSourceCount n) k) : ℝ) ≤ K :=
        Finset.single_le_sum (f := fun k =>
          (Fintype.card (stackMarks (m+2) (stackingHeightSourceCount n) k) : ℝ))
          (fun _ _ => by positivity) hk
      have h' := mul_le_mul_of_nonneg_right h
        (by positivity : 0 ≤ stackSize n m*(τ*Real.exp 1))
      have : 0 ≤ 8*((m+2 : ℕ) : ℝ)*τ := by positivity
      simp only [L]; linarith
  exact ⟨hb,hw⟩

/-- The height of a wall field in the unit `λ`. -/
theorem wall_height {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) : ∃ G : ℝ, 0 < G ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ), |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ →
    ∀ x ∈ wallRegion v (κ*Real.sqrt τ), ContDiffAt ℝ ∞ (wallField b v w) x ∧
      |wallField b v w x| ≤ G*(τ*|Real.log τ|^2)*annulusRadius (4/5) x.1 := by
  obtain ⟨C₀,hC₀,j₀⟩ := wallField_jets 0
  let M := 4+|Real.log κ|
  have hM : 0 < M := by positivity
  refine ⟨C₀*(32*L*M),by positivity,?_⟩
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
  obtain ⟨sm,bd⟩ := j₀ b v w δ0 δ1 x hx
  refine ⟨sm,?_⟩
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at bd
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
  have h₄ : sharp (κ*ρ) 0 ≤ M*s := by unfold sharp; rw [pow_zero,div_one]; exact lg
  have h₅ : 0 ≤ sharp (κ*ρ) 0 := by unfold sharp; positivity
  have h₆ : 0 ≤ |b| *(1+x.1)+∑ j, |w j| := by positivity
  calc C₀*(|b| *(1+x.1)+∑ j, |w j|)*sharp (κ*ρ) 0 ≤ C₀*(32*L*(τ*s)*r)*(M*s) := by gcongr
    _ = _ := by ring

/-- **The outer sheets of the constructed stacking.** At distance `κ√τ` from the marks of the sheet, on every
convex patch of a fixed size, up to the edge and up to infinity, the tube condition holds with the constant
`C |log τ|²/λ`. Here `f` is the sheet field in the plane. -/
theorem stacking_sheet_tube (n : ℕ → ℕ) (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ m₀ C : ℝ, 0 < δ ∧ 0 < m₀ ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m),
        0 < q → q ≤ 1 → ‖z.2.2‖ < |Real.log τ| →
        stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
        let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
          (stackingPhysicalHeightOffset n m v z) |Real.log τ|
        let a := stackingPhysicalAngle n m v z
        let s := stackingPhysicalWaist n m v q τ z
        ∀ k ∈ Finset.Icc 1 (m+2),
          let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s β k
          let marks := markAngle (ell := m+2) (k := k) a
          let f := wallField (β k) marks (markWeight s)
          (∀ x ∈ wallRegion marks (κ*Real.sqrt τ),
            outerSheet (4/5) u (cylinderPoint T₀ x) = auxSheet (4/5) f x) ∧
          ∀ {t₁ θ₁ : ℝ}, T₀ ≤ t₁ → |θ₁| ≤ Real.pi → ∀ T : Set Plane, Convex ℝ T →
            T ⊆ ball (t₁,θ₁) δ → T ⊆ wallRegion marks (κ*Real.sqrt τ) →
            patchTube (4/5) (m₀*annulusRadius (4/5) t₁)
              (C*|Real.log τ|^2/annulusRadius (4/5) t₁) f T := by
  obtain ⟨L,hL,params⟩ := stack_field_bounds n m
  obtain ⟨δ,m₀,C,hδ,hm₀,hC,h₁⟩ := wall_tube hL hκ
  refine ⟨δ,m₀,C,hδ,hm₀,hC,?_⟩
  filter_upwards [h₁,params,self_mem_nhdsWithin] with τ h₁ params ht
  change 0 < τ at ht
  intro v q z hq hq1 hz data β a s k hk u marks f
  obtain ⟨hb,hw⟩ := params v q z hq hq1 hz data k hk
  refine ⟨fun x hx => ?_,fun ht₁ hθ T hT sub reg =>
    h₁ (β k) marks (markWeight s) hb hw ht₁ hθ T hT sub reg⟩
  rw [cylinderPoint_eq hx.1]
  exact outerSheet_planar u f x hx.1 (sheet_wallField a s β (by
    have := Real.sqrt_pos.mpr ht
    positivity) hx)

end SteklovLean.Realization.Embedding
