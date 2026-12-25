module

public import SteklovLean.Realization.Finite.DoublingFreeBoundary
public import SteklovLean.Realization.Finite.SheetPointJet
public import SteklovLean.Realization.Finite.StackSheetNeumann
public import SteklovLean.Realization.Finite.StackSheetScaled

@[expose] public section

/-!
# The normal part of the position vector on the sheets of a stacking

`stack_sheet_slope`: at the points of the sheets outside the seams, `|⟨X,N⟩| ≤ (C/τ)(|X|-1)`. Near the unit sphere the
segment to the edge is used (`segment_slope`); away from it `|X|-1` is at least a multiple of the scale.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder StripJacobi BridgeScale InitialError FreeBoundary StackHalfBridge
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- **The segment to the edge.** The chart leaves the unit sphere in the direction of the position vector. -/
theorem segment_slope {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {t₀ φ T B r w₀ : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hB : 0 ≤ B) (small : B*T ≤ r/8)
    (seg : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 2 Φ (t₀+s,φ) ∧ ‖fderiv ℝ Φ (t₀+s,φ) (1,0)‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ Φ) (t₀+s,φ) (1,0) (1,0)‖ ≤ B/r)
    (n0 : ‖Φ (t₀,φ)‖ = 1) (hw : 1/4 ≤ w₀) (dir : fderiv ℝ Φ (t₀,φ) (1,0) = w₀ • Φ (t₀,φ))
    (mem : ∀ᶠ s in 𝓝[Icc 0 T] T, Φ (t₀+s,φ) ∈ M) :
    slopeAt M (Φ (t₀+T,φ)) (32*B*(1+1/r)) ∧ 1 ≤ ‖Φ (t₀+T,φ)‖ := by
  let p : Plane := (t₀,φ)
  let v : Plane := (1,0)
  have pt (s : ℝ) : p+s • v = (t₀+s,φ) := by ext <;> simp [p,v]
  let γ := fun s : ℝ => Φ (p+s • v)
  have eγ (s : ℝ) : γ s = Φ (t₀+s,φ) := by simp only [γ]; rw [pt]
  have γ0 : γ 0 = Φ (t₀,φ) := by rw [eγ,add_zero]
  have start : HasDerivWithinAt γ (w₀ • γ 0) (Icc 0 T) 0 := by
    have s₀ := (seg 0 ⟨le_rfl,hT.le⟩).1
    rw [← pt] at s₀
    have g := line_jet s₀
    have h := (g.1.differentiableAt (by norm_num)).hasDerivAt
    rw [g.2.1,pt,add_zero,dir,← γ0] at h
    exact h.hasDerivWithinAt
  have loc : tameCurve γ T B (B/r) := by
    intro s hs
    obtain ⟨j₁,j₂,j₃⟩ := seg s hs
    rw [← pt] at j₁ j₂ j₃
    obtain ⟨g₀,g₁,g₂⟩ := line_jet j₁
    exact ⟨γ,g₀,.rfl,by rw [show deriv γ s = _ from g₁]; exact j₂,
      by rw [show deriv (deriv γ) s = _ from g₂]; exact j₃⟩
  have curv : B/r*T ≤ 1/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith
  have grow := curve_growth hT loc (by linarith) start (by rw [γ0]; exact n0)
  have grow' : T/8 ≤ ‖γ T‖-1 := by
    have h₁ := mul_le_mul_of_nonneg_right curv hT.le
    have h₂ := mul_le_mul_of_nonneg_right hw hT.le
    linarith
  rw [← eγ]
  refine ⟨fun N hN n => ?_,by linarith⟩
  have main := curve_slope hT loc (show 0 < w₀ by linarith).ne' start (mem.mono fun s h => by rw [eγ]; exact h) hN n
  rw [abs_of_pos (show 0 < w₀ by linarith)] at main
  have k0 : 0 ≤ B*(1/r) := by positivity
  have b₁ : B/r/w₀ ≤ 4*(B*(1/r)) := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4*(B*(1/r)))
    calc B/r = 4*(B*(1/r))*(1/4) := by ring
      _ ≤ _ := this
  refine main.trans ?_
  calc (B+B/r/w₀)*T ≤ (4*B*(1+1/r))*T := mul_le_mul_of_nonneg_right (by linarith) hT.le
    _ ≤ (4*B*(1+1/r))*(8*(‖γ T‖-1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The sheet fields are small at distance at least `√(κτ)` from the marks. -/
theorem wall_field_small {L κ η : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ),
      |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ → ∀ r : ℝ, 0 < r → r ≤ 1 → κ*τ ≤ r^2 →
      ∀ x ∈ wallRegion v r, x.1 ≤ 17 → |wallField b v w x| ≤ η := by
  obtain ⟨C,hC,jet⟩ := wallField_jets 0
  filter_upwards [self_mem_nhdsWithin,root_log_sq_small (show 0 < η/(C*(19*L)*4) by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (Real.log κ)] with τ ht ⟨sm,hl,t1⟩ hlκ
  change 0 < τ at ht
  intro J _ b v w hb hw r hr hr1 hτ x hx high
  let l := |Real.log τ|
  change 1 ≤ l at hl
  have el : l = -Real.log τ := abs_of_nonpos (Real.log_nonpos ht.le t1.le)
  have x0 : 0 ≤ x.1 := wall_pos.trans hx.1
  have logr : |Real.log r| ≤ l := by
    have h₁ : Real.log (κ*τ) ≤ Real.log (r^2) := Real.log_le_log (by positivity) hτ
    rw [Real.log_mul hκ.ne' ht.ne',Real.log_pow] at h₁
    push_cast at h₁
    rw [abs_of_nonpos (Real.log_nonpos hr.le hr1),el]
    linarith
  have h := (jet b v w hr hr1 x hx).2
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  have t0 : 0 ≤ L*(τ*l) := by positivity
  have mass : |b| *(1+x.1)+∑ j, |w j| ≤ 19*L*(τ*l) := by
    have h₁ := mul_le_mul hb (show 1+x.1 ≤ 18 by linarith) (by linarith) t0
    have h₂ : L*τ ≤ L*(τ*l) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le hl) hL.le
    change _ ≤ L*(τ*l)*18 at h₁
    linarith
  have m0 : 0 ≤ |b| *(1+x.1)+∑ j, |w j| :=
    add_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have sh : sharp r 0 ≤ 4*l := by unfold sharp; rw [pow_zero,div_one]; linarith
  have s0 : 0 ≤ sharp r 0 := by unfold sharp; positivity
  have h₂ : τ ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left ht.le t1.le)
  rw [le_div_iff₀ (by positivity)] at sm
  calc _ ≤ C*(|b| *(1+x.1)+∑ j, |w j|)*sharp r 0 := h
    _ ≤ C*(19*L*(τ*l))*(4*l) := mul_le_mul (mul_le_mul_of_nonneg_left mass hC.le) sh s0 (by positivity)
    _ = τ*l^2*(C*(19*L)*4) := by ring
    _ ≤ Real.sqrt τ*l^2*(C*(19*L)*4) := by gcongr
    _ ≤ η := sm

/-- The distance to the origin grows along the meridians of the annulus. -/
theorem position_mono {s t φ : ℝ} (hs : T₀ ≤ s) (h : s ≤ t) :
    ‖annulusPosition (4/5) s φ‖ ≤ ‖annulusPosition (4/5) t φ‖ := by
  have n0 : 0 < neckScale (4/5) := by linarith [stack_neck]
  have s0 : 0 ≤ s := wall_pos.trans hs
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [annulusPosition_norm_sq _ (by norm_num) (by norm_num),annulusPosition_norm_sq _ (by norm_num) (by norm_num)]
  have h₁ : annulusRadius (4/5) s ≤ annulusRadius (4/5) t :=
    mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_nonneg s0,abs_of_nonneg (s0.trans h)]; exact h) n0.le
  have h₂ : 0 ≤ annulusHeight (4/5) s := by
    unfold annulusHeight
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg n0.le (sub_nonneg.mpr hs))
  have h₃ : annulusHeight (4/5) s ≤ annulusHeight (4/5) t := by
    unfold annulusHeight
    linarith [mul_le_mul_of_nonneg_left h n0.le]
  exact add_le_add (pow_le_pow_left₀ (annulusRadius_pos (by norm_num) (by norm_num) _).le h₁ 2) (pow_le_pow_left₀ h₂ h₃ 2)

/-- **The sheets of a stacking**, outside the seams. -/
theorem stack_sheet_slope {δ L : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hL : 0 < L) :
    ∃ C ζ : ℝ, 0 < C ∧ 0 < ζ ∧ ζ ≤ 1/4 ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
        {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
        {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
        sheetSetting a o p ell (Real.sqrt τ) ζ u D k → stackingScale a o p ell (Real.sqrt τ) δ u D s R →
        freeBoundary (stackSurface a o p ell (Real.sqrt τ) u D) →
        ∀ {b : ℝ} {w : stackMarks ell N k → ℝ}, |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ →
          (∀ r : ℝ, 0 < r → ∀ (x : Plane) (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) r),
            u k (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) =
              wallField b (markAngle (ell := ell) (k := k) a) w x) →
          (∀ φ : ℝ, (∀ j : stackMarks ell N k, (φ : AddCircle (2*Real.pi)) ≠ a j.1.val.val j.2) →
            stackRobinGerm φ (u k)) →
        ∀ q ∈ stackCut a o p ell (Real.sqrt τ) k (u k), stackCut a o p ell (Real.sqrt τ) k (u k) ∈ 𝓝 q →
          1 ≤ ‖outerSheet (4/5) (u k) q‖ →
          slopeAt (stackSurface a o p ell (Real.sqrt τ) u D) (outerSheet (4/5) (u k) q) (C/τ) := by
  let κ₁ := δ/270
  have hκ₁ : 0 < κ₁ := by unfold κ₁; positivity
  have hκ₂ : κ₁ ≤ 1 := by unfold κ₁; linarith
  have hκ : 0 < (κ₁/6)^2 := by positivity
  obtain ⟨r₀,K,hr₀,hK,main⟩ := wall_graph_jets (κ := (κ₁/6)^2) hL hκ (pow_le_one₀ (by positivity) (by linarith))
  obtain ⟨ε₂,hε₂,position⟩ := sheet_position
  obtain ⟨ε₃,hε₃,sphere⟩ := sphere_endpoint
  let r₁ := min r₀ 1
  have hr₁ : 0 < r₁ := by unfold r₁; positivity
  let B := 13+2*K
  have hB : 13 ≤ B := by unfold B; linarith
  let θ := 1/(8*B)
  have hθ : 0 < θ := by unfold θ; positivity
  have θ1 : θ ≤ 1/2 := by unfold θ; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have θB : B*θ = 1/8 := by unfold θ; field_simp
  let κ₂ := κ₁/3
  have hκ₃ : 0 < κ₂ := by unfold κ₂; positivity
  have hκ₄ : κ₂ ≤ 1 := by unfold κ₂; linarith
  let C₁ := 32*B+48/θ+1
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨C₁*(1+1/κ₂)+2,min (1/4) (θ*κ₂/48),by positivity,by positivity,min_le_left _ _,?_⟩
  filter_upwards [main,wall_field_small hL hκ (show 0 < min ε₂ ε₃/2 by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds,
    hrt.eventually_lt_const (show 0 < min (δ/40) r₁ by positivity)]
    with τ main field ht t1 hρ1
  change 0 < τ at ht
  intro N a o p ell u D k s R set hR free b w hb hw val rob q qmem n₁ ext
  set ρ := Real.sqrt τ with eρ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ^2 = τ := Real.sq_sqrt ht.le
  have τρ : τ ≤ ρ := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left ht.le t1.le)
  have e₁ : 40*ρ ≤ δ := by linarith [hρ1.trans_le (min_le_left _ _)]
  have e₂ : ρ ≤ r₁ := (hρ1.trans_le (min_le_right _ _)).le
  let M := stackSurface a o p ell ρ u D
  let v := markAngle (ell := ell) (k := k) a
  let f := wallField b v w
  let Ψ := auxSheet (4/5) f
  set X := outerSheet (4/5) (u k) q with hX
  have hXM : X ∈ M := .inl (mem_iUnion.mpr ⟨⟨k,set.mem⟩,mem_image_of_mem _ qmem⟩)
  have i0 : 1 ≤ 1/τ := (one_le_div₀ ht).mpr t1.le
  let φ := Real.Angle.toReal q.2
  let x : Plane := (q.1,φ)
  have hx : x ∈ upperHalf T₀ := q.1.2
  have hx' : T₀ ≤ x.1 := hx
  have ex : cylinderPoint T₀ x = q := by
    rw [cylinderPoint_eq hx]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  have px : annulusCylinderPosition (4/5) q = annulusPosition (4/5) x.1 x.2 := by
    conv_lhs => rw [← ex,cylinderPoint_eq hx]
    exact annulusCylinderPosition_coe _ _ _
  rcases le_or_gt 4 ‖annulusPosition (4/5) x.1 x.2‖ with far | near
  · have h3 : 3 ≤ ‖X‖ := set.far q qmem.1 (by rw [px]; exact far)
    refine (slopeAt_two (by linarith)).le ext ?_
    rw [le_div_iff₀ ht]
    have : 0 < C₁*(1+1/κ₂) := by positivity
    linarith
  have h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4 := by rw [px]; exact near.le
  obtain ⟨R₁,R₂,R₃⟩ := set.scale_cut (min_le_left _ _) hR hρ hδ hδ1 e₁ qmem h4
  rw [← hX] at R₁ R₂ R₃
  have R0 : 0 < R X := by linarith
  let r := min (κ₁*R X) r₁
  have hr : 0 < r := by unfold r; positivity
  have r₂ : r ≤ κ₁*R X := min_le_left _ _
  have r₃ : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have r1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have r₄ : κ₂*ρ ≤ r := by
    refine le_min ?_ ((mul_le_of_le_one_left hρ.le hκ₄).trans e₂)
    have := mul_le_mul_of_nonneg_left R₁ hκ₁.le
    unfold κ₂
    linarith
  have r₅ : (κ₁/6)^2*τ ≤ (r/2)^2 := by
    rw [← ρ2,← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have : κ₁/6*ρ = κ₂*ρ/2 := by unfold κ₂; ring
    linarith
  have reg : upperHalf T₀ ∩ closedBall x r ⊆ wallRegion v r := by
    refine ball_wallRegion h4 fun j => ?_
    have h := r₂.trans (mul_le_mul_of_nonneg_left (R₃ j) hκ₁.le)
    have e : κ₁*(10/δ*centreDistance (stackCentre a j) q) = centreDistance (stackCentre a j) q/27 := by
      have h : κ₁*(10/δ) = 1/27 := by
        unfold κ₁
        rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by norm_num)]
        ring
      rw [← mul_assoc,h]
      ring
    rw [e] at h
    linarith
  have weak {y : Plane} (hy : y ∈ wallRegion v r) : y ∈ wallRegion v (r/2) :=
    ⟨hy.1,fun j => le_trans (by linarith) (hy.2 j)⟩
  have planar (z : Plane) (hz : z ∈ wallRegion v r) : Ψ z = outerSheet (4/5) (u k) (cylinderPoint T₀ z) := by
    rw [cylinderPoint_eq hz.1]
    exact (outerSheet_planar (u k) _ z hz.1 (val r hr z hz)).symm
  have mx : x ∈ upperHalf T₀ ∩ closedBall x r := ⟨hx,mem_closedBall_self hr.le⟩
  have Xx : X = Ψ x := by rw [planar x (reg mx),ex]
  -- both cases give a constant of the form `C₁(1+1/r)`
  suffices key : slopeAt M X (C₁*(1+1/r)) by
    refine key.le ext ?_
    have h₁ : 1/r ≤ 1/κ₂*(1/τ) := by
      rw [div_mul_div_comm,mul_one]
      exact one_div_le_one_div_of_le (by positivity) ((mul_le_mul_of_nonneg_left τρ hκ₃.le).trans r₄)
    calc C₁*(1+1/r) ≤ C₁*(1/τ+1/κ₂*(1/τ)) := mul_le_mul_of_nonneg_left (add_le_add i0 h₁) hC₁.le
      _ = C₁*(1+1/κ₂)/τ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) ht.le
  have ir : 0 < 1/r := by positivity
  let T := x.1-T₀
  have T0 : 0 ≤ T := sub_nonneg.mpr hx'
  rcases le_total (θ*r) T with big | close
  · -- far from the sphere
    have W := annulus_growth (φ := φ) (by norm_num : (0:ℝ) < 4/5) (by norm_num) stack_neck (by positivity : 0 ≤ θ*r)
      ((mul_le_of_le_one_left hr.le (by linarith)).trans r1) big
    have sh := set.shift q qmem.1 h4
    rw [← hX,px] at sh
    have sh' : min (1/4) (θ*κ₂/48)*ρ ≤ θ*r/48 := by
      have h₁ := mul_le_mul_of_nonneg_right (min_le_right (1/4) (θ*κ₂/48)) hρ.le
      have h₂ := mul_le_mul_of_nonneg_left r₄ hθ.le
      linarith
    have low : θ*r/48 ≤ ‖X‖-1 := by
      have := norm_sub_norm_le (annulusPosition (4/5) x.1 φ) X
      rw [norm_sub_rev] at this
      change ‖X-annulusPosition (4/5) x.1 φ‖ ≤ _ at sh
      linarith
    refine (slopeAt_of_far (by positivity : 0 < θ*r/48) low).le ext ?_
    have h₁ : 1/(θ*r/48) = 48/θ*(1/r) := by field_simp
    rw [h₁]
    have h₂ : 0 ≤ 32*B*(1/r) := by positivity
    have h₃ : 0 ≤ 48/θ := by positivity
    unfold C₁
    linarith
  -- close to the sphere: the segment to the edge
  have T2 : T ≤ r/2 := close.trans (by linarith [mul_le_mul_of_nonneg_right θ1 hr.le])
  rcases T0.lt_or_eq with T0' | T0'
  swap
  · have rim : (q.1 : ℝ) = T₀ := by change 0 = (q.1 : ℝ)-T₀ at T0'; linarith
    have p1 : ‖annulusCylinderPosition (4/5) q‖ = 1 :=
      (annulusCylinderPosition_sphere_iff (by norm_num) (by norm_num) q).mpr rim
    have nX : ‖X‖ = 1 := by
      have hf : |f x| < ε₃ := by
        have := field b v w hb hw (r/2) (by positivity) (by linarith) r₅ x (weak (reg mx)) (by
          change (q.1 : ℝ) ≤ 17
          linarith [height_bound_of_norm (wall_pos.trans hx') near.le])
        linarith [min_le_right ε₂ ε₃]
      have xe : x = (T₀,φ) := Prod.ext rim rfl
      rw [Xx,xe]
      rw [xe] at hf
      exact sphere (by norm_num) (by norm_num) hf
    intro N' hN' _
    rw [free X hXM nX N' hN',nX]
    simp
  have inBall {s : ℝ} (hs : s ∈ Icc 0 T) : ((T₀+s,φ) : Plane) ∈ upperHalf T₀ ∩ closedBall x (r/2) := by
    refine ⟨show T₀ ≤ T₀+s by linarith [hs.1],mem_closedBall.mpr ?_⟩
    rw [Prod.dist_eq]
    refine max_le ?_ (by change dist φ φ ≤ _; rw [dist_self]; positivity)
    change |T₀+s-x.1| ≤ _
    rw [abs_le]
    have : T = x.1-T₀ := rfl
    constructor <;> linarith [hs.1,hs.2]
  have half : upperHalf T₀ ∩ closedBall x (r/2) ⊆ wallRegion v r :=
    (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))).trans reg
  have x16 : x.1 ≤ 16 := height_bound_of_norm (wall_pos.trans hx') near.le
  have seg (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiffAt ℝ 2 Ψ (T₀+s,φ) ∧ ‖fderiv ℝ Ψ (T₀+s,φ) (1,0)‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ Ψ) (T₀+s,φ) (1,0) (1,0)‖ ≤ B/r := by
    have m := inBall hs
    have hsx : T₀+s ≤ x.1 := by linarith [hs.2,show T = x.1-T₀ from rfl]
    obtain ⟨sm,one,two⟩ := main b v w hb hw (r/2) (by positivity) (by linarith) r₅ (T₀+s,φ) m.1 (fun z hz => by
      refine weak (reg ⟨hz.1,mem_closedBall.mpr ?_⟩)
      have := dist_triangle z (T₀+s,φ) x
      linarith [mem_closedBall.mp hz.2,mem_closedBall.mp m.2]) ((position_mono m.1 hsx).trans_lt near)
    have nv : ‖((1,0) : Plane)‖ = 1 := by simp [Prod.norm_def]
    refine ⟨sm,?_,?_⟩
    · have := (one (1,0)).2
      rw [nv,mul_one] at this
      exact this.trans hB
    · have h := (fderiv ℝ (fderiv ℝ Ψ) (T₀+s,φ)).le_opNorm₂ (1,0) (1,0)
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,nv,mul_one,mul_one] at h
      refine (h.trans two).trans ?_
      rw [show K/(r/2) = 2*K/r by field_simp]
      exact div_le_div_of_nonneg_right (by unfold B; linarith) hr.le
  let P : Plane := (T₀,φ)
  have mP : P ∈ upperHalf T₀ ∩ closedBall x (r/2) := by
    have := inBall (s := 0) ⟨le_rfl,T0⟩
    rwa [add_zero] at this
  have wP := half mP
  have fP : |f P| ≤ min ε₂ ε₃/2 := field b v w hb hw (r/2) (by positivity) (by linarith) r₅ P (weak wP)
    (show T₀ ≤ 17 by linarith)
  let q₀ : stackCylinder := boundaryCylinderPoint (4/5) q.2
  have lift₀ : cylinderLift q₀ q₀ = P := by
    refine Prod.ext rfl ?_
    change Real.Angle.toReal q.2+Real.Angle.toReal (q.2-q.2) = φ
    rw [sub_self,Real.Angle.toReal_zero,add_zero]
  have q₀P : cylinderPoint T₀ P = q₀ := by
    rw [cylinderPoint_eq (le_refl T₀)]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  have uP : u k q₀ = f P := by
    rw [← q₀P,cylinderPoint_eq (le_refl T₀)]
    exact val r hr P wP
  have germ := (rob φ fun j hj => by
    have h := wP.2 j
    have e : ((-v j+P.2 : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_add,Real.Angle.coe_neg]
      change -((Real.Angle.toReal (a j.1.val.val j.2) : ℝ) : Real.Angle)+(φ : Real.Angle) = 0
      rw [Real.Angle.coe_toReal,show (φ : Real.Angle) = a j.1.val.val j.2 from hj]
      exact neg_add_cancel _
    rw [e] at h
    have z : angleChord 0 = 0 := by simp [angleChord]
    rw [z] at h
    change r ≤ T₀-T₀+0 at h
    linarith).within
  have cP : ContDiffAt ℝ 2 Ψ P := by
    have := (seg 0 ⟨le_rfl,T0⟩).1
    rwa [add_zero] at this
  obtain ⟨w₀,hw₀,dir⟩ := position (c := 4/5) (f := u k) (q := q₀) (by norm_num) (by norm_num) rfl
    (by rw [uP]; linarith [min_le_left ε₂ ε₃]) (by
      rw [lift₀]
      rw [show cylinderPoint T₀ (T₀,φ) = q₀ from q₀P] at germ
      exact germ) (Φ := Ψ) (by rw [lift₀]; exact cP.differentiableAt (by norm_num)) (by
      rw [lift₀]
      filter_upwards [ball_mem_nhds P (show 0 < r/2 by positivity)] with z hz h
      have := planar z (reg ⟨h,mem_closedBall.mpr (by
        linarith [dist_triangle z P x,mem_ball.mp hz,mem_closedBall.mp mP.2])⟩)
      rw [this,cylinderPoint_eq h])
  rw [lift₀] at dir
  have nP : ‖Ψ P‖ = 1 := sphere (by norm_num) (by norm_num) (show |f P| < ε₃ by linarith [min_le_right ε₂ ε₃])
  have eT : ((T₀+T,φ) : Plane) = x := Prod.ext (show T₀+(x.1-T₀) = x.1 by ring) rfl
  have mem : ∀ᶠ s in 𝓝[Icc 0 T] T, Ψ (T₀+s,φ) ∈ M := by
    have cp : Continuous (cylinderPoint T₀) := by
      unfold cylinderPoint
      exact (Continuous.subtype_mk (continuous_const.max continuous_fst) _).prodMk
        ((AddCircle.continuous_mk' (2*Real.pi)).comp continuous_snd)
    have lim : Tendsto (fun s : ℝ => cylinderPoint T₀ (T₀+s,φ)) (𝓝[Icc 0 T] T) (𝓝 q) := by
      have c : Continuous (fun s : ℝ => cylinderPoint T₀ (T₀+s,φ)) := cp.comp (by fun_prop)
      have := c.continuousAt.tendsto (x := T)
      rw [eT,ex] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [lim.eventually n₁,self_mem_nhdsWithin] with s h₁ h₂
    rw [planar _ (half (inBall h₂))]
    exact .inl (mem_iUnion.mpr ⟨⟨k,set.mem⟩,mem_image_of_mem _ h₁⟩)
  have fin := (segment_slope T0' hr (by linarith) (by
    have := mul_le_mul_of_nonneg_left close (by linarith : 0 ≤ B)
    rw [← mul_assoc,θB] at this
    linarith) seg nP hw₀ dir mem).1
  rw [eT,← Xx] at fin
  refine fin.le ext (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold C₁
  linarith [show 0 < 48/θ by positivity]

end SteklovLean.Realization.Finite.StackOuter
