module

public import SteklovLean.Realization.Finite.SheetPatch

@[expose] public section

/-!
# The end regions of an outer sheet

On `t ≥ t₀+1` the weighted normalized curvature of a sheet is estimated in unit patches of the coordinates
`(t,θ)`: by `wallBound` where `|Y| ≤ 4` and by `endBound` where `|Y| ≥ 4`. The two pieces are joined at a point
of the level set `|Y| = 4`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

theorem normalPhase_contDiff (c : ℝ) : ContDiff ℝ ∞ (normalPhase c) := by
  have vec {g₀ g₁ g₂ : Plane → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂) :
      ContDiff ℝ ∞ fun y => (WithLp.toLp 2 ![g₀ y,g₁ y,g₂ y] : ExteriorAmbient) := by
    refine contDiff_euclidean.mpr fun i => ?_
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have co : ContDiff ℝ ∞ fun y : Plane => Real.cos y.2 := Real.contDiff_cos.comp contDiff_snd
  have si : ContDiff ℝ ∞ fun y : Plane => Real.sin y.2 := Real.contDiff_sin.comp contDiff_snd
  have ch : ContDiff ℝ ∞ fun y : Plane => Real.cosh y.1 := Real.contDiff_cosh.comp contDiff_fst
  have sh : ContDiff ℝ ∞ fun y : Plane => Real.sinh y.1 := Real.contDiff_sinh.comp contDiff_fst
  have ci : ContDiff ℝ ∞ fun y : Plane => (Real.cosh y.1)⁻¹ := ch.inv fun y => (Real.cosh_pos _).ne'
  have th : ContDiff ℝ ∞ fun y : Plane => Real.tanh y.1 := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact sh.div ch fun y => (Real.cosh_pos _).ne'
  refine ContDiff.prodMk ?_ (vec (ci.neg.mul co) (ci.neg.mul si) th)
  exact vec ((contDiff_const.mul ch).mul co) ((contDiff_const.mul ch).mul si)
    (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const)))

/-- Smoothness and orientation of the graph where the auxiliary map is the Euclidean one. -/
theorem flat_orientation {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {f : Plane → ℝ} {x : Plane} (hf : ContDiffAt ℝ 2 f x)
    (hs : |f x*curvature c x.1| ≤ 1/2) (he : auxSheet c f =ᶠ[𝓝 x] sheet c f) :
    ContDiffAt ℝ 2 (auxSheet c f) x ∧
      0 < detJet (jet (referenceNormal c f x.1 x.2) (auxSheet c f) x.1 x.2 1) ∧
      0 < inner ℝ (oriented (jet (referenceNormal c f x.1 x.2) (auxSheet c f) x.1 x.2 1))
        (referenceNormal c f x.1 x.2) := by
  have ph : ContDiffAt ℝ 2 (normalPhase c) x := (normalPhase_contDiff _).contDiffAt.of_le (by simp)
  have smooth : ContDiffAt ℝ 2 (sheet c f) x := ph.fst.add (hf.smul ph.snd)
  have smooth' : ContDiffAt ℝ 2 (auxSheet c f) x := smooth.congr_of_eventuallyEq he
  let n := referenceNormal c f x.1 x.2
  have e : jet n (auxSheet c f) x.1 x.2 1 = jet n (sheet c f) x.1 x.2 1 := by
    rw [jet_eq (t := x.1) (θ := x.2) smooth' n 1,jet_eq (t := x.1) (θ := x.2) smooth n 1]
    change linearJet n 1 (fderiv ℝ (auxSheet c f) x) (fderiv ℝ (fderiv ℝ (auxSheet c f)) x) =
      linearJet n 1 (fderiv ℝ (sheet c f) x) (fderiv ℝ (fderiv ℝ (sheet c f)) x)
    rw [he.fderiv_eq,he.fderiv.fderiv_eq]
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun s => f (s,x.2)) (fderiv ℝ f (x.1,x.2) (1,0)) x.1 :=
    HasFDerivAt.comp_hasDerivAt x.1 (f := fun s : ℝ => (s,x.2)) hd
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have hq : HasDerivAt (fun s => f (x.1,s)) (fderiv ℝ f (x.1,x.2) (0,1)) x.2 :=
    HasFDerivAt.comp_hasDerivAt x.2 (f := fun s : ℝ => (x.1,s)) hd
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  have reg : regularJet (jet n (sheet c f) x.1 x.2 1) :=
    unit_normal (f := fun s t => f (s,t)) hc hc1 hp hq hs
  have det : 0 < detJet (jet n (sheet c f) x.1 x.2 1) :=
    lt_of_lt_of_le (by have := annulusRadius_pos hc hc1 x.1; positivity)
      (gram_lower (f := fun s t => f (s,t)) hc hc1 hp hq hs)
  refine ⟨smooth',?_,?_⟩
  · change 0 < detJet (jet n (auxSheet c f) x.1 x.2 1)
    rw [e]
    exact det
  · change 0 < inner ℝ (oriented (jet n (auxSheet c f) x.1 x.2 1)) n
    rw [e,oriented_eq reg det]
    change 0 < inner ℝ n n
    rw [real_inner_self_eq_norm_sq,show ‖n‖ = 1 from reg.1]
    norm_num

theorem position_sq (x : Plane) : ‖annulusPosition (4/5) x.1 x.2‖^2 =
    annulusRadius (4/5) x.1^2+annulusHeight (4/5) x.1^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [annulusPosition,annulusCoordinates,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  linear_combination annulusRadius (4/5) x.1^2*Real.sin_sq_add_cos_sq x.2

theorem radius_growth {s : ℝ} (hs : 0 ≤ s) :
    annulusRadius (4/5) (T₀+s) ≤ 4/5*Real.exp s ∧ annulusHeight (4/5) (T₀+s) = 3/5+12/25*s := by
  have n : neckScale (4/5) = 12/25 := by
    unfold neckScale
    rw [sqrt_wall]
    norm_num
  have c₀ : annulusRadius (4/5) T₀ = 4/5 := annulusRadius_boundary (by norm_num) (by norm_num)
  constructor
  · have h : Real.cosh (T₀+s) ≤ Real.cosh T₀*Real.exp s := by
      rw [Real.cosh_eq,Real.cosh_eq,Real.exp_add]
      have h₁ : Real.exp (-(T₀+s)) ≤ Real.exp (-T₀)*Real.exp s := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have h' := mul_le_mul_of_nonneg_left h (by rw [n]; norm_num : 0 ≤ neckScale (4/5))
    have e : neckScale (4/5)*(Real.cosh T₀*Real.exp s) = 4/5*Real.exp s := by
      rw [← mul_assoc]
      exact congrArg (· *Real.exp s) c₀
    exact h'.trans_eq e
  · unfold annulusHeight
    rw [n,sqrt_wall]
    ring


theorem level_high {x : Plane} (h₀ : T₀ ≤ x.1) (h : 4 ≤ ‖annulusPosition (4/5) x.1 x.2‖) :
    T₀+5/4 ≤ x.1 := by
  by_contra! hlt
  obtain ⟨a₁,a₂⟩ := radius_growth (s := x.1-T₀) (by linarith)
  rw [add_sub_cancel] at a₁ a₂
  have a₃ : annulusRadius (4/5) x.1 ≤ 3 := by
    refine a₁.trans ?_
    have h₁ : Real.exp (x.1-T₀) ≤ Real.exp 1*Real.exp (1/4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h₂ : Real.exp (1/4) ≤ 4/3 := by
      have := Real.one_sub_le_exp_neg (1/4)
      rw [Real.exp_neg] at this
      have p := Real.exp_pos (1/4)
      have q := mul_le_mul_of_nonneg_right this p.le
      rw [inv_mul_cancel₀ p.ne'] at q
      linarith
    have h₃ := mul_le_mul Real.exp_one_lt_d9.le h₂ (Real.exp_pos _).le (by norm_num)
    linarith
  have a₄ := annulusRadius_pos (by norm_num : (0:ℝ) < 4/5) (by norm_num) x.1
  have b₁ := pow_le_pow_left₀ a₄.le a₃ 2
  have b₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 3/5+12/25*(x.1-T₀)) (show _ ≤ (6/5:ℝ) by linarith) 2
  have b₃ := pow_le_pow_left₀ (by norm_num) h 2
  rw [position_sq,a₂] at b₃
  norm_num at b₁ b₂ b₃
  linarith

/-- The factor between the two normalizations on the compact part. -/
theorem end_factor (δ : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc T₀ 16, ∀ t' ∈ Icc T₀ 16,
    |Real.exp (δ*t)*(annulusRadius (4/5) t/r)^2| ≤ K ∧
    |Real.exp (δ*t)*(annulusRadius (4/5) t/r)^2-Real.exp (δ*t')*(annulusRadius (4/5) t'/r)^2| ≤
      K*|t-t'| := by
  let g : ℝ → ℝ := fun t => Real.exp (δ*t)*(annulusRadius (4/5) t/r)^2
  have hg : ContDiff ℝ 1 g := by
    refine ContDiff.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) (ContDiff.pow ?_ 2)
    exact (contDiff_const.mul Real.contDiff_cosh).div_const r
  obtain ⟨K₁,h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc T₀ 16) hg.continuous.continuousOn
  obtain ⟨K₂,h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc T₀ 16)
    (hg.continuous_deriv le_rfl).continuousOn
  refine ⟨|K₁|+|K₂|,by positivity,fun t ht t' ht' => ⟨?_,?_⟩⟩
  · exact (h₁ t ht).trans (by linarith [le_abs_self K₁,abs_nonneg K₂])
  · have h := (convex_Icc T₀ 16).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hg.differentiable one_ne_zero) z) h₂ ht' ht
    refine (show |g t-g t'| ≤ _ from h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [le_abs_self K₂,abs_nonneg K₁]

/-- **The weighted source on the end region**, in unit patches of `(t,θ)`. -/
theorem end_estimate {α ρ₀ : ℝ} (δ : ℝ) (ha : 0 < α) (ha1 : α < 1) (hρ₀ : 0 < ρ₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ {J : Type} [Fintype J] {b κ₀ τ B : ℝ} {v w : J → ℝ}, 0 ≤ B →
      κ₀*τ ≤ r₀^2 → wallBound α ρ₀ κ₀ τ B v (wallField b v w) → endBound α δ B (wallField b v w) →
      (∀ x : Plane, T₀+1 ≤ x.1 → |wallField b v w x*curvature (4/5) x.1| ≤ 1/2) →
      let f := wallField b v w
      ∀ x : Plane, T₀+1 ≤ x.1 → (ContDiffAt ℝ 2 (auxSheet (4/5) f) x ∧
        0 < detJet (jet (referenceNormal (4/5) f x.1 x.2) (auxSheet (4/5) f) x.1 x.2 1) ∧
        0 < inner ℝ (oriented (jet (referenceNormal (4/5) f x.1 x.2) (auxSheet (4/5) f) x.1 x.2 1))
          (referenceNormal (4/5) f x.1 x.2)) ∧
        |weightedAux δ (4/5) f x| ≤ C*B ∧
        ∀ y : Plane, T₀+1 ≤ y.1 → dist x y ≤ 1 →
          |weightedAux δ (4/5) f x-weightedAux δ (4/5) f y| ≤ C*B*dist x y^α := by
  let r₀ := min (ρ₀/2) (1/16)
  have hr : 0 < r₀ := by unfold r₀; positivity
  have r₁ : 2*r₀ ≤ ρ₀ := by linarith [min_le_left (ρ₀/2) (1/16)]
  have r₂ : r₀ ≤ 1/16 := min_le_right _ _
  obtain ⟨K,hK,fac⟩ := end_factor δ hr
  have ρp : 0 < r₀^α := Real.rpow_pos_of_pos hr α
  let K₁ := K*(1+1/r₀^α)+1
  have hK₁ : 1 ≤ K₁ := by unfold K₁; linarith [show 0 ≤ K*(1+1/r₀^α) by positivity]
  refine ⟨2*K₁*(1+1/r₀^α),r₀,by positivity,hr,?_⟩
  intro J _ b κ₀ τ B v w hB hτ est est' small f
  let E : Set Plane := {x | T₀+1 ≤ x.1}
  let G := weightedAux δ (4/5) f
  have hE : Convex ℝ E := by
    intro x hx y hy a b ha hb hab
    change T₀+1 ≤ a*x.1+b*y.1
    have h₁ : a*(T₀+1) ≤ a*x.1 := mul_le_mul_of_nonneg_left hx ha
    have h₂ : b*(T₀+1) ≤ b*y.1 := mul_le_mul_of_nonneg_left hy hb
    have h₃ : a*(T₀+1)+b*(T₀+1) = T₀+1 := by rw [← add_mul,hab,one_mul]
    linarith
  have wall (r : ℝ) (hr : r ≤ 1) (x : Plane) (hx : x ∈ E) : x ∈ wallRegion v r := by
    have h : T₀+1 ≤ x.1 := hx
    refine ⟨by linarith,fun j => ?_⟩
    have : 0 ≤ angleChord ((-v j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
    linarith
  -- the patch at a point
  have patch (x : Plane) (hx : x ∈ E) : IsOpen (interior (E ∩ closedBall x r₀)) ∧
      Convex ℝ (interior (E ∩ closedBall x r₀)) ∧ E ∩ closedBall x r₀ ⊆
        closure (interior (E ∩ closedBall x r₀)) ∧
      ∀ y ∈ interior (E ∩ closedBall x r₀), ∀ z ∈ interior (E ∩ closedBall x r₀), dist y z ≤ 2*r₀ := by
    have hv : Convex ℝ (E ∩ closedBall x r₀) := hE.inter (convex_closedBall x r₀)
    have ne : (interior (E ∩ closedBall x r₀)).Nonempty := by
      refine ⟨(x.1+r₀/2,x.2),mem_interior.mpr ⟨{y | T₀+1 < y.1} ∩ ball x r₀,fun y h =>
        ⟨(show T₀+1 < y.1 from h.1).le,ball_subset_closedBall h.2⟩,
        (isOpen_lt continuous_const continuous_fst).inter isOpen_ball,?_,?_⟩⟩
      · change T₀+1 < x.1+r₀/2
        have : T₀+1 ≤ x.1 := hx
        linarith
      · rw [mem_ball,Prod.dist_eq]
        refine max_lt ?_ (by simpa using hr)
        change dist (x.1+r₀/2) x.1 < r₀
        rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith)]
        linarith
    refine ⟨isOpen_interior,hv.interior,?_,fun y hy z hz => ?_⟩
    · rw [hv.closure_interior_eq_closure_of_nonempty_interior ne]
      exact subset_closure
    · have h₁ := mem_closedBall.mp (interior_subset hy).2
      have h₂ := mem_closedBall.mp (interior_subset hz).2
      linarith [dist_triangle_right y z x]
  have lowT (x : Plane) (hx : x ∈ E) := by
    obtain ⟨o,cv,cl,dm⟩ := patch x hx
    exact est r₀ hr (by linarith) hτ (interior (E ∩ closedBall x r₀))
      {y | y ∈ E ∩ closedBall x r₀ ∧ ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4} o cv dm
      (fun y hy z hz => (dm y hy z hz).trans r₁)
      (fun y hy => wall r₀ (by linarith) y (interior_subset hy).1) (fun y hy => cl hy.1)
      (fun y hy => wall r₀ (by linarith) y hy.1.1) (fun y hy => hy.2)
  have highT (x : Plane) (hx : x ∈ E) (hxh : T₀+9/8 ≤ x.1) := by
    obtain ⟨o,cv,cl,dm⟩ := patch x hx
    refine est' (max x.1 (T₀+2)) x.2 (le_max_right _ _) (interior (E ∩ closedBall x r₀))
      {y | y ∈ E ∩ closedBall x r₀ ∧ 4 ≤ ‖annulusPosition (4/5) y.1 y.2‖} o cv ?_ (fun y hy => cl hy.1)
      (fun y hy => hy.2)
    intro y hy
    have h₁ := mem_closedBall.mp (interior_subset hy).2
    have h₂ : dist x (max x.1 (T₀+2),x.2) ≤ 7/8 := by
      rw [Prod.dist_eq]
      refine max_le ?_ (by rw [dist_self]; norm_num)
      change dist x.1 (max x.1 (T₀+2)) ≤ _
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (by linarith [le_max_left x.1 (T₀+2)])]
      have : max x.1 (T₀+2) ≤ x.1+7/8 := max_le (by linarith) (by linarith)
      linarith
    rw [mem_ball]
    linarith [dist_triangle y x (max x.1 (T₀+2),x.2)]
  have up {x : Plane} (hx : x ∈ E) (h : 4 ≤ ‖annulusPosition (4/5) x.1 x.2‖) : T₀+9/8 ≤ x.1 := by
    have h₁ : T₀+1 ≤ x.1 := hx
    linarith [level_high (by linarith) h]
  have self (x : Plane) : x ∈ closedBall x r₀ := mem_closedBall_self hr.le
  -- one side of the level set
  have same (x y : Plane) (hx : x ∈ E) (hy : y ∈ E) (hd : dist x y ≤ r₀)
      (h : (‖annulusPosition (4/5) x.1 x.2‖ ≤ 4 ∧ ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4) ∨
        (4 ≤ ‖annulusPosition (4/5) x.1 x.2‖ ∧ 4 ≤ ‖annulusPosition (4/5) y.1 y.2‖)) :
      |G x| ≤ K₁*B ∧ |G x-G y| ≤ K₁*B*dist x y^α := by
    have dy : y ∈ closedBall x r₀ := mem_closedBall'.mpr hd
    have d0 : 0 ≤ dist x y := dist_nonneg
    have dα : 0 ≤ dist x y^α := Real.rpow_nonneg d0 α
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · obtain ⟨_,_,g₃,g₄⟩ := lowT x hx
      obtain ⟨p₁,p₂⟩ := patch_values g₃ g₄
      have mx : x ∈ {y | y ∈ E ∩ closedBall x r₀ ∧ ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4} :=
        ⟨⟨hx,self x⟩,h₁⟩
      have my : y ∈ {y | y ∈ E ∩ closedBall x r₀ ∧ ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4} :=
        ⟨⟨hy,dy⟩,h₂⟩
      let g : ℝ → ℝ := fun t => Real.exp (δ*t)*(annulusRadius (4/5) t/r₀)^2
      let Q : Plane → ℝ := fun x => auxSource (4/5) f x.1 x.2 r₀
      have eq (z : Plane) : G z = g z.1*Q z := by
        change Real.exp (δ*z.1)*(_*annulusRadius (4/5) z.1^2*_) =
          Real.exp (δ*z.1)*(annulusRadius (4/5) z.1/r₀)^2*(_*r₀^2*_)
        have e : (annulusRadius (4/5) z.1/r₀)^2*r₀^2 = annulusRadius (4/5) z.1^2 := by
          rw [← mul_pow,div_mul_cancel₀ _ hr.ne']
        rw [← e]
        ring
      have t (z : Plane) (hz : z ∈ E) (h : ‖annulusPosition (4/5) z.1 z.2‖ ≤ 4) : z.1 ∈ Icc T₀ 16 := by
        have h₁ : T₀+1 ≤ z.1 := hz
        exact ⟨by linarith,height_bound_of_norm (by linarith [wall_pos]) h⟩
      have f₁ := fac x.1 (t x hx h₁) y.1 (t y hy h₂)
      have f₂ := (fac y.1 (t y hy h₂) x.1 (t x hx h₁)).1
      have q₁ : |Q x| ≤ B := p₁ x mx
      have q₂ : |Q x-Q y| ≤ B*(dist x y/r₀)^α := p₂ x mx y my
      constructor
      · rw [eq,abs_mul]
        calc |g x.1| *|Q x| ≤ K*B := mul_le_mul f₁.1 q₁ (abs_nonneg _) hK
          _ ≤ K₁*B := mul_le_mul_of_nonneg_right (by
            unfold K₁
            have : 0 ≤ K*(1/r₀^α) := by positivity
            linarith) hB
      · rw [eq,eq]
        have e : g x.1*Q x-g y.1*Q y = (g x.1-g y.1)*Q x+g y.1*(Q x-Q y) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        have dd : dist x y ≤ dist x y^α := by
          calc dist x y = dist x y^(1:ℝ) := (Real.rpow_one _).symm
            _ ≤ dist x y^α := Real.rpow_le_rpow_of_exponent_ge' d0 (by linarith) ha.le ha1.le
        have u₁ : |g x.1-g y.1| ≤ K*dist x y^α := by
          refine f₁.2.trans (mul_le_mul_of_nonneg_left (le_trans ?_ dd) hK)
          rw [← Real.dist_eq]
          exact le_max_left _ _
        have u₂ := mul_le_mul u₁ q₁ (abs_nonneg _) (by positivity)
        have u₃ := mul_le_mul f₂ q₂ (abs_nonneg _) hK
        have u₄ : (dist x y/r₀)^α = dist x y^α*(1/r₀^α) := by
          rw [Real.div_rpow d0 hr.le,mul_one_div]
        rw [u₄] at u₃
        have u₅ : K₁*B*dist x y^α = K*dist x y^α*B+K*(B*(dist x y^α*(1/r₀^α)))+B*dist x y^α := by
          unfold K₁; ring
        rw [u₅]
        have : 0 ≤ B*dist x y^α := mul_nonneg hB dα
        linarith
    · obtain ⟨_,g₃,g₄⟩ := highT x hx (up hx h₁)
      obtain ⟨p₁,p₂⟩ := patch_values g₃ g₄
      have a₁ := p₁ x ⟨⟨hx,self x⟩,h₁⟩
      have a₂ := p₂ x ⟨⟨hx,self x⟩,h₁⟩ y ⟨⟨hy,dy⟩,h₂⟩
      rw [div_one] at a₂
      have b₁ : B ≤ K₁*B := le_mul_of_one_le_left hB hK₁
      exact ⟨a₁.trans b₁,a₂.trans (mul_le_mul_of_nonneg_right b₁ dα)⟩
  have value (x : Plane) (hx : x ∈ E) : |G x| ≤ K₁*B := by
    rcases le_total ‖annulusPosition (4/5) x.1 x.2‖ 4 with h | h
    · exact (same x x hx hx (by rw [dist_self]; exact hr.le) (.inl ⟨h,h⟩)).1
    · exact (same x x hx hx (by rw [dist_self]; exact hr.le) (.inr ⟨h,h⟩)).1
  have pos : Continuous fun x : Plane => ‖annulusPosition (4/5) x.1 x.2‖ :=
    (normalPhase_contDiff (4/5)).continuous.fst.norm
  have near (x y : Plane) (hx : x ∈ E) (hy : y ∈ E) (hd : dist x y ≤ r₀) :
      |G x-G y| ≤ 2*(K₁*B*dist x y^α) := by
    have p0 : 0 ≤ K₁*B*dist x y^α := by positivity
    have cross (h : 4 ∈ uIcc ‖annulusPosition (4/5) x.1 x.2‖ ‖annulusPosition (4/5) y.1 y.2‖) :
        |G x-G y| ≤ 2*(K₁*B*dist x y^α) := by
      have cs : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
      obtain ⟨z,hz,ez⟩ : ∃ z ∈ segment ℝ x y, ‖annulusPosition (4/5) z.1 z.2‖ = 4 := by
        rcases le_total ‖annulusPosition (4/5) x.1 x.2‖ ‖annulusPosition (4/5) y.1 y.2‖ with o | o
        · rw [uIcc_of_le o] at h
          exact cs.intermediate_value (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) pos.continuousOn h
        · rw [uIcc_of_ge o] at h
          exact cs.intermediate_value (right_mem_segment ℝ x y) (left_mem_segment ℝ x y) pos.continuousOn h
      have zE := hE.segment_subset hx hy hz
      have d₁ : dist x z ≤ dist x y := by
        rw [dist_comm x z]
        exact mem_closedBall.mp (segment_subset_closedBall_left x y hz)
      have d₂ : dist z y ≤ dist x y := mem_closedBall.mp (segment_subset_closedBall_right x y hz)
      have s₁ : |G x-G z| ≤ K₁*B*dist x z^α := by
        refine (same x z hx zE (d₁.trans hd) ?_).2
        rw [ez]
        exact (le_total ‖annulusPosition (4/5) x.1 x.2‖ 4).imp (⟨·,le_rfl⟩) (⟨·,le_rfl⟩)
      have s₂ : |G z-G y| ≤ K₁*B*dist z y^α := by
        refine (same z y zE hy (d₂.trans hd) ?_).2
        rw [ez]
        exact (le_total ‖annulusPosition (4/5) y.1 y.2‖ 4).imp (⟨le_rfl,·⟩) (⟨le_rfl,·⟩)
      have m₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg d₁ ha.le)
        (by positivity : 0 ≤ K₁*B)
      have m₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg d₂ ha.le)
        (by positivity : 0 ≤ K₁*B)
      linarith [abs_sub_le (G x) (G z) (G y)]
    rcases le_total ‖annulusPosition (4/5) x.1 x.2‖ 4 with h₁ | h₁ <;>
      rcases le_total ‖annulusPosition (4/5) y.1 y.2‖ 4 with h₂ | h₂
    · linarith [(same x y hx hy hd (.inl ⟨h₁,h₂⟩)).2]
    · exact cross (mem_uIcc.mpr (.inl ⟨h₁,h₂⟩))
    · exact cross (mem_uIcc.mpr (.inr ⟨h₂,h₁⟩))
    · linarith [(same x y hx hy hd (.inr ⟨h₁,h₂⟩)).2]
  intro x hx
  refine ⟨?_,?_,fun y hy hd => ?_⟩
  · rcases le_total ‖annulusPosition (4/5) x.1 x.2‖ 4 with h | h
    · obtain ⟨g₁,_⟩ := lowT x hx
      exact (g₁ x ⟨⟨hx,self x⟩,h⟩).2
    · obtain ⟨g₁,_⟩ := highT x hx (up hx h)
      exact flat_orientation (by norm_num) (by norm_num) ((wallField_solution b v w one_pos le_rfl (wall 1 le_rfl x hx)).1.of_le
        (by simp)) (small x hx) (g₁ x ⟨⟨hx,self x⟩,h⟩).2
  · refine (value x hx).trans (mul_le_mul_of_nonneg_right ?_ hB)
    have : 0 ≤ K₁*(1/r₀^α) := by positivity
    linarith
  · have dα : 0 ≤ dist x y^α := Real.rpow_nonneg dist_nonneg α
    have k0 : 0 ≤ K₁*B := by positivity
    have e : 2*K₁*(1+1/r₀^α)*B*dist x y^α =
        2*(K₁*B*dist x y^α)+2*(K₁*B)*(dist x y^α*(1/r₀^α)) := by ring
    rw [e]
    by_cases h : dist x y ≤ r₀
    · have : 0 ≤ 2*(K₁*B)*(dist x y^α*(1/r₀^α)) := by positivity
      linarith [near x y hx hy h]
    · have one : 1 ≤ dist x y^α*(1/r₀^α) := by
        rw [mul_one_div,one_le_div ρp]
        exact Real.rpow_le_rpow hr.le (not_le.mp h).le ha.le
      have h₁ := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ 2*(K₁*B))
      have h₂ := abs_sub (G x) (G y)
      have : 0 ≤ 2*(K₁*B*dist x y^α) := by positivity
      linarith [value x hx,value y hy]

end SteklovLean.Realization.Finite.StackOuter
