module

public import SteklovLean.Realization.Finite.ArticleHalfBridgeScale

@[expose] public section

/-!
# The scale function on a collar is Lipschitz

On the collar of a half bridge the scale function is `a cosh σ`, read at the horizontal point through the inverse
of the corrected projection, and blended with the radius. The radius is `F(σ,φ)` with `∂F/∂σ ≥ (a/2) sinh σ` and with
an angular part of Lipschitz constant `O(a)`. Hence `a cosh σ` is Lipschitz in the horizontal point with an absolute constant.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Lipschitz bounds for the two angular profiles of the half bridge. -/
theorem half_profiles {φ ψ : ℝ} (hφ : |φ| ≤ Real.pi/2) (hψ : |ψ| ≤ Real.pi/2) :
    |articleBridgeHalfA φ-articleBridgeHalfA ψ| ≤ 2*|φ-ψ| ∧
      |articleBridgeHalfE φ-articleBridgeHalfE ψ| ≤ 12*|φ-ψ| := by
  have p4 := Real.pi_le_four
  have p0 := Real.pi_pos
  have mem {x : ℝ} (h : |x| ≤ Real.pi/2) : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := abs_le.mp h
  have key {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
      (hb : ∀ x ∈ Icc (-(Real.pi/2)) (Real.pi/2), |f' x| ≤ C) : |f φ-f ψ| ≤ C*|φ-ψ| := by
    have h := (convex_Icc (-(Real.pi/2)) (Real.pi/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (C := C) (fun x _ => (hf x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx) (mem hψ) (mem hφ)
    simpa only [Real.norm_eq_abs] using h
  have two {x : ℝ} (hx : x ∈ Icc (-(Real.pi/2)) (Real.pi/2)) : |x| ≤ 2 := by
    have := abs_le.mpr hx
    linarith
  constructor
  · refine key (f' := fun x => -(x*Real.cos x)) (fun x => ?_) (fun x hx => ?_)
    · have h := ((Real.hasDerivAt_cos x).neg).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x))
      refine h.congr_deriv ?_
      ring
    · rw [abs_neg,abs_mul]
      calc |x| * |Real.cos x| ≤ 2*1 := mul_le_mul (two hx) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
  · refine key (f' := fun x => (x/2)*Real.cos x-(Real.pi^2/8-x^2/2)*Real.sin x) (fun x => ?_) (fun x hx => ?_)
    · have h₁ : HasDerivAt (fun x : ℝ => 3/2+Real.pi^2/8-x^2/2) (-x) x := by
        have h := ((hasDerivAt_pow 2 x).div_const 2).const_sub (3/2+Real.pi^2/8)
        refine h.congr_deriv ?_
        simp
      have h₂ : HasDerivAt (fun x : ℝ => (3/2)*x) (3/2) x := by
        simpa using (hasDerivAt_id' x).const_mul (3/2:ℝ)
      have h := (h₁.mul (Real.hasDerivAt_cos x)).add (h₂.mul (Real.hasDerivAt_sin x))
      refine h.congr_deriv ?_
      ring
    · have h₂ : |Real.pi^2/8-x^2/2| ≤ 4 := by
        have a₁ : x^2 ≤ 2^2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) (two hx) 2
        have a₂ : Real.pi^2 ≤ 4^2 := pow_le_pow_left₀ p0.le p4 2
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg x,sq_nonneg Real.pi]
      have h₁ : |x/2| ≤ 1 := by rw [abs_div,abs_two]; linarith [two hx]
      calc |(x/2)*Real.cos x-(Real.pi^2/8-x^2/2)*Real.sin x| ≤
          |(x/2)*Real.cos x|+|(Real.pi^2/8-x^2/2)*Real.sin x| := abs_sub _ _
        _ ≤ 1*1+4*1 := by
            rw [abs_mul,abs_mul]
            exact add_le_add (mul_le_mul h₁ (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num))
              (mul_le_mul h₂ (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num))
        _ ≤ 12 := by norm_num

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1+1) ≤ ρ) (hd : |d| = 1)

include hc he hs hn hm ha hk hb in
/-- The angular part of the corrected radius. -/
theorem factor_angle {σ φ ψ : ℝ} (hφ : |φ| ≤ Real.pi/2) (hψ : |ψ| ≤ Real.pi/2) :
    |forcedFactor χ a k c σ φ-forcedFactor χ a k c σ ψ| ≤ a*|φ-ψ| := by
  obtain ⟨p₁,p₂⟩ := half_profiles hφ hψ
  have ch := Real.cosh_pos σ
  have ch1 := Real.one_le_cosh σ
  have cinv : (Real.cosh σ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ch1
  have cinv0 : 0 ≤ (Real.cosh σ)⁻¹ := (inv_pos.mpr ch).le
  have th : |Real.tanh σ| ≤ 1 := (Real.abs_tanh_lt_one σ).le
  have cos2 : |Real.cos (2*φ)-Real.cos (2*ψ)| ≤ 2*|φ-ψ| := by
    have h := Real.abs_cos_sub_cos_le (2*φ) (2*ψ)
    rwa [← mul_sub,abs_mul,abs_two] at h
  have sin1 : |Real.sin φ-Real.sin ψ| ≤ |φ-ψ| := Real.abs_sin_sub_sin_le φ ψ
  have shift : |forceHeight χ a 0 c σ φ/Real.cosh σ-forceHeight χ a 0 c σ ψ/Real.cosh σ| ≤ 2*a*|c| * |φ-ψ| := by
    have h := force_radial_shift hc he hs hn hm ha 0 c σ (Real.pi/2)
    rw [abs_zero,zero_add,force_half_formula,Real.sin_pi_div_two,mul_one] at h
    rw [force_half_formula,force_half_formula]
    have e : 2*Real.pi*a*c*(2*forceW χ σ)*Real.sin φ/Real.cosh σ-
        2*Real.pi*a*c*(2*forceW χ σ)*Real.sin ψ/Real.cosh σ =
        2*Real.pi*a*c*(2*forceW χ σ)/Real.cosh σ*(Real.sin φ-Real.sin ψ) := by ring
    rw [e,abs_mul]
    exact mul_le_mul h sin1 (abs_nonneg _) (by positivity)
  have raw : |articleHalfBridgeXFactor a k σ φ-articleHalfBridgeXFactor a k σ ψ| ≤ a^2*(14+|k|/2)*|φ-ψ| := by
    have e : articleHalfBridgeXFactor a k σ φ-articleHalfBridgeXFactor a k σ ψ =
        -(a^2*((articleBridgeHalfA φ-articleBridgeHalfA ψ)+
          (Real.cosh σ)⁻¹*(Real.cosh σ)⁻¹*(articleBridgeHalfE φ-articleBridgeHalfE ψ)+
          (Real.cosh σ)⁻¹*((1/4)*k*Real.tanh σ)*(Real.cos (2*φ)-Real.cos (2*ψ)))) := by
      unfold articleHalfBridgeXFactor articleBridgeSphereCorrection
      field_simp
      ring
    rw [e,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg a),mul_assoc (a^2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    have t₂ : |(Real.cosh σ)⁻¹*(Real.cosh σ)⁻¹*(articleBridgeHalfE φ-articleBridgeHalfE ψ)| ≤ 12*|φ-ψ| := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg cinv0 cinv0)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ cinv cinv0 cinv)).trans p₂
    have t₃ : |(Real.cosh σ)⁻¹*((1/4)*k*Real.tanh σ)*(Real.cos (2*φ)-Real.cos (2*ψ))| ≤ |k|/4*(2*|φ-ψ|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg cinv0]
      refine mul_le_mul ?_ cos2 (abs_nonneg _) (by positivity)
      refine (mul_le_of_le_one_left (abs_nonneg _) cinv).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      calc 1/4*|k| * |Real.tanh σ| ≤ 1/4*|k| * 1 := mul_le_mul_of_nonneg_left th (by positivity)
        _ = |k|/4 := by ring
    calc _ ≤ 2*|φ-ψ|+12*|φ-ψ|+|k|/4*(2*|φ-ψ|) := (abs_add_three _ _ _).trans (by gcongr)
      _ = (14+|k|/2)*|φ-ψ| := by ring
  have e : forcedFactor χ a k c σ φ-forcedFactor χ a k c σ ψ =
      (articleHalfBridgeXFactor a k σ φ-articleHalfBridgeXFactor a k σ ψ)-
        (forceHeight χ a 0 c σ φ/Real.cosh σ-forceHeight χ a 0 c σ ψ/Real.cosh σ) := by
    unfold forcedFactor; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add raw shift).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h₁ : a*(14+|k|/2) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg k]) ha.le).trans hk
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha.le
  have h₃ := mul_le_mul_of_nonneg_left hb ha.le
  have e₂ : a^2*(14+|k|/2) = a*(a*(14+|k|/2)) := by ring
  rw [e₂]
  linarith

include hc he hs hn hm ha hk hb in
/-- The profile `a cosh σ` is controlled by the corrected radius at a fixed angle. -/
theorem factor_growth {σ σ' φ : ℝ} (hφ : |φ| ≤ Real.pi/2) (h : 1 ≤ σ) (h' : 1 ≤ σ') :
    a*|Real.cosh σ-Real.cosh σ'| ≤ 2*|forcedFactor χ a k c σ φ-forcedFactor χ a k c σ' φ| := by
  let g := fun s => forcedFactor χ a k c s φ-a/2*Real.cosh s
  have sm : Differentiable ℝ (fun s => forcedFactor χ a k c s φ) :=
    ((forced_radius_smooth hc true a k 0 c).comp (contDiff_id.prodMk (contDiff_const (c := φ)))).differentiable
      (by simp)
  have dg (s : ℝ) : HasDerivAt g (deriv (fun s => forcedFactor χ a k c s φ) s-a/2*Real.sinh s) s :=
    (sm s).hasDerivAt.sub ((Real.hasDerivAt_cosh s).const_mul (a/2))
  have mono : MonotoneOn g (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun s _ => (dg s).continuousAt.continuousWithinAt)
      (fun s _ => (dg s).differentiableAt.differentiableWithinAt) fun s hs' => ?_
    rw [interior_Ici] at hs'
    rw [(dg s).deriv]
    have h₁ := forced_deriv_lower hc he hs hn hm (half := true) (b := 0) ha hk (by simpa using hb)
      (fun _ => hφ) (le_of_lt hs')
    change a*Real.sinh s/2 ≤ deriv (fun s => forcedFactor χ a k c s φ) s at h₁
    linarith
  have key {s t : ℝ} (hs' : 1 ≤ s) (st : s ≤ t) :
      a*|Real.cosh t-Real.cosh s| ≤ 2*|forcedFactor χ a k c t φ-forcedFactor χ a k c s φ| := by
    have h₁ : g s ≤ g t := mono hs' (hs'.trans st) st
    have h₂ : Real.cosh s ≤ Real.cosh t := by
      rw [Real.cosh_le_cosh,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      exact st
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
    change forcedFactor χ a k c s φ-a/2*Real.cosh s ≤ forcedFactor χ a k c t φ-a/2*Real.cosh t at h₁
    linarith [le_abs_self (forcedFactor χ a k c t φ-forcedFactor χ a k c s φ)]
  rcases le_total σ σ' with l | l
  · rw [abs_sub_comm (Real.cosh σ),abs_sub_comm (forcedFactor χ a k c σ φ)]
    exact key h l
  · exact key h' l

theorem flatRadius_ray {φ r : ℝ} (h : 0 ≤ r) : flatRadius (ray φ r) = r := by
  unfold flatRadius
  rw [ray_square,Real.sqrt_sq h]

/-- Radius and angle are controlled by the horizontal distance. -/
theorem polar_distance {φ ψ r s m : ℝ} (hφ : |φ| ≤ Real.pi/2) (hψ : |ψ| ≤ Real.pi/2) (hm0 : 0 ≤ m)
    (hr : m ≤ r) (hs : m ≤ s) :
    |r-s| ≤ 2 * ‖ray φ r-ray ψ s‖ ∧ m * |φ-ψ| ≤ 3 * ‖ray φ r-ray ψ s‖ := by
  set n := ‖ray φ r-ray ψ s‖ with hn'
  have n0 : 0 ≤ n := norm_nonneg _
  have c₁ : |r*Real.cos φ-s*Real.cos ψ| ≤ n := norm_fst_le (ray φ r-ray ψ s)
  have c₂ : |r*Real.sin φ-s*Real.sin ψ| ≤ n := norm_snd_le (ray φ r-ray ψ s)
  have s₁ : (r*Real.cos φ-s*Real.cos ψ)^2 ≤ n^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c₁ 2
  have s₂ : (r*Real.sin φ-s*Real.sin ψ)^2 ≤ n^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c₂ 2
  have id : (r-s)^2+2*(r*s)*(1-Real.cos (φ-ψ)) =
      (r*Real.cos φ-s*Real.cos ψ)^2+(r*Real.sin φ-s*Real.sin ψ)^2 := by
    rw [Real.cos_sub]
    linear_combination (-(r^2))*Real.sin_sq_add_cos_sq φ-s^2*Real.sin_sq_add_cos_sq ψ
  have t₁ : |φ-ψ| ≤ Real.pi := (abs_sub _ _).trans (by linarith)
  have q := Real.cos_le_one_sub_mul_cos_sq t₁
  have rs : m^2 ≤ r*s := by rw [pow_two]; exact mul_le_mul hr hs hm0 (hm0.trans hr)
  have rs0 : 0 ≤ r*s := (sq_nonneg m).trans rs
  have q₀ : 0 ≤ 1-Real.cos (φ-ψ) := sub_nonneg.mpr (Real.cos_le_one _)
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : 0 ≤ 2*(r*s)*(1-Real.cos (φ-ψ)) := by positivity
    linarith [sq_nonneg n]
  · have p4 := Real.pi_le_four
    have p0 := Real.pi_pos
    have h₁ : 2/4^2*(φ-ψ)^2 ≤ 1-Real.cos (φ-ψ) := by
      have : 2/4^2*(φ-ψ)^2 ≤ 2/Real.pi^2*(φ-ψ)^2 := by gcongr
      linarith
    have h₂ : m^2*(2/4^2*(φ-ψ)^2) ≤ r*s*(1-Real.cos (φ-ψ)) :=
      mul_le_mul rs h₁ (by positivity) rs0
    have h₃ : (m*(φ-ψ))^2 ≤ (3*n)^2 := by
      have := sq_nonneg (r-s)
      linarith [sq_nonneg n]
    have h₄ := abs_le_of_sq_le_sq h₃ (by positivity)
    rwa [abs_mul,abs_of_nonneg hm0] at h₄

/-- The half plane part of the collar on which the scale function is read through the tails. -/
def tailPlane (a ρ : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ a*(Real.cosh 1+1) ≤ flatRadius x ∧ flatRadius x ≤ 4*ρ}

theorem tailPlane_collar {x : ℝ × ℝ} (ha : 0 < a) (hx : x ∈ tailPlane a ρ) : x ∈ halfCollar (flatRadius x) := by
  have r0 : 0 < flatRadius x := lt_of_lt_of_le (by positivity) hx.2.1
  have e : flatRadius x^2 = articlePregluingRadiusSq x :=
    Real.sq_sqrt (Real.sqrt_pos.mp r0).le
  refine ⟨hx.1,e.le,?_⟩
  rw [← e]
  exact pow_le_pow_left₀ r0.le (by linarith) 2

include hc he hs hn hm ha hk hb hd in
/-- **The scale of the tails is Lipschitz in the horizontal point.** -/
theorem tail_cosh_lipschitz {x y : ℝ × ℝ} (hx : x ∈ tailPlane a ρ) (hy : y ∈ tailPlane a ρ) :
    |a*Real.cosh (tailCoordinates χ a k c d x).1-a*Real.cosh (tailCoordinates χ a k c d y).1| ≤ 10*‖x-y‖ ∧
      |flatRadius x-flatRadius y| ≤ 2*‖x-y‖ ∧
      |a*Real.cosh (tailCoordinates χ a k c d x).1-flatRadius x| ≤ a/2 := by
  have hk' : a*(14+3 * |d*k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  obtain ⟨p₁,p₂,p₃,p₄⟩ := tailCoordinates_spec hc he hs hn hm ha hk hb hx.2.1 hd (tailPlane_collar ha hx)
  obtain ⟨q₁,q₂,q₃,q₄⟩ := tailCoordinates_spec hc he hs hn hm ha hk hb hy.2.1 hd (tailPlane_collar ha hy)
  set p := tailCoordinates χ a k c d x with hp
  set q := tailCoordinates χ a k c d y with hq
  change forcedFactor χ a (d*k) c p.1 p.2 = flatRadius x at p₃
  change forcedFactor χ a (d*k) c q.1 q.2 = flatRadius y at q₃
  have ex : ray p.2 (flatRadius x) = x := by rw [← p₃]; exact p₄
  have ey : ray q.2 (flatRadius y) = y := by rw [← q₃]; exact q₄
  have ca : a ≤ a*(Real.cosh 1+1) := le_mul_of_one_le_right ha.le (by linarith [Real.one_le_cosh 1])
  obtain ⟨d₁,d₂⟩ := polar_distance p₂ q₂ ha.le (ca.trans hx.2.1) (ca.trans hy.2.1)
  rw [ex,ey] at d₁ d₂
  refine ⟨?_,d₁,?_⟩
  · have g := factor_growth hc he hs hn hm ha hk' hb p₂ p₁.le q₁.le
    have h := factor_angle hc he hs hn hm ha hk' hb (σ := q.1) p₂ q₂
    rw [p₃] at g
    rw [q₃] at h
    have t : |flatRadius x-forcedFactor χ a (d*k) c q.1 p.2| ≤
        |flatRadius x-flatRadius y|+|forcedFactor χ a (d*k) c q.1 p.2-flatRadius y| := by
      rw [abs_sub_comm (forcedFactor χ a (d*k) c q.1 p.2)]
      exact abs_sub_le _ _ _
    rw [← mul_sub,abs_mul,abs_of_pos ha]
    linarith
  · have h := forced_deviation hc he hs hn hm ha hk' hb p.1 p₂
    rw [p₃] at h
    rwa [abs_sub_comm]

theorem transition_lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ s t : ℝ, |Real.smoothTransition s-Real.smoothTransition t| ≤ L * |s-t| := by
  have sm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (sm.continuous_deriv le_rfl).continuousOn
  have key {s t : ℝ} (h₁ : s ∈ Icc (0:ℝ) 1) (h₂ : t ∈ Icc (0:ℝ) 1) :
      |Real.smoothTransition s-Real.smoothTransition t| ≤ (|C|+1) * |s-t| := by
    have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := Real.smoothTransition)
      (C := |C|+1) (fun x _ => sm.differentiable one_ne_zero x)
      (fun x hx => (hC x hx).trans (by linarith [le_abs_self C])) h₂ h₁
    simpa only [Real.norm_eq_abs] using h
  refine ⟨|C|+1,by positivity,fun s t => ?_⟩
  have h := key (projIcc (0:ℝ) 1 zero_le_one s).property (projIcc (0:ℝ) 1 zero_le_one t).property
  rw [Real.smoothTransition.projIcc,Real.smoothTransition.projIcc] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact abs_projIcc_sub_projIcc zero_le_one

/-- **The scale function on a collar is Lipschitz with an absolute constant.** -/
theorem halfTailScale_lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
      tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ → ∀ {a k c ρ d : ℝ}, 0 < a →
      a*(14+3 * |k|/4) ≤ 1/4 → |c| ≤ 1/24 → a*(Real.cosh 1+1) ≤ ρ → |d| = 1 →
      ∀ x ∈ tailPlane a ρ, ∀ y ∈ tailPlane a ρ,
        |halfTailScale χ a k c ρ d x-halfTailScale χ a k c ρ d y| ≤ L*‖x-y‖ := by
  obtain ⟨L,hL,tr⟩ := transition_lipschitz
  refine ⟨14+3*L,by positivity,?_⟩
  intro χ hc he hs hn hm a k c ρ d ha hk hb hr hd x hx y hy
  obtain ⟨t₁,t₂,t₃⟩ := tail_cosh_lipschitz hc he hs hn hm ha hk hb hd hx hy
  obtain ⟨_,_,t₄⟩ := tail_cosh_lipschitz hc he hs hn hm ha hk hb hd hy hy
  have aρ : a ≤ ρ := (le_mul_of_one_le_right ha.le (by linarith [Real.one_le_cosh 1])).trans hr
  have hρ : 0 < ρ := ha.trans_le aρ
  set T := a*Real.cosh (tailCoordinates χ a k c d x).1
  set T' := a*Real.cosh (tailCoordinates χ a k c d y).1
  set w := articlePregluingRadialWeight ρ (2*ρ) x with hw
  set w' := articlePregluingRadialWeight ρ (2*ρ) y with hw'
  have r0 : 0 ≤ flatRadius x := Real.sqrt_nonneg _
  have r0' : 0 ≤ flatRadius y := Real.sqrt_nonneg _
  have n0 := norm_nonneg (x-y)
  have ew : |w-w'| ≤ 6*L/ρ*‖x-y‖ := by
    have sq (z : ℝ × ℝ) : articlePregluingRadiusSq z = flatRadius z^2 := by
      refine (Real.sq_sqrt ?_).symm
      unfold articlePregluingRadiusSq
      positivity
    have h := tr ((articlePregluingRadiusSq y-ρ^2)/((2*ρ)^2-ρ^2)) ((articlePregluingRadiusSq x-ρ^2)/((2*ρ)^2-ρ^2))
    have e : w-w' = Real.smoothTransition ((articlePregluingRadiusSq y-ρ^2)/((2*ρ)^2-ρ^2))-
        Real.smoothTransition ((articlePregluingRadiusSq x-ρ^2)/((2*ρ)^2-ρ^2)) := by
      rw [hw,hw']; unfold articlePregluingRadialWeight; ring
    rw [e]
    refine h.trans ?_
    have e₂ : (articlePregluingRadiusSq y-ρ^2)/((2*ρ)^2-ρ^2)-(articlePregluingRadiusSq x-ρ^2)/((2*ρ)^2-ρ^2) =
        (flatRadius y-flatRadius x)*(flatRadius y+flatRadius x)/(3*ρ^2) := by
      rw [sq,sq]
      field_simp
      ring
    rw [e₂,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ flatRadius y+flatRadius x),
      abs_of_pos (by positivity : 0 < 3*ρ^2),abs_sub_comm]
    have h₁ : |flatRadius x-flatRadius y| * (flatRadius y+flatRadius x) ≤ 2*‖x-y‖*(8*ρ) :=
      mul_le_mul t₂ (by linarith [hx.2.2,hy.2.2]) (by positivity) (by positivity)
    calc L*(|flatRadius x-flatRadius y| * (flatRadius y+flatRadius x)/(3*ρ^2)) ≤
        L*(2*‖x-y‖*(8*ρ)/(3*ρ^2)) := by gcongr
      _ = (16/3)*L/ρ*‖x-y‖ := by field_simp; ring
      _ ≤ 6*L/ρ*‖x-y‖ := by gcongr; norm_num
  have w1 : w ∈ Icc (0:ℝ) 1 := articlePregluingRadialWeight_mem_Icc _
  have e : halfTailScale χ a k c ρ d x-halfTailScale χ a k c ρ d y =
      (1-w)*(flatRadius x-flatRadius y)+w*(T-T')+(w-w')*(T'-flatRadius y) := by
    unfold halfTailScale
    simp only [← hw,← hw']
    ring
  rw [e]
  have b₁ : |(1-w)*(flatRadius x-flatRadius y)| ≤ 2*‖x-y‖ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr w1.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [w1.1])).trans t₂
  have b₂ : |w*(T-T')| ≤ 10*‖x-y‖ := by
    rw [abs_mul,abs_of_nonneg w1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) w1.2).trans t₁
  have b₃ : |(w-w')*(T'-flatRadius y)| ≤ 3*L*‖x-y‖ := by
    rw [abs_mul]
    calc |w-w'| * |T'-flatRadius y| ≤ 6*L/ρ*‖x-y‖*(ρ/2) :=
          mul_le_mul ew (t₄.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = 3*L*‖x-y‖ := by field_simp; ring
  refine (abs_add_three _ _ _).trans ?_
  linarith

end SteklovLean.Realization.Finite.BridgeScale
