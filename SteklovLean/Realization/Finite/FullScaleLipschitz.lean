module

public import SteklovLean.Realization.Finite.StackCollarBound

@[expose] public section

/-!
# The scale function on a full collar is Lipschitz

The scale `tailScale` of a full collar interpolates between `a cosh σ` and the horizontal radius. It is Lipschitz in the
horizontal point with an absolute constant (`tailScale_lipschitz`), on the whole annulus from `a (cosh 1 + 1)` to `4ρ`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph StackOuter

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c ρ d : ℝ} (ha : 0 < a) (hk : a*(14+3 * |k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hd : |d| = 1)

include hc he hs hn hm ha hk hb in
/-- The angular part of the corrected radius of a full bridge, in terms of the direction. -/
theorem full_radius_angle (σ φ ψ : ℝ) :
    |forcedRadius false χ a k b c φ σ-forcedRadius false χ a k b c ψ σ| ≤
      a*(|Real.cos φ-Real.cos ψ|+|Real.sin φ-Real.sin ψ|) := by
  have ch1 := Real.one_le_cosh σ
  have ch := Real.cosh_pos σ
  set u := |Real.cos φ-Real.cos ψ|
  set v := |Real.sin φ-Real.sin ψ|
  have u0 : 0 ≤ u := abs_nonneg _
  have v0 : 0 ≤ v := abs_nonneg _
  have w : |forceW χ σ*(4*Real.pi*a)/Real.cosh σ| ≤ 2*a := by
    have h := force_radial_shift hc he hs hn hm ha 1 0 σ 0
    simpa [forceHeight,forceAngle] using h
  have cos2 : |Real.cos (2*φ)-Real.cos (2*ψ)| ≤ 4*v := by
    have e : Real.cos (2*φ)-Real.cos (2*ψ) = 2*(Real.sin ψ+Real.sin φ)*(Real.sin ψ-Real.sin φ) := by
      rw [Real.cos_two_mul,Real.cos_two_mul]
      linear_combination 2*Real.sin_sq_add_cos_sq φ-2*Real.sin_sq_add_cos_sq ψ
    rw [e,abs_mul,abs_sub_comm (Real.sin ψ)]
    refine mul_le_mul_of_nonneg_right ?_ v0
    rw [abs_mul,abs_two]
    linarith [abs_add_le (Real.sin ψ) (Real.sin φ),Real.abs_sin_le_one ψ,Real.abs_sin_le_one φ]
  have tc : |Real.tanh σ/Real.cosh σ| ≤ 1 := by
    rw [abs_div,abs_of_pos ch,div_le_one ch]
    exact (Real.abs_tanh_lt_one σ).le.trans ch1
  have e : forcedRadius false χ a k b c φ σ-forcedRadius false χ a k b c ψ σ =
      -((1/4)*k*a^2*(Real.tanh σ/Real.cosh σ)*(Real.cos (2*φ)-Real.cos (2*ψ)))-
        forceW χ σ*(4*Real.pi*a)/Real.cosh σ*(b*(Real.cos φ-Real.cos ψ)+c*(Real.sin φ-Real.sin ψ)) := by
    simp only [forcedRadius,rawRadius,Bool.false_eq_true,ite_false,articleFullBridgeRadialCoefficient,
      ← Real.Angle.coe_nsmul,Real.Angle.cos_coe,forceHeight,forceAngle,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have ak : a*|k| ≤ 1/3 := by
    have : a*(3 * |k|/4) ≤ a*(14+3 * |k|/4) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    linarith
  have t₁ : |(1/4)*k*a^2*(Real.tanh σ/Real.cosh σ)*(Real.cos (2*φ)-Real.cos (2*ψ))| ≤ a/3*v := by
    have e₁ : |(1/4)*k*a^2*(Real.tanh σ/Real.cosh σ)*(Real.cos (2*φ)-Real.cos (2*ψ))| =
        1/4*a*(a * |k|)*(|Real.tanh σ/Real.cosh σ| * |Real.cos (2*φ)-Real.cos (2*ψ)|) := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4),abs_of_nonneg (sq_nonneg a)]
      ring
    rw [e₁]
    calc _ ≤ 1/4*a*(1/3)*(1*(4*v)) := by gcongr
      _ = a/3*v := by ring
  have t₂ : |b*(Real.cos φ-Real.cos ψ)+c*(Real.sin φ-Real.sin ψ)| ≤ 1/24*(u+v) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have b₁ : |b| ≤ 1/24 := by linarith [abs_nonneg c]
    have c₁ : |c| ≤ 1/24 := by linarith [abs_nonneg b]
    linarith [mul_le_mul_of_nonneg_right b₁ u0,mul_le_mul_of_nonneg_right c₁ v0]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul (forceW χ σ*(4*Real.pi*a)/Real.cosh σ)]
  have t₃ := mul_le_mul w t₂ (abs_nonneg _) (by positivity)
  have p₁ := mul_nonneg ha.le u0
  have p₂ := mul_nonneg ha.le v0
  linarith

include hc he hs hn hm ha hk hb in
/-- The profile `a cosh σ` is controlled by the corrected radius at a fixed angle. -/
theorem full_radius_growth {σ σ' : ℝ} (φ : ℝ) (h : 1 ≤ σ) (h' : 1 ≤ σ') :
    a*|Real.cosh σ-Real.cosh σ'| ≤ 2*|forcedRadius false χ a k b c φ σ-forcedRadius false χ a k b c φ σ'| := by
  let R := forcedRadius false χ a k b c φ
  let g := fun s => R s-a/2*Real.cosh s
  have sm : Differentiable ℝ R :=
    ((forced_radius_smooth hc false a k b c).comp (contDiff_id.prodMk (contDiff_const (c := φ)))).differentiable
      (by simp)
  have dg (s : ℝ) : HasDerivAt g (deriv R s-a/2*Real.sinh s) s :=
    (sm s).hasDerivAt.sub ((Real.hasDerivAt_cosh s).const_mul (a/2))
  have mono : MonotoneOn g (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun s _ => (dg s).continuousAt.continuousWithinAt)
      (fun s _ => (dg s).differentiableAt.differentiableWithinAt) fun s hs' => ?_
    rw [interior_Ici] at hs'
    rw [(dg s).deriv]
    have h₁ : a*Real.sinh s/2 ≤ deriv R s :=
      forced_deriv_lower hc he hs hn hm (half := false) ha hk hb (by simp) (le_of_lt hs')
    linarith
  have key {s t : ℝ} (hs' : 1 ≤ s) (st : s ≤ t) :
      a*|Real.cosh t-Real.cosh s| ≤ 2*|R t-R s| := by
    have h₁ : g s ≤ g t := mono hs' (hs'.trans st) st
    have h₂ : Real.cosh s ≤ Real.cosh t := by
      rw [Real.cosh_le_cosh,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      exact st
    rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
    change R s-a/2*Real.cosh s ≤ R t-a/2*Real.cosh t at h₁
    linarith [le_abs_self (R t-R s)]
  rcases le_total σ σ' with l | l
  · rw [abs_sub_comm (Real.cosh σ),abs_sub_comm (forcedRadius false χ a k b c φ σ)]
    exact key h l
  · exact key h' l

/-- The annulus on which the scale function is read through a full tail. -/
def tailAnnulus (a ρ : ℝ) : Set (ℝ × ℝ) := {x | a*(Real.cosh 1+1) ≤ flatRadius x ∧ flatRadius x ≤ 4*ρ}

include hc he hs hn hm ha hk hb hd in
/-- **The scale of a full tail is Lipschitz in the horizontal point.** -/
theorem full_cosh_lipschitz {x y : ℝ × ℝ} (hx : a*(Real.cosh 1+1) ≤ flatRadius x)
    (hy : a*(Real.cosh 1+1) ≤ flatRadius y) :
    |a*Real.cosh (fullCut χ a k b c d (flatRadius x) (fullAngle x))-
        a*Real.cosh (fullCut χ a k b c d (flatRadius y) (fullAngle y))| ≤ 16*‖x-y‖ ∧
      |flatRadius x-flatRadius y| ≤ 2*‖x-y‖ ∧
      |a*Real.cosh (fullCut χ a k b c d (flatRadius x) (fullAngle x))-flatRadius x| ≤ a/2 := by
  obtain ⟨p₁,p₂,_⟩ := fullCut_spec hc he hs hn hm ha hk hb hx hd (fullAngle x)
  obtain ⟨q₁,q₂,_⟩ := fullCut_spec hc he hs hn hm ha hk hb hy hd (fullAngle y)
  set s := fullCut χ a k b c d (flatRadius x) (fullAngle x)
  set t := fullCut χ a k b c d (flatRadius y) (fullAngle y)
  set φ := (fullAngle x).toReal with hφ
  set ψ := (fullAngle y).toReal with hψ
  set n := ‖x-y‖ with hn'
  have rr : |flatRadius x-flatRadius y| ≤ 2*n := by rw [hn',← dist_eq_norm]; exact flatRadius_dist x y
  have dd : d*d = 1 := by
    rw [← abs_mul_abs_self,hd,one_mul]
  have hk' : a*(14+3 * |d*k|/4) ≤ 1/4 := by rwa [abs_mul,hd,one_mul]
  have refl (u θ : ℝ) : forcedRadius false χ a k b c θ u = forcedRadius false χ a (d*k) b c θ (d*u) := by
    rw [← forced_reflect he false a k b c θ (d*u) d hd,← mul_assoc,dd,one_mul]
  have co (u : ℝ) : Real.cosh u = Real.cosh (d*u) := by
    rw [← Real.cosh_abs (d*u),abs_mul,hd,one_mul,Real.cosh_abs]
  have ex : forcedRadius false χ a k b c φ s = flatRadius x := by
    rw [← fullRadius_coe,hφ,Real.Angle.coe_toReal]; exact p₂
  have ey : forcedRadius false χ a k b c ψ t = flatRadius y := by
    rw [← fullRadius_coe,hψ,Real.Angle.coe_toReal]; exact q₂
  have aa : a ≤ a*(Real.cosh 1+1) := le_mul_of_one_le_right ha.le (by linarith [Real.one_le_cosh 1])
  have ax : a ≤ flatRadius x := aa.trans hx
  have cx : x = (flatRadius x*Real.cos φ,flatRadius x*Real.sin φ) := by
    have e := fullRay_angle x
    unfold fullRay at e
    rw [← Real.Angle.coe_toReal (fullAngle x),Real.Angle.cos_coe,Real.Angle.sin_coe] at e
    exact e.symm
  have cy : y = (flatRadius y*Real.cos ψ,flatRadius y*Real.sin ψ) := by
    have e := fullRay_angle y
    unfold fullRay at e
    rw [← Real.Angle.coe_toReal (fullAngle y),Real.Angle.cos_coe,Real.Angle.sin_coe] at e
    exact e.symm
  have dir {p q : ℝ} (hq : |q| ≤ 1) (hz : |flatRadius x*p-flatRadius y*q| ≤ n) :
      a*|p-q| ≤ 3*n := by
    have e : flatRadius x*(p-q) = (flatRadius x*p-flatRadius y*q)-(flatRadius x-flatRadius y)*q := by ring
    have h₁ : flatRadius x*|p-q| ≤ 3*n := by
      have e' : flatRadius x*|p-q| = |flatRadius x*(p-q)| := by rw [abs_mul,abs_of_pos (ha.trans_le ax)]
      rw [e',e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul rr hq (abs_nonneg _) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_right ax (abs_nonneg _)).trans h₁
  have n₁ : |flatRadius x*Real.cos φ-flatRadius y*Real.cos ψ| ≤ n := by
    have := norm_fst_le (x-y)
    rw [Prod.fst_sub,congrArg Prod.fst cx,congrArg Prod.fst cy] at this
    exact this
  have n₂ : |flatRadius x*Real.sin φ-flatRadius y*Real.sin ψ| ≤ n := by
    have := norm_snd_le (x-y)
    rw [Prod.snd_sub,congrArg Prod.snd cx,congrArg Prod.snd cy] at this
    exact this
  have d₁ := dir (Real.abs_cos_le_one ψ) n₁
  have d₂ := dir (Real.abs_sin_le_one ψ) n₂
  refine ⟨?_,rr,?_⟩
  · have g := full_radius_growth hc he hs hn hm ha hk' hb φ p₁.le q₁.le
    rw [← refl,← refl,← co,← co,ex] at g
    have h := full_radius_angle hc he hs hn hm ha hk hb t φ ψ
    rw [ey] at h
    have l := abs_sub_le (flatRadius x) (flatRadius y) (forcedRadius false χ a k b c φ t)
    rw [abs_sub_comm (flatRadius y)] at l
    rw [← mul_sub,abs_mul,abs_of_pos ha]
    linarith
  · have h := full_radius_error hc he hs hn hm ha hk hb s (fullAngle x)
    change fullRadius χ a k b c (s,fullAngle x) = flatRadius x at p₂
    rw [p₂] at h
    rwa [abs_sub_comm]

/-- The cutoff of the collar is Lipschitz with a constant of the order `ρ⁻¹`. -/
theorem radialWeight_lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ {ρ : ℝ}, 0 < ρ → ∀ x y : ℝ × ℝ, flatRadius x ≤ 4*ρ → flatRadius y ≤ 4*ρ →
      |articlePregluingRadialWeight ρ (2*ρ) x-articlePregluingRadialWeight ρ (2*ρ) y| ≤ L/ρ*‖x-y‖ := by
  obtain ⟨L,hL,tr⟩ := transition_lipschitz
  refine ⟨6*L,by positivity,?_⟩
  intro ρ hρ x y hx hy
  have r0 : 0 ≤ flatRadius x := Real.sqrt_nonneg _
  have r0' : 0 ≤ flatRadius y := Real.sqrt_nonneg _
  have t₂ : |flatRadius x-flatRadius y| ≤ 2*‖x-y‖ := by rw [← dist_eq_norm]; exact flatRadius_dist x y
  have sq (z : ℝ × ℝ) : articlePregluingRadiusSq z = flatRadius z^2 := by
    refine (Real.sq_sqrt ?_).symm
    unfold articlePregluingRadiusSq
    positivity
  have h := tr ((articlePregluingRadiusSq y-ρ^2)/((2*ρ)^2-ρ^2)) ((articlePregluingRadiusSq x-ρ^2)/((2*ρ)^2-ρ^2))
  have e : articlePregluingRadialWeight ρ (2*ρ) x-articlePregluingRadialWeight ρ (2*ρ) y =
      Real.smoothTransition ((articlePregluingRadiusSq y-ρ^2)/((2*ρ)^2-ρ^2))-
        Real.smoothTransition ((articlePregluingRadiusSq x-ρ^2)/((2*ρ)^2-ρ^2)) := by
    unfold articlePregluingRadialWeight; ring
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
    mul_le_mul t₂ (by linarith) (by positivity) (by positivity)
  calc L*(|flatRadius x-flatRadius y| * (flatRadius y+flatRadius x)/(3*ρ^2)) ≤
      L*(2*‖x-y‖*(8*ρ)/(3*ρ^2)) := by gcongr
    _ = (16/3)*L/ρ*‖x-y‖ := by field_simp; ring
    _ ≤ 6*L/ρ*‖x-y‖ := by gcongr; norm_num

/-- **The scale function on a full collar is Lipschitz with an absolute constant.** -/
theorem tailScale_lipschitz :
    ∃ L : ℝ, 0 < L ∧ ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
      tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ → ∀ {a k b c ρ d : ℝ}, 0 < a →
      a*(14+3 * |k|/4) ≤ 1/4 → |b|+|c| ≤ 1/24 → a*(Real.cosh 1+1) ≤ ρ → |d| = 1 →
      ∀ x ∈ tailAnnulus a ρ, ∀ y ∈ tailAnnulus a ρ,
        |tailScale χ a k b c ρ d x-tailScale χ a k b c ρ d y| ≤ L*‖x-y‖ := by
  obtain ⟨L,hL,tr⟩ := radialWeight_lipschitz
  refine ⟨18+L,by positivity,?_⟩
  intro χ hc he hs hn hm a k b c ρ d ha hk hb hr hd x hx y hy
  obtain ⟨t₁,t₂,_⟩ := full_cosh_lipschitz hc he hs hn hm ha hk hb hd hx.1 hy.1
  obtain ⟨_,_,t₄⟩ := full_cosh_lipschitz hc he hs hn hm ha hk hb hd hy.1 hy.1
  have aρ : a ≤ ρ := (le_mul_of_one_le_right ha.le (by linarith [Real.one_le_cosh 1])).trans hr
  have hρ : 0 < ρ := ha.trans_le aρ
  have ew := tr hρ x y hx.2 hy.2
  have w1 := articlePregluingRadialWeight_mem_Icc (r₀ := ρ) (r₁ := 2*ρ) x
  set T := a*Real.cosh (fullCut χ a k b c d (flatRadius x) (fullAngle x))
  set T' := a*Real.cosh (fullCut χ a k b c d (flatRadius y) (fullAngle y))
  set w := articlePregluingRadialWeight ρ (2*ρ) x with hw
  set w' := articlePregluingRadialWeight ρ (2*ρ) y with hw'
  have n0 := norm_nonneg (x-y)
  have e : tailScale χ a k b c ρ d x-tailScale χ a k b c ρ d y =
      (1-w)*(flatRadius x-flatRadius y)+w*(T-T')+(w-w')*(T'-flatRadius y) := by
    unfold tailScale
    simp only [← hw,← hw']
    ring
  rw [e]
  have b₁ : |(1-w)*(flatRadius x-flatRadius y)| ≤ 2*‖x-y‖ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr w1.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [w1.1])).trans t₂
  have b₂ : |w*(T-T')| ≤ 16*‖x-y‖ := by
    rw [abs_mul,abs_of_nonneg w1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) w1.2).trans t₁
  have b₃ : |(w-w')*(T'-flatRadius y)| ≤ L*‖x-y‖ := by
    rw [abs_mul]
    calc |w-w'| * |T'-flatRadius y| ≤ L/ρ*‖x-y‖*ρ :=
          mul_le_mul ew (t₄.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = L*‖x-y‖ := by field_simp
  refine (abs_add_three _ _ _).trans ?_
  linarith

end SteklovLean.Realization.Finite.BridgeScale
