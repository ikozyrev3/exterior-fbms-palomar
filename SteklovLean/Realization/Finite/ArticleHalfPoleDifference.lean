module

public import SteklovLean.Realization.Finite.ArticleEdgeLipschitz
public import SteklovLean.Realization.Finite.BoundaryPoleGradient

@[expose] public section

/-! Uniform differences of the boundary Green field on a punctured closed collar.
No separation from the singularity is imposed on the joining segment. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

def phase (h x : ℝ) : ℂ :=
  1 - (Real.exp (-h) : ℂ)*Complex.exp ((x:ℂ)*Complex.I)

theorem phase_bounds {h x r : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hx : r ≤ h + angleChord (x : Real.Angle)) :
    r/4 ≤ ‖phase h x‖ ∧ ‖phase h x‖ ≤ 2 := by
  let u := Complex.exp ((x:ℂ)*Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)
  have hc := chord_le_two_mul_damped_norm (Real.exp_pos (-h)).le he u hu
  rw [angleChord_coe] at hx
  have hn := norm_sub_norm_le (1:ℂ) ((Real.exp (-h):ℂ)*u)
  have hm := norm_sub_le (1:ℂ) ((Real.exp (-h):ℂ)*u)
  simp only [norm_one,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hn hm
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) (Real.exp_pos (-h)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hl
  change r/4 ≤ ‖(1:ℂ)-(Real.exp (-h):ℂ)*u‖ ∧ ‖(1:ℂ)-(Real.exp (-h):ℂ)*u‖ ≤ 2
  have ht : 1/2 ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  change r ≤ h + ‖(1:ℂ)-u‖ at hx
  constructor <;> nlinarith

theorem phase_diff {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (x y : ℝ) :
    |‖phase h x‖-‖phase k y‖| ≤ |h-k|+|x-y| := by
  have he : |Real.exp (-h)-Real.exp (-k)| ≤ |h-k| := by
    have hd (a : ℝ) (_ : a ∈ Iic (0:ℝ)) : DifferentiableAt ℝ Real.exp a :=
      (Real.hasDerivAt_exp a).differentiableAt
    have ha := (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_deriv_le hd
      (C := 1) (fun a ha => by
        rw [(Real.hasDerivAt_exp a).deriv,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr ha)
      (show -k ∈ Iic (0:ℝ) from neg_nonpos.mpr hk)
      (show -h ∈ Iic (0:ℝ) from neg_nonpos.mpr hh)
    simpa only [Real.norm_eq_abs,one_mul,neg_sub_neg,abs_sub_comm k h] using ha
  let u := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)
  have hu (t : ℝ) : ‖u t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hx : ‖u x-u y‖ ≤ |x-y| := by
    have e : u x-u y = u y * (u (x-y)-1) := by
      unfold u
      rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub]
      congr 2
      ring
    rw [e,norm_mul,hu,one_mul,norm_sub_rev]
    simpa only [angleChord_coe] using angleChord_coe_le_abs (x-y)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  unfold phase
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  change ‖(Real.exp (-h):ℂ)*u x-(Real.exp (-k):ℂ)*u y‖ ≤ _
  have e := norm_add_le (((Real.exp (-h):ℂ)-Real.exp (-k))*u x)
    ((Real.exp (-k):ℂ)*(u x-u y))
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at e
  have hm : ‖((Real.exp (-h):ℂ)-Real.exp (-k))*u x‖ ≤ |h-k| := by
    rw [norm_mul,hu,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact he
  have hn : ‖(Real.exp (-k):ℂ)*(u x-u y)‖ ≤ |x-y| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans hx
  rw [← sub_mul,← mul_sub] at e
  exact e.trans (add_le_add hm hn)

theorem collar_log_difference {h k r x y : ℝ} (hr : 0 < r)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hk : 0 ≤ k) (hk' : k ≤ 1/2)
    (hx : r ≤ h + angleChord (x : Real.Angle)) (hy : r ≤ k + angleChord (y : Real.Angle)) :
    |dampedLogKernel h x - dampedLogKernel k y| ≤ (r/4)⁻¹*(|h-k|+|x-y|) :=
  (log_ratio_bound (by positivity) (phase_bounds hh hh' hx).1
    (phase_bounds hk hk' hy).1).trans
      (mul_le_mul_of_nonneg_left (phase_diff hh hk x y) (by positivity))

theorem radial_mvt {h k B : ℝ} (f : ℝ → ℝ) (hk : h ≤ k)
    (hcont : ContinuousOn f (Icc h k))
    (hd : ∀ t ∈ Ioo h k, DifferentiableAt ℝ f t ∧ |deriv f t| ≤ B) :
    |f k-f h| ≤ B*|k-h| := by
  rcases hk.eq_or_lt with rfl|ht
  · simp
  obtain ⟨t,hm,he⟩ := exists_deriv_eq_slope f ht hcont
    (fun z hz => (hd z hz).1.differentiableWithinAt)
  have h := (hd t hm).2
  rw [he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr ht).ne')] at h
  exact h

theorem square_ordered {h k r x y : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hh : 0 ≤ h) (hk : h ≤ k) (hk' : k ≤ 1/2)
    (hx : r ≤ h + angleChord (x : Real.Angle))
    (hx' : |x| ≤ 2*Real.pi) (hy' : |y| ≤ 2*Real.pi) :
    |boundaryDampedSquareSeries k y-boundaryDampedSquareSeries h x| ≤
      (r/4)⁻¹*|k-h| + (3*Real.pi/2)*|y-x| := by
  have ha : |boundaryDampedSquareSeries k y-boundaryDampedSquareSeries k x| ≤
      (3*Real.pi/2)*|y-x| := by
    rcases (hh.trans hk).eq_or_lt with h0|h0
    · subst k
      exact boundaryDampedSquareSeries_boundary_lipschitz hy' hx'
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := boundaryDampedSquareSeries k) (C := Real.pi)
      (fun t _ => (boundaryDampedSquareSeries_angular_hasDerivAt h0 t).1.differentiableAt)
      (fun t _ => by rw [Real.norm_eq_abs]; exact (boundaryDampedSquareSeries_angular_hasDerivAt h0 t).2)
      (mem_univ x) (mem_univ y)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (abs_nonneg _))
  have hb : |boundaryDampedSquareSeries k x-boundaryDampedSquareSeries h x| ≤
      (r/4)⁻¹*|k-h| := by
    apply radial_mvt (fun t => boundaryDampedSquareSeries t x) hk
    · intro t ht
      exact (boundaryDampedSquareSeries_continuousWithinAt (φ := x) (hh.trans ht.1)).comp (f := fun u : ℝ => (u,x))
        (show ContinuousWithinAt (fun u => (u,x)) (Icc h k) t by fun_prop)
        (fun _ hu => hh.trans hu.1)
    intro t ht
    have hd := boundaryDampedSquareSeries_hasDerivAt_radial (hh.trans_lt ht.1) x
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    obtain ⟨hl,hu⟩ := phase_bounds (hh.trans ht.1.le) (ht.2.le.trans hk')
      (show r ≤ t+angleChord (x : Real.Angle) by linarith [ht.1])
    have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < r/4) hl
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at he
    have hi := one_div_le_one_div_of_le (by positivity : 0 < r/4) hl
    simp only [one_div] at hi
    change |Real.log ‖phase t x‖| ≤ _
    rw [abs_le]
    have h1 : 1 ≤ (r/4)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (by linarith)
    constructor <;> linarith [Real.log_le_sub_one_of_pos hp]
  exact (abs_sub_le _ (boundaryDampedSquareSeries k x) _).trans
    ((add_le_add ha hb).trans_eq (add_comm _ _))

theorem collar_square_difference {h k r x y : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hk : 0 ≤ k) (hk' : k ≤ 1/2)
    (hx : r ≤ h + angleChord (x : Real.Angle)) (hy : r ≤ k + angleChord (y : Real.Angle))
    (hx' : |x| ≤ 2*Real.pi) (hy' : |y| ≤ 2*Real.pi) :
    |boundaryDampedSquareSeries k y-boundaryDampedSquareSeries h x| ≤
      (r/4)⁻¹*|k-h| + (3*Real.pi/2)*|y-x| := by
  rcases le_total h k with e|e
  · exact square_ordered hr hr1 hh e hk' hx hx' hy'
  · rw [abs_sub_comm,abs_sub_comm k h,abs_sub_comm y x]
    exact square_ordered hr hr1 hk e hh' hy hy' hx'

theorem collar_cubic_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {c h k : ℝ}, 1/2 ≤ c → c < 1 → 0 ≤ h → 0 ≤ k →
      ∀ x y : ℝ, |boundaryPoleCubicSeries c k y-boundaryPoleCubicSeries c h x| ≤
        C*(|k-h|+|y-x|) := by
  obtain ⟨B,hB,H⟩ := boundaryPoleCubicSeries_angular_uniform_lipschitz
  let u : ℕ → ℝ := fun k => 16/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left 16
  let A := ∑' k, u k
  have hA : 0 ≤ A := tsum_nonneg (fun k => by unfold u; positivity)
  refine ⟨A+B,by positivity,?_⟩
  intro c h k hc hc1 hh hk x y
  have radial (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      |boundaryPoleCubicSeries c b x-boundaryPoleCubicSeries c a x| ≤ A*|b-a| := by
    apply radial_mvt (fun t => boundaryPoleCubicSeries c t x) hab
    · intro t ht
      rcases (ha.trans ht.1).eq_or_lt with rfl|h
      · exact (boundaryPoleCubicSeries_hasDerivWithinAt_boundary hc hc1 x).continuousWithinAt.mono
          (fun _ h => ha.trans h.1)
      · exact (boundaryPoleCubicSeries_hasDerivAt_interior hc hc1 h x).continuousAt.continuousWithinAt
    intro t ht
    have hd := boundaryPoleCubicSeries_hasDerivAt_interior hc hc1 (ha.trans_lt ht.1) x
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv,← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hu.hasSum (fun n => by
      rw [Real.norm_eq_abs]
      exact boundaryPoleCubicRadialModeDerivative_uniform_bound hc hc1 (ha.trans ht.1.le) x n)
  have hr : |boundaryPoleCubicSeries c k x-boundaryPoleCubicSeries c h x| ≤ A*|k-h| := by
    rcases le_total h k with e|e
    · exact radial h k hh e
    · rw [abs_sub_comm,abs_sub_comm k h]
      exact radial k h hk e
  refine (abs_sub_le _ (boundaryPoleCubicSeries c k x) _).trans ?_
  linarith [H c k y x hc hc1 hk,mul_nonneg hA (abs_nonneg (y-x)),mul_nonneg hB.le (abs_nonneg (k-h))]

theorem collar_boundary_pole_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {c h k x y r : ℝ}, 1/2 ≤ c → c < 1 →
      0 < r → r ≤ 1 → r ≤ criticality c →
      0 ≤ h → h ≤ 1/2 → 0 ≤ k → k ≤ 1/2 →
      r ≤ h + angleChord (x : Real.Angle) → r ≤ k + angleChord (y : Real.Angle) →
      |x| ≤ 2*Real.pi → |y| ≤ 2*Real.pi → ∀ v,
      |boundaryCylinderPolePullback c v (Real.artanh c+k) y -
        boundaryCylinderPolePullback c v (Real.artanh c+h) x| ≤
        C*r⁻¹*(|k-h|+|y-x|) := by
  obtain ⟨B,hB,H⟩ := boundaryDampedSquareSeries_uniform_bound
  obtain ⟨D,hD,J⟩ := collar_cubic_difference
  refine ⟨17+3*(3*Real.pi/2)+B+D,by positivity,?_⟩
  intro c h k x y r hc hc1 hr hr1 hd hh hh' hk hk' hx hy hx' hy' v
  have ne (a t : ℝ) (ha : r ≤ a+angleChord (t : Real.Angle)) :
      a ≠ 0 ∨ (t : Real.Angle) ≠ 0 := by
    by_contra! e
    rw [e.1,e.2,angleChord_zero] at ha
    linarith
  rw [boundaryPolePullback_twoVariable_series_decomposition_closed hc hc1 hk (ne k y hy),
    boundaryPolePullback_twoVariable_series_decomposition_closed hc hc1 hh (ne h x hx)]
  let a := radialW (Real.artanh c+k)
  let b := radialW (Real.artanh c+h)
  let S := boundaryDampedSquareSeries k y
  let T := boundaryDampedSquareSeries h x
  let m := |k-h|+|y-x|
  have hm : 0 ≤ m := by unfold m; positivity
  have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  have hmh : |k-h| ≤ m := le_add_of_nonneg_right (abs_nonneg _)
  have hmy : |y-x| ≤ m := le_add_of_nonneg_left (abs_nonneg _)
  have hmi := le_mul_of_one_le_left hm hi
  have hval : |a-b| ≤ |k-h| := by
    simpa [a,b] using radialW_abs_sub_le (Real.artanh c+h) (Real.artanh c+k)
  have h₀ : |a/(2*criticality c)-b/(2*criticality c)| ≤ r⁻¹*m := by
    rw [← sub_div,abs_div,abs_of_pos (show 0 < 2*criticality c by linarith),inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (hval.trans hmh) (by linarith)).trans
      (div_le_div_of_nonneg_left hm hr (by linarith))
  have h₁ := collar_log_difference hr hk hk' hh hh' hy hx
  have h₂ : |S-T| ≤ 4*r⁻¹*m+(3*Real.pi/2)*m := by
    refine (collar_square_difference hr hr1 hh hh' hk hk' hx hy hx' hy').trans ?_
    rw [inv_div,div_eq_mul_inv]
    gcongr
  have ha : |2*c-a| ≤ 3 := by
    have hb : |a| ≤ 1 := radialW_abs_le_one _
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  have h₃ : |(2*c-a)*S-(2*c-b)*T| ≤ 3*(4*r⁻¹*m+(3*Real.pi/2)*m)+m*B := by
    rw [show (2*c-a)*S-(2*c-b)*T = (2*c-a)*(S-T)-(a-b)*T by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul ha h₂ (abs_nonneg _) (by norm_num))
      (mul_le_mul (hval.trans hmh) (H h x hh) (abs_nonneg _) hm)
  have h₄ := J hc hc1 hh hk x y
  rw [inv_div,div_eq_mul_inv] at h₁
  change |dampedLogKernel k y-dampedLogKernel h x| ≤ 4*r⁻¹*m at h₁
  change |boundaryPoleCubicSeries c k y-boundaryPoleCubicSeries c h x| ≤ D*m at h₄
  change |a/(2*criticality c)+dampedLogKernel k y+(2*c-a)*S+boundaryPoleCubicSeries c k y -
    (b/(2*criticality c)+dampedLogKernel h x+(2*c-b)*T+boundaryPoleCubicSeries c h x)| ≤
    (17+3*(3*Real.pi/2)+B+D)*r⁻¹*m
  rw [abs_le] at h₀ h₁ h₃ h₄ ⊢
  have hh₁ := mul_le_mul_of_nonneg_left hmi (show 0 ≤ 3*(3*Real.pi/2)+B+D by positivity)
  constructor <;> linarith only [h₀,h₁,h₃,h₄,hh₁]

open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c : ℝ} {U V : Type} [Fintype V]

def collarSet (A : FiniteDoublingData c U V) (ρ : ℝ) :=
  {q ∈ baseAway A ρ | (q.1 : ℝ) ≤ Real.artanh c + 1/2}

def collarMetric (p q : HalfCylinder (Real.artanh c)) :=
  |(q.1 : ℝ)-p.1| + |Real.Angle.toReal (q.2-p.2)|

def boundaryContribution (A : FiniteDoublingData c U V) (τ : ℝ)
    (q : HalfCylinder (Real.artanh c)) :=
  τ * ∑ j, A.boundaryWeight j * boundaryCylinderPoleFieldExtension c (A.boundaryAngle j) q

def boundaryContributionBound (A : FiniteDoublingData c U V) (τ η : ℝ) :=
  ∀ p ∈ collarSet A (Real.sqrt τ), ∀ q ∈ collarSet A (Real.sqrt τ),
    |boundaryContribution A τ q-boundaryContribution A τ p| ≤ η*collarMetric p q

omit [Fintype V] in
theorem collar_chord {A : FiniteDoublingData c U V} {ρ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (q : HalfCylinder (Real.artanh c)) (hq : q ∈ baseAway A ρ) (j : V) :
    ρ/4 ≤ (q.1 : ℝ)-Real.artanh c + angleChord (q.2-A.boundaryAngle j) := by
  let p := boundaryCylinderPoint c (A.boundaryAngle j)
  have h : ρ/4 ≤ cylinderPoleChordSeparation p q := by
    by_contra! hh
    have he := ambient_chord_upper (neckScale_pos hc hc1) p q (by linarith : ρ/4 ≤ 1) hh.le
    have hb : annulusRadius c p.1 = c := annulusRadius_boundary hc hc1
    rw [hb] at he
    have hl : ρ ≤ dist (annulusCylinderPosition c p) (annulusCylinderPosition c q) := hq (.inr j)
    nlinarith
  unfold cylinderPoleChordSeparation at h
  rw [abs_of_nonneg (sub_nonneg.mpr (show (p.1 : ℝ) ≤ q.1 from q.1.property))] at h
  exact h

omit [Fintype V] in
theorem collar_pole_lift (v : AddCircle (2*Real.pi)) (q : HalfCylinder (Real.artanh c))
    (x : ℝ) (hx : (x : AddCircle (2*Real.pi)) = q.2-v) :
    boundaryCylinderPolePullback c v (Real.artanh c+((q.1 : ℝ)-Real.artanh c)) x =
      boundaryCylinderPoleFieldExtension c v q := by
  rw [add_sub_cancel,boundaryCylinderPolePullback,dite_eq_left (show Real.artanh c ≤ q.1 from q.1.property),hx,add_sub_cancel]

theorem collar_weighted_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {c τ L : ℝ}, 1/2 ≤ c → c < 1 → 0 < τ →
      Real.sqrt τ ≤ 1 → Real.sqrt τ ≤ criticality c →
      ∀ A : FiniteDoublingData c U V, (∑ j, |A.boundaryWeight j|) ≤ L →
      boundaryContributionBound A τ (L*C*Real.sqrt τ) := by
  obtain ⟨B,hB,H⟩ := collar_boundary_pole_difference
  refine ⟨4*B,by positivity,?_⟩
  intro c τ L hc hc1 ht hr1 hd A hw p hp q hq
  let ρ := Real.sqrt τ
  have hr : 0 < ρ := Real.sqrt_pos.mpr ht
  have hc0 : 0 < c := by linarith
  let P := fun j => boundaryCylinderPoleFieldExtension c (A.boundaryAngle j)
  have hP (j) : |P j q-P j p| ≤ B*(ρ/4)⁻¹*collarMetric p q := by
    let x := Real.Angle.toReal (p.2-A.boundaryAngle j)
    let t := Real.Angle.toReal (q.2-p.2)
    have hx : (x : AddCircle (2*Real.pi)) = p.2-A.boundaryAngle j := Real.Angle.coe_toReal _
    have hy : ((x+t : ℝ) : AddCircle (2*Real.pi)) = q.2-A.boundaryAngle j := by
      rw [AddCircle.coe_add,hx,show (t : AddCircle (2*Real.pi)) = q.2-p.2 from Real.Angle.coe_toReal _]
      abel
    have hx' : |x| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have ht' : |t| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have h := H hc hc1 (by positivity : 0 < ρ/4) (by unfold ρ; linarith) (by unfold ρ; linarith)
      (sub_nonneg.mpr p.1.property) (by linarith [hp.2])
      (sub_nonneg.mpr q.1.property) (by linarith [hq.2])
      (x := x) (y := x+t) (by rw [show (x : Real.Angle) = p.2-A.boundaryAngle j from hx]; exact collar_chord hc0 hc1 hr hr1 p hp.1 j)
      (by rw [show ((x+t : ℝ) : Real.Angle) = q.2-A.boundaryAngle j from hy]; exact collar_chord hc0 hc1 hr hr1 q hq.1 j) (by linarith [Real.pi_pos])
      (by linarith [abs_add_le x t]) (A.boundaryAngle j)
    rw [collar_pole_lift _ q _ hy,collar_pole_lift _ p _ hx,sub_sub_sub_cancel_right,
      add_sub_cancel_left] at h
    exact h
  have hm : 0 ≤ collarMetric p q := by unfold collarMetric; positivity
  have hsum := weighted_abs_bound A.boundaryWeight (fun j => P j q-P j p) hw
    (by positivity : 0 ≤ B*(ρ/4)⁻¹*collarMetric p q) hP
  simp only [mul_sub,Finset.sum_sub_distrib,P] at hsum
  rw [boundaryContribution,boundaryContribution,← mul_sub,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left hsum ht.le).trans_eq ?_
  change τ * (L * (B*(ρ/4)⁻¹*collarMetric p q)) = L*(4*B)*ρ*collarMetric p q
  rw [show τ = ρ^2 from (Real.sq_sqrt ht.le).symm]
  field_simp

theorem waist_le_parameter {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      Real.sqrt (finiteDoublingWaistScale v d) ≤ d := by
  filter_upwards [exp_reciprocal_eventually_le_pow 1 hg one_pos,self_mem_nhdsWithin]
    with d h hd v hv
  change 0 < d at hd
  rw [pow_one,one_mul] at h
  apply le_trans _ h
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [sq,← Real.exp_add,← add_div,add_halves]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv hd.le)

theorem boundaryContribution_eventually {G L η : ℝ} (hg : 0 < G) (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∑ j, |A.boundaryWeight j|) ≤ L →
      boundaryContributionBound A (finiteDoublingWaistScale v d) η := by
  obtain ⟨C,hC,H⟩ := collar_weighted_bound (U := U) (V := V)
  filter_upwards [waist_le_parameter hg,waist_eventually_small hg
    (show 0 < η/(L*C) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hw hs hd hd1 v hv A ha p hp q hq
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hr := hw v hv
  have ht := H (realizationCriticalParameter_ge_half hd1.le) hc.2
    (finiteDoublingWaistScale_pos v d) (hr.trans (by linarith))
    (by rw [realizationCriticalParameter_criticality (by linarith)]; exact hr) A ha p hp q hq
  have h := (le_div_iff₀ (by positivity : 0 < L*C)).mp (hs v hv)
  rw [mul_comm] at h
  exact ht.trans (mul_le_mul_of_nonneg_right h (by unfold collarMetric; positivity))


end SteklovLean.Realization.Finite.BridgeScale
