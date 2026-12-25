module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Finite.ArticleStackingChart

@[expose] public section

/-! Two-point bounds for the stacking sheets on the boundary collar, in both the
radial and the angular direction. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- The two-point pole bound, for a criticality of either sign. -/
theorem collar_pole_difference_abs :
    ∃ C : ℝ, 0 < C ∧ ∀ {c h k x y r : ℝ}, 1/2 ≤ c → c < 1 →
      0 < r → r ≤ 1 → r ≤ |criticality c| →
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
  have hmi := le_mul_of_one_le_left hm hi
  have hval : |a-b| ≤ |k-h| := by
    simpa [a,b] using radialW_abs_sub_le (Real.artanh c+h) (Real.artanh c+k)
  have h₀ : |a/(2*criticality c)-b/(2*criticality c)| ≤ r⁻¹*m := by
    rw [← sub_div,abs_div,abs_mul,abs_two,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (hval.trans hmh) (by positivity)).trans
      (div_le_div_of_nonneg_left hm hr (by linarith))
  have h₁ := collar_log_difference hr hk hk' hh hh' hy hx
  have h₂ : |S-T| ≤ 4*r⁻¹*m+(3*Real.pi/2)*m := by
    refine (collar_square_difference hr hr1 hh hh' hk hk' hx hy hx' hy').trans ?_
    rw [inv_div,div_eq_mul_inv]
    have hmy : |y-x| ≤ m := le_add_of_nonneg_left (abs_nonneg _)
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

/-- Base points of a sheet in the boundary collar of width one half. -/
def stackCollar {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle) (ell : ℕ) (ρ : ℝ) (k : ℕ) :
    Set stackCylinder :=
  {q ∈ stackBase a ell ρ k | (q.1 : ℝ) ≤ Real.artanh (4/5) + 1/2}

theorem stack_collar_chord {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle} {ell k : ℕ}
    {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ ≤ 1) {q : stackCylinder} (hq : q ∈ stackBase a ell ρ k)
    (j : stackMarks ell n k) :
    ρ/4 ≤ (q.1 : ℝ)-Real.artanh (4/5) + angleChord (q.2-(show AddCircle (2*Real.pi) from a j.1.val.val j.2)) := by
  let p := boundaryCylinderPoint (4/5) (a j.1.val.val j.2)
  have h : ρ/4 ≤ cylinderPoleChordSeparation p q := by
    by_contra! hh
    have he := ambient_chord_upper (neckScale_pos (by norm_num) (by norm_num)) p q
      (by linarith : ρ/4 ≤ 1) hh.le
    have hb : annulusRadius (4/5) p.1 = 4/5 :=
      annulusRadius_boundary (by norm_num) (by norm_num)
    rw [hb] at he
    have hl : ρ ≤ dist (annulusCylinderPosition (4/5) p) (annulusCylinderPosition (4/5) q) := hq j
    linarith
  unfold cylinderPoleChordSeparation at h
  rw [abs_of_nonneg (sub_nonneg.mpr (show (p.1 : ℝ) ≤ q.1 from q.1.property))] at h
  exact h

theorem upsilon_stack_difference (p q : stackCylinder)
    (hq : (q.1 : ℝ) ≤ Real.artanh (4/5) + 1/2) :
    |upsilon (4/5) q.1 - upsilon (4/5) p.1| ≤ 4 * collarMetric p q := by
  let x : ℝ := p.1
  let y : ℝ := q.1
  let B : ℝ := 8/5+7/25*(y-Real.artanh (4/5))
  have hy : Real.artanh (4/5) ≤ y := q.1.property
  change y ≤ _ at hq
  have hb : |B| ≤ 3 := by
    unfold B
    rw [abs_le]
    constructor <;> linarith
  rw [show upsilon (4/5) y - upsilon (4/5) x =
      B*(radialW y-radialW x) + 7/25*(y-x)*radialW x by unfold upsilon B criticality; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 7/25)]
  refine (add_le_add (mul_le_mul hb (radialW_abs_sub_le x y) (abs_nonneg _) (by norm_num))
    (mul_le_of_le_one_right (by positivity) (radialW_abs_le_one x))).trans ?_
  change 3*|y-x| + 7/25*|y-x| ≤ 4*(|y-x|+_)
  linarith [abs_nonneg (y-x),abs_nonneg (Real.Angle.toReal (q.2-p.2))]

/-- Two-point bound of one interface on the collar. -/
theorem stack_interface_collar_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {ell i k : ℕ} {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
      {w : (i : ℕ) → Fin (n i) → ℝ} {ρ L : ℝ}, 0 < ρ → ρ ≤ 1 → 0 ≤ L →
      stackMass ell n w L → (i = k-1 ∨ i = k) →
      ∀ p ∈ stackCollar a ell ρ k, ∀ q ∈ stackCollar a ell ρ k,
      |stackingInterfaceField ell n a w i q - stackingInterfaceField ell n a w i p| ≤
          L*(C*ρ⁻¹*collarMetric p q) := by
  obtain ⟨B,hB,H⟩ := collar_pole_difference_abs
  refine ⟨4*B,by positivity,?_⟩
  intro ell i k n a w ρ L hr hr1 hL hm hik p hp q hq
  have hmet : 0 ≤ collarMetric p q := by unfold collarMetric; positivity
  unfold stackingInterfaceField
  by_cases hi : 0 < i ∧ i < ell
  · simp only [ite_eq_left hi]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine weighted_abs_bound (w i) _ (hm i hi) (by positivity) fun j => ?_
    let J : stackMarks ell n k := ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩
    let c : AddCircle (2*Real.pi) := a i j
    let x := Real.Angle.toReal (p.2-c)
    let t := Real.Angle.toReal (q.2-p.2)
    have hx : (x : AddCircle (2*Real.pi)) = p.2-c := Real.Angle.coe_toReal _
    have hy : ((x+t : ℝ) : AddCircle (2*Real.pi)) = q.2-c := by
      rw [AddCircle.coe_add,hx,
        show (t : AddCircle (2*Real.pi)) = q.2-p.2 from Real.Angle.coe_toReal _]
      abel
    have hx' : |x| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have ht' : |t| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have h := H (c := 4/5) (by norm_num) (by norm_num) (by positivity : 0 < ρ/4) (by linarith)
      (by
        rw [show criticality (4/5) = -(7/25) by norm_num [criticality],abs_neg,
          abs_of_pos (by norm_num)]
        linarith)
      (sub_nonneg.mpr p.1.property) (by linarith [hp.2])
      (sub_nonneg.mpr q.1.property) (by linarith [hq.2])
      (x := x) (y := x+t)
      (by rw [show (x : Real.Angle) = p.2-c from hx]; exact stack_collar_chord hr hr1 hp.1 J)
      (by
        rw [show ((x+t : ℝ) : Real.Angle) = q.2-c from hy]
        exact stack_collar_chord hr hr1 hq.1 J)
      (by linarith [Real.pi_pos]) (by linarith [abs_add_le x t]) c
    rw [collar_pole_lift _ q _ hy,collar_pole_lift _ p _ hx,sub_sub_sub_cancel_right,
      add_sub_cancel_left] at h
    refine h.trans_eq ?_
    unfold collarMetric
    rw [inv_div]
    ring
  simp only [ite_eq_right hi,sub_self,abs_zero]
  positivity

/-- For small `τ` every physical sheet is Lipschitz on its collar with an
arbitrarily small constant. -/
theorem stack_collar_lipschitz (n : ℕ → ℕ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackCollar a (m+2) (Real.sqrt τ) k,
        ∀ y ∈ stackCollar a (m+2) (Real.sqrt τ) k,
        |u k y - u k x| ≤ η * collarMetric x y := by
  obtain ⟨C,hC,H⟩ := stack_interface_collar_difference
  have hN := stackSize_pos n m
  let B := 1 + 2 * (stackSize n m * Real.exp 1 * C)
  have hB : 0 < B := by unfold B; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stackFactor_small n m one_pos,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,hr.eventually_lt_const (by positivity : 0 < η/B)]
    with τ fac ht ht1 small
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k hk x hx y hy
  obtain ⟨mass,growth⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  have hρ := Real.sqrt_pos.mpr ht
  have hm : 0 ≤ collarMetric x y := by unfold collarMetric; positivity
  have h₁ := H hρ (Real.sqrt_le_one.mpr ht1.le) (by positivity) mass (Or.inl rfl) x hx y hy
  have h₂ := H hρ (Real.sqrt_le_one.mpr ht1.le) (by positivity) mass (Or.inr rfl) x hx y hy
  have h₀ : |α k * (upsilon (4/5) y.1 - upsilon (4/5) x.1)| ≤ Real.sqrt τ * collarMetric x y := by
    rw [abs_mul]
    refine (mul_le_mul (growth k hk) (upsilon_stack_difference x y hy.2) (abs_nonneg _)
      (by positivity)).trans ?_
    have hp : 0 ≤ 2 * (stackSize n m * (τ * Real.exp 1)) * stackPoleBound τ :=
      mul_nonneg (by positivity) (stackPoleBound_nonneg τ)
    have hg : 0 ≤ 4 * ((m+2 : ℕ) : ℝ) * (τ * (2*|Real.log τ|)) := by positivity
    unfold stackFactor at fac
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hm
  have e : τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ := by
    nth_rewrite 1 [← Real.mul_self_sqrt ht.le]
    field_simp
  have h₃ : stackSize n m * (τ * Real.exp 1) * (C*(Real.sqrt τ)⁻¹*collarMetric x y) =
      stackSize n m * Real.exp 1 * C * Real.sqrt τ * collarMetric x y := by
    nth_rewrite 2 [← e]
    ring
  rw [h₃] at h₁ h₂
  have eu : u k y - u k x = α k * (upsilon (4/5) y.1 - upsilon (4/5) x.1) +
      ((stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) (k-1) y -
        stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) (k-1) x) -
      (stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) k y -
        stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) k x)) := by
    unfold u stackingSheetField
    ring
  rw [eu]
  refine (abs_add_le _ _).trans ((add_le_add h₀ ((abs_sub _ _).trans (add_le_add h₁ h₂))).trans ?_)
  have key := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hB).mp small).le hm
  unfold B at key
  linarith

end SteklovLean.Realization.Finite.BridgeScale
