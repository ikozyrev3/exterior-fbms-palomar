module

public import SteklovLean.Realization.Finite.ArticleStackingRimHeights

@[expose] public section

/-! Sharp two sided bounds of the interface fields of the stacking: near its own centres the
field of interface `i` is minus half the gap height `h_i`, up to `O(τ)`; everywhere on the
retained sheets it is at least that. These are the constants `1/2` of the height bands. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- The damped logarithm is at most the logarithm of the distance to the pole. -/
theorem kernel_log_upper {h φ r : ℝ} (hh : 0 ≤ h) (hr : h + |φ| ≤ r)
    (ne : 1 - (Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0) :
    dampedLogKernel h φ ≤ Real.log r := by
  refine Real.log_le_log (norm_pos_iff.mpr ne) (le_trans ?_ hr)
  have e : 1 - (Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
      ((1 - Real.exp (-h) : ℝ) : ℂ) +
        (Real.exp (-h) : ℂ) * (1 - Complex.exp ((φ : ℂ) * Complex.I)) := by
    push_cast
    ring
  have h1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := Real.add_one_le_exp (-h)
  have h3 : ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ |φ| := by
    rw [← angleChord_coe]
    exact angleChord_coe_le_abs φ
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-h)),abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul h1 h3 (norm_nonneg _) zero_le_one
  linarith

/-- The upper bound of one boundary pole field near its pole. -/
theorem boundary_log_upper (x : stackCylinder) (φ : AddCircle (2*Real.pi))
    (ne : x ≠ boundaryCylinderPoint (4/5) φ) {r : ℝ}
    (hr : ‖collarLift (show Real.Angle from φ) x‖ ≤ r) :
    boundaryCylinderPoleFieldExtension (4/5) φ x ≤
      1 / |2 * criticality (4/5)| + modeConstant + Real.log (2*r) := by
  have h0 : (0:ℝ) < 4/5 := by norm_num
  have hc1 : (4/5:ℝ) < 1 := by norm_num
  let θ : Real.Angle := (x.2 : Real.Angle) - φ
  have ht : Real.artanh (4/5) ≤ (x.1 : ℝ) := x.1.property
  have hreg : (x.1 : ℝ) ≠ Real.artanh (4/5) ∨ (θ.toReal : Real.Angle) ≠ 0 := by
    rw [Real.Angle.coe_toReal]
    by_contra! h
    exact ne (Prod.ext (Subtype.ext h.1) (sub_eq_zero.mp h.2))
  have de := greenAngleNonzeroSum_coe_log_decomposition h0 hc1 ht le_rfl hreg
  rw [Real.Angle.coe_toReal] at de
  have hs := greenPositiveRemainderSum_uniform_bound_of_half_le (by norm_num : (1:ℝ)/2 ≤ 4/5)
    hc1 le_rfl x.1 θ.toReal ht
  unfold boundaryCylinderPoleFieldExtension
  rw [dite_eq_right ne,boundaryCylinderPoleField,
    (boundaryCylinderPoleField_modes_hasSum h0 hc1 φ ⟨x,ne⟩).tsum_eq]
  change radialW x.1 / (2 * criticality (4/5)) - -1 / 2 *
    greenAngleNonzeroSum (4/5) x.1 (Real.artanh (4/5)) θ ≤ _
  rw [de]
  have hb := div_le_div_of_nonneg_right (radialW_abs_le_one x.1)
    (abs_nonneg (2*criticality (4/5)))
  rw [← abs_div] at hb
  have hh : 0 ≤ (x.1 : ℝ) - Real.artanh (4/5) := by linarith
  have n1 : (x.1 : ℝ) - Real.artanh (4/5) ≤ r :=
    (le_abs_self _).trans ((norm_fst_le (collarLift (show Real.Angle from φ) x)).trans hr)
  have n2 : |θ.toReal| ≤ r := (norm_snd_le (collarLift (show Real.Angle from φ) x)).trans hr
  have nz : 1 - (Real.exp (-((x.1 : ℝ) - Real.artanh (4/5))) : ℂ) *
      Complex.exp ((θ.toReal : ℂ) * Complex.I) ≠ 0 := by
    intro e
    have e1 := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one,norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I,mul_one,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at e1
    have e2 : (x.1 : ℝ) - Real.artanh (4/5) = 0 := by
      have := Real.exp_eq_one_iff _ |>.mp e1.symm
      linarith
    rw [e2,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul] at e
    rcases hreg with h|h
    · exact h (by linarith)
    · apply h
      have e3 : angleChord (θ.toReal : Real.Angle) = 0 := by rw [angleChord_coe,e,norm_zero]
      have e4 := angleChord_lower_bound_toReal θ
      rw [Real.Angle.coe_toReal] at e3 ⊢
      rw [e3] at e4
      have e5 : θ.toReal = 0 := abs_nonpos_iff.mp (by linarith)
      exact Real.Angle.toReal_eq_zero_iff.mp e5
  have k := kernel_log_upper hh (by linarith : _ ≤ 2*r) nz
  rw [abs_of_nonneg hh,show (x.1 : ℝ)+Real.artanh (4/5)-2*Real.artanh (4/5) =
    (x.1 : ℝ)-Real.artanh (4/5) by ring]
  unfold modeConstant
  unfold greenPositiveRemainderSum at hs
  linarith only [(le_abs_self _).trans hb,(abs_le.mp hs).2,k,abs_nonneg (Real.log 2),
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

variable {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i+1) → Real.Angle} {q τ C d : ℝ}
  {p : StackingNormalizedHeightInput n m}

/-- Constant of the sharp interface bounds. -/
def bandError (n : ℕ → ℕ) (m : ℕ) (C d : ℝ) : ℝ :=
  markError n m d + 4*C + 4 +
    2*(stackSize n m + 1)*(1 / |2 * criticality (4/5)| + modeConstant) + 2*Real.log 768

theorem bandError_ge : markError n m d + 4*C + 4 ≤ bandError n m C d := by
  have := stackSize_pos n m
  have := modeConstant_nonneg
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768)
  have : 0 ≤ 2*(stackSize n m + 1)*(1 / |2 * criticality (4/5)| + modeConstant) := by positivity
  unfold bandError
  linarith

theorem rimError_le_markError : rimError n m d ≤ markError n m d := by
  have := rimError_nonneg n m d
  have := abs_nonneg (Real.log (min (d/6) 1))
  unfold markError
  linarith

/-- Sharp bounds of the waists. -/
theorem waist_window (hq : 0 < q) (ht : 0 < τ) (hp : ‖p.2.2‖ < C) {s : ℝ} (hs : 10*C < s)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p) (r : Fin (m+1))
    (j : Fin (n r.val+1)) :
    τ*q^r.val*(1-C/s) ≤ stackingPhysicalWaist n m v q τ p (r.val+1) j ∧
      stackingPhysicalWaist n m v q τ p (r.val+1) j ≤ τ*q^r.val*(1+2*(C/s)) := by
  have hC := (norm_nonneg _).trans_lt hp
  have hs0 : 0 < s := by linarith
  rw [data.2.1 r j]
  let z := (p.2.2 r).2.val j / s
  have hz : |z| ≤ C/s := by
    unfold z
    rw [abs_div,abs_of_pos hs0]
    exact div_le_div_of_nonneg_right
      ((stackingHeightVariables_waist_bound n m p.2.2 r j).trans hp.le) hs0.le
  have hx : C/s ≤ 1/10 := (div_le_iff₀ hs0).mpr (by linarith)
  have hz' := abs_le.mp hz
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.add_one_le_exp z]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := Real.add_one_le_exp (-z)
    rw [Real.exp_neg] at h1
    have h2 : 0 < 1-C/s := by linarith
    have h3 : 1-C/s ≤ (Real.exp z)⁻¹ := by linarith
    rw [le_inv_comm₀ h2 (Real.exp_pos _)] at h3
    refine h3.trans ((inv_le_iff_one_le_mul₀ h2).mpr ?_)
    have h4 : 0 < C/s := by positivity
    nlinarith

/-- Outside the cut disks the field of an interface is at least `-h_i/2 - O(τ)`. -/
theorem interface_lower (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (ht1 : τ < 1) (hd : 0 < d)
    (hp : ‖p.2.2‖ < C) (hs : 10*C + 4 < |Real.log τ|)
    (sep : stackingPhaseMetricSeparated n m v p.2.1 d)
    (data : stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p) (r : Fin (m+1))
    (x : stackCylinder)
    (haw : stackAway (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (Real.sqrt τ/4) (r.val+1) x) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) |Real.log τ|;
    -(stackingHalfGapHeight α (r.val+1)/2) - bandError n m C d*τ ≤
      stackingInterfaceField (m+2) (stackingHeightSourceCount n)
        (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q τ p) (r.val+1) x := by
  intro α
  have hC : 0 < C := (norm_nonneg _).trans_lt hp
  let s := |Real.log τ|
  change 10*C + 4 < s at hs
  have hs0 : 0 < s := by linarith
  let δ := min (d/6) 1
  have hM : 0 ≤ stackPoleBound δ := stackPoleBound_nonneg δ
  have hu : q^r.val ≤ 1 := pow_le_one₀ hq.le hq1
  have hiq : 0 < q^r.val := by positivity
  have act : 0 < r.val+1 ∧ r.val+1 < m+2 := by omega
  have hx : C/s ≤ 1/10 := (div_le_iff₀ hs0).mpr (by linarith)
  have hx0 : 0 < C/s := by positivity
  have pos := Real.sqrt_pos.mpr ht
  have hρ : Real.sqrt τ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using ht1
  let W := τ*q^r.val*(1+2*(C/s))
  have hW : 0 ≤ W := by unfold W; positivity
  have H := stack_pole_sum (stackingPhysicalAngle n m v p (r.val+1))
    (stackingPhysicalWaist n m v q τ p (r.val+1)) (δ := δ) (ε := Real.sqrt τ/4) (W := W)
    (by unfold δ; positivity) (min_le_right _ _) (by positivity) (by linarith) hW
    (fun j => by
      obtain ⟨h1,h2⟩ := waist_window hq ht hp (by linarith : 10*C < s) data r j
      exact ⟨le_trans (mul_nonneg (by positivity) (by linarith)) h1,h2⟩)
    (fun j j' ne => by
      rw [stackingPhysicalAngle_active n m v p r j,stackingPhysicalAngle_active n m v p r j']
      exact le_trans (by unfold δ; linarith [min_le_left (d/6) (1:ℝ)]) (sep.1 r j j' ne).le)
    x (haw act)
  have e : stackingInterfaceField (m+2) (stackingHeightSourceCount n)
      (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q τ p) (r.val+1) x =
      ∑ j, stackingPhysicalWaist n m v q τ p (r.val+1) j *
        boundaryCylinderPoleFieldExtension (4/5) (stackingPhysicalAngle n m v p (r.val+1) j) x := by
    unfold stackingInterfaceField
    exact ite_eq_left act
  rw [e]
  refine le_trans ?_ H.1
  have hn : ((n r.val : ℝ)+1) ≤ stackSize n m :=
    Finset.single_le_sum (f := fun j : Fin (m+1) => (n j.val : ℝ)+1)
      (fun _ _ => by positivity) (Finset.mem_univ r)
  have Tq : τ*q^r.val ≤ τ := mul_le_of_le_one_right ht.le hu
  have hW2 : W ≤ 2*τ := by
    calc W ≤ τ*2 := mul_le_mul Tq (by linarith) (by positivity) ht.le
      _ = 2*τ := by ring
  have hB : ((stackingHeightSourceCount n (r.val+1) : ℕ) : ℝ) * (W*stackPoleBound δ) ≤
      rimError n m d * τ := by
    change ((↑(n r.val+1)) : ℝ) * _ ≤ _
    push_cast
    calc ((n r.val : ℝ)+1)*(W*stackPoleBound δ) ≤ stackSize n m*(2*τ*stackPoleBound δ) :=
          mul_le_mul hn (mul_le_mul_of_nonneg_right hW2 hM) (by positivity) (stackSize_pos n m).le
      _ = rimError n m d*τ := by unfold rimError; ring
  have hlog : |Real.log (Real.sqrt τ/4)| ≤ s/2 + 2 := by
    have l4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have l40 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    rw [Real.log_div pos.ne' (by norm_num),Real.log_sqrt ht.le]
    have hs' : s = -Real.log τ := abs_of_neg (Real.log_neg ht ht1)
    rw [abs_le]
    constructor <;> linarith
  have hL : W*|Real.log (Real.sqrt τ/4)| ≤ stackingHalfGapHeight α (r.val+1)/2 + (4*C+4)*τ := by
    have h1 := (stack_half_height hq ht hp data r).1
    have h2 : W*|Real.log (Real.sqrt τ/4)| ≤ W*(s/2+2) := mul_le_mul_of_nonneg_left hlog hW
    have h3 : W*(s/2+2) = τ*q^r.val*(s-C)/2 + τ*q^r.val*(3/2*C+2+4*(C/s)) := by
      unfold W
      field_simp
      ring
    have h4 : τ*q^r.val*(3/2*C+2+4*(C/s)) ≤ τ*(4*C+4) :=
      mul_le_mul Tq (by linarith) (by positivity) ht.le
    change τ*q^r.val*(s-C) ≤ stackingHalfGapHeight α (r.val+1) at h1
    linarith
  have h5 := mul_le_mul_of_nonneg_right (bandError_ge (n := n) (m := m) (C := C) (d := d)) ht.le
  have h6 := mul_le_mul_of_nonneg_right (rimError_le_markError (n := n) (m := m) (d := d)) ht.le
  linarith

/-- At distance `O(√τ)` from its own centre the field is at most `-h_i/2 + O(τ)`. -/
theorem interface_near_upper (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (ht1 : τ < 1)
    (hp : ‖p.2.2‖ < C) (hs : 10*C + 4 < |Real.log τ|)
    (data : stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p) (r : Fin (m+1))
    (j : Fin (n r.val+1)) (x : stackCylinder)
    (haw : stackAway (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (Real.sqrt τ/4) (r.val+1) x)
    (hx : ‖collarLift (stackingPhysicalAngle n m v p (r.val+1) j) x‖ ≤ 384*Real.sqrt τ) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) |Real.log τ|
    stackingInterfaceField (m+2) (stackingHeightSourceCount n)
        (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q τ p) (r.val+1) x ≤
      -(stackingHalfGapHeight α (r.val+1)/2) + bandError n m C d*τ := by
  intro α
  classical
  have hC : 0 < C := (norm_nonneg _).trans_lt hp
  let s := |Real.log τ|
  change 10*C + 4 < s at hs
  have hs0 : 0 < s := by linarith
  have hu : q^r.val ≤ 1 := pow_le_one₀ hq.le hq1
  have hiq : 0 < q^r.val := by positivity
  have act : 0 < r.val+1 ∧ r.val+1 < m+2 := by omega
  have hx1 : C/s ≤ 1/10 := (div_le_iff₀ hs0).mpr (by linarith)
  have hx0 : 0 < C/s := by positivity
  have pos := Real.sqrt_pos.mpr ht
  let a := stackingPhysicalAngle n m v p (r.val+1)
  let w := stackingPhysicalWaist n m v q τ p (r.val+1)
  let U := 1 / |2 * criticality (4/5)| + modeConstant
  have hU : 0 ≤ U := by
    have := modeConstant_nonneg
    unfold U
    positivity
  have Tq : τ*q^r.val ≤ τ := mul_le_of_le_one_right ht.le hu
  have hw (l : Fin (n r.val+1)) : τ*q^r.val*(1-C/s) ≤ w l ∧ 0 ≤ w l ∧ w l ≤ 2*τ := by
    obtain ⟨h1,h2⟩ := waist_window hq ht hp (by linarith : 10*C < s) data r l
    refine ⟨h1,le_trans (mul_nonneg (by positivity) (by linarith)) h1,h2.trans ?_⟩
    calc τ*q^r.val*(1+2*(C/s)) ≤ τ*2 := mul_le_mul Tq (by linarith) (by positivity) ht.le
      _ = 2*τ := by ring
  have ne (l : Fin (n r.val+1)) : x ≠ boundaryCylinderPoint (4/5) (a l) :=
    mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr
      ((by positivity : 0 < Real.sqrt τ/4).trans_le (haw act l)).ne'
  have e : stackingInterfaceField (m+2) (stackingHeightSourceCount n)
      (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q τ p) (r.val+1) x =
      ∑ l : Fin (n r.val+1), w l * boundaryCylinderPoleFieldExtension (4/5) (a l) x := by
    unfold stackingInterfaceField
    exact ite_eq_left act
  rw [e]
  have b1 (l : Fin (n r.val+1)) : w l * boundaryCylinderPoleFieldExtension (4/5) (a l) x ≤
      2*τ*U :=
    (mul_le_mul_of_nonneg_left (stack_boundary_upper (by norm_num) (by norm_num) x (a l) (ne l))
      (hw l).2.1).trans (mul_le_mul_of_nonneg_right (hw l).2.2 hU)
  have b2 : w j * boundaryCylinderPoleFieldExtension (4/5) (a j) x ≤
      2*τ*(U+Real.log 768) - τ*q^r.val*(s-C)/2 := by
    have h1 := boundary_log_upper x (a j) (ne j) hx
    have l7 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768)
    rw [show 2*(384*Real.sqrt τ) = 768*Real.sqrt τ by ring,
      Real.log_mul (by norm_num) pos.ne',Real.log_sqrt ht.le] at h1
    have hs' : s = -Real.log τ := abs_of_neg (Real.log_neg ht ht1)
    have h2 := mul_le_mul_of_nonneg_left h1 (hw j).2.1
    have h3 := mul_le_mul_of_nonneg_right (hw j).2.2 (add_nonneg hU l7)
    have h4 := mul_le_mul_of_nonneg_right (hw j).1 (by positivity : 0 ≤ s/2)
    have h5 : τ*q^r.val*(1-C/s)*(s/2) = τ*q^r.val*(s-C)/2 := by field_simp
    rw [h5] at h4
    have h6 : w j * (1 / |2 * criticality (4/5)| + modeConstant +
        (Real.log 768 + Real.log τ/2)) = w j*(U+Real.log 768) - w j*(s/2) := by
      rw [hs']
      unfold U
      ring
    rw [h6] at h2
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have b3 : ∑ l ∈ Finset.univ.erase j, w l * boundaryCylinderPoleFieldExtension (4/5) (a l) x ≤
      stackSize n m*(2*τ*U) := by
    refine (Finset.sum_le_sum fun l _ => b1 l).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hn : ((n r.val : ℝ)+1) ≤ stackSize n m :=
      Finset.single_le_sum (f := fun j : Fin (m+1) => (n j.val : ℝ)+1)
        (fun _ _ => by positivity) (Finset.mem_univ r)
    refine le_trans ?_ hn
    have : (Finset.univ.erase j).card ≤ n r.val+1 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    exact_mod_cast this
  have h1 := (stack_half_height hq ht hp data r).2
  change stackingHalfGapHeight α (r.val+1) ≤ τ*q^r.val*(s+C) at h1
  have h2 : τ*q^r.val*C ≤ τ*C := mul_le_mul_of_nonneg_right Tq hC.le
  have h3 : bandError n m C d*τ = markError n m d*τ + 4*C*τ + 4*τ +
      stackSize n m*(2*τ*U) + 2*τ*U + 2*Real.log 768*τ := by
    unfold bandError U
    ring
  have h4 : 0 ≤ markError n m d*τ := mul_nonneg
    ((rimError_nonneg n m d).trans rimError_le_markError) ht.le
  have h5 : 0 ≤ C*τ := by positivity
  rw [h3]
  linarith

end SteklovLean.Realization.Embedding
