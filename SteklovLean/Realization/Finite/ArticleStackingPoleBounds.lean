module

public import SteklovLean.Realization.Finite.ArticleStackingRelative

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! One-sided estimates keep the singular logarithm of at most one pole per interface. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem stack_kernel_upper {h : ℝ} (hh : 0 ≤ h) (φ : ℝ) :
    dampedLogKernel h φ ≤ |Real.log 2| := by
  let z : ℂ := (Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ = Real.exp (-h) := by simp [z, Complex.norm_exp, Complex.mul_re]
  change Real.log ‖1-z‖ ≤ _
  rcases (norm_nonneg (1-z)).eq_or_lt with e|e
  · rw [← e, Real.log_zero]
    exact abs_nonneg _
  have hn := norm_sub_le (1 : ℂ) z
  rw [norm_one,hz] at hn
  apply le_trans _ (le_abs_self _)
  apply Real.log_le_log e
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)]

theorem stack_boundary_upper {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) (φ : AddCircle (2 * Real.pi))
    (ne : q ≠ boundaryCylinderPoint c φ) :
    boundaryCylinderPoleFieldExtension c φ q ≤ 1 / |2 * criticality c| + modeConstant := by
  have h0 : 0 < c := by linarith
  let θ : Real.Angle := (q.2 : Real.Angle) - φ
  have ht : Real.artanh c ≤ (q.1 : ℝ) := q.1.property
  have hreg : (q.1 : ℝ) ≠ Real.artanh c ∨ (θ.toReal : Real.Angle) ≠ 0 := by
    rw [Real.Angle.coe_toReal]
    by_contra! h
    exact ne (Prod.ext (Subtype.ext h.1) (sub_eq_zero.mp h.2))
  have de := greenAngleNonzeroSum_coe_log_decomposition h0 hc1 ht le_rfl hreg
  rw [Real.Angle.coe_toReal] at de
  have hr := greenPositiveRemainderSum_uniform_bound_of_half_le hc hc1 le_rfl q.1 θ.toReal ht
  unfold boundaryCylinderPoleFieldExtension
  rw [dite_eq_right ne,boundaryCylinderPoleField,
    (boundaryCylinderPoleField_modes_hasSum h0 hc1 φ ⟨q,ne⟩).tsum_eq]
  change radialW q.1 / (2 * criticality c) - -1 / 2 *
    greenAngleNonzeroSum c q.1 (Real.artanh c) θ ≤ _
  rw [de]
  have hb := div_le_div_of_nonneg_right (radialW_abs_le_one q.1) (abs_nonneg (2*criticality c))
  rw [← abs_div] at hb
  unfold modeConstant
  unfold greenPositiveRemainderSum at hr
  linarith only [(le_abs_self _).trans hb,(abs_le.mp hr).2,
    stack_kernel_upper (abs_nonneg ((q.1 : ℝ)-Real.artanh c)) θ.toReal,
    stack_kernel_upper (by linarith : 0 ≤ (q.1 : ℝ)+Real.artanh c-2*Real.artanh c) θ.toReal,
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

theorem stack_dist_chord (x y : Real.Angle) :
    dist x y ≤ 3 * angleChord (x-y) := by
  have e : ‖((x-y).toReal : Real.Angle)‖ = |(x-y).toReal| := by
    apply (AddCircle.norm_coe_eq_abs_iff _ (by positivity : (2 * Real.pi) ≠ 0)).mpr
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi),mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.Angle.abs_toReal_le_pi _
  rw [Real.Angle.coe_toReal] at e
  rw [dist_eq_norm,e]
  linarith [angleChord_lower_bound_toReal (x-y)]

theorem stack_near_unique {N : ℕ} (a : Fin N → Real.Angle) {δ : ℝ}
    (sep : ∀ j k, j ≠ k → 6*δ ≤ dist (a j) (a k)) (x : stackCylinder) :
    Set.Subsingleton {j | cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a j)) x < δ} := by
  have near (j) (h : cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a j)) x < δ) :
      dist (x.2 : Real.Angle) (a j) < 3*δ := by
    let y : Real.Angle := x.2
    change |(x.1 : ℝ) - Real.artanh (4/5)| + angleChord (y - a j) < δ at h
    linarith [stack_dist_chord y (a j),abs_nonneg ((x.1 : ℝ) - Real.artanh (4/5))]
  intro j hj k hk
  by_contra ne
  have hn := near j hj
  rw [dist_comm] at hn
  linarith [near k hk,dist_triangle (a j) (x.2 : Real.Angle) (a k),sep j k ne]

theorem stack_pole_sum {N : ℕ} (a : Fin N → Real.Angle) (w : Fin N → ℝ)
    {δ ε W : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (hW : 0 ≤ W) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ W)
    (sep : ∀ j k, j ≠ k → 6*δ ≤ dist (a j) (a k)) (x : stackCylinder)
    (away : ∀ j, ε ≤ cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a j)) x) :
    let J := ∑ j, w j * boundaryCylinderPoleFieldExtension (4/5) (a j) x
    (-(N * (W * stackPoleBound δ)) - W * |Real.log ε|) ≤ J ∧ J ≤ N * (W * stackPoleBound δ) := by
  classical
  intro J
  let P := fun j => cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a j)) x < δ
  let B := W * stackPoleBound δ
  have card : (Finset.univ.filter P).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    exact stack_near_unique a sep x (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
  have bound (j) : -(B + if P j then W * |Real.log ε| else 0) ≤
      w j * boundaryCylinderPoleFieldExtension (4/5) (a j) x := by
    have hb (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
        (ha : r ≤ cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a j)) x) :
        |w j * boundaryCylinderPoleFieldExtension (4/5) (a j) x| ≤ W * stackPoleBound r := by
      rw [abs_mul,abs_of_nonneg (hw j).1]
      exact mul_le_mul (hw j).2 (boundary_relative (by norm_num : (1:ℝ)/2 ≤ 4/5)
        (by norm_num) hr hr1 x (a j) ha) (abs_nonneg _) hW
    split
    · apply le_trans _ (abs_le.mp (hb ε he he1 (away j))).1
      unfold B stackPoleBound
      linarith [mul_nonneg hW (abs_nonneg (Real.log δ))]
    · rename_i h
      rw [add_zero]
      exact (abs_le.mp (hb δ hd hd1 (le_of_not_gt h))).1
  constructor
  · apply le_trans _ (Finset.sum_le_sum (fun j _ => bound j))
    rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
      Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    have h : ((Finset.univ.filter P).card : ℝ) ≤ 1 := by exact_mod_cast card
    unfold B
    linarith [mul_le_of_le_one_left (mul_nonneg hW (abs_nonneg (Real.log ε))) h]
  have hc : ∑ _ : Fin N, B = N * (W * stackPoleBound δ) := by simp [B]
  rw [← hc]
  apply Finset.sum_le_sum
  intro j _
  have ne : x ≠ boundaryCylinderPoint (4/5) (a j) :=
    mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le (away j)).ne'
  apply le_trans (mul_le_mul_of_nonneg_left _ (hw j).1)
    (mul_le_mul_of_nonneg_right (hw j).2 (stackPoleBound_nonneg δ))
  unfold stackPoleBound
  linarith [stack_boundary_upper (by norm_num : (1:ℝ)/2 ≤ 4/5) (by norm_num) x (a j) ne,
    abs_nonneg (Real.log δ)]

theorem stack_order {ell : ℕ} {n : ℕ → ℕ}
    {a : (i : ℕ) → Fin (n i) → Real.Angle} {w : (i : ℕ) → Fin (n i) → ℝ}
    {α W : ℕ → ℝ} {δ ε B : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (hb : 0 ≤ B)
    (hw : ∀ i, 0 < i ∧ i < ell → 0 ≤ W i ∧ (∀ j, 0 ≤ w i j ∧ w i j ≤ W i) ∧
      (∀ j k, j ≠ k → 6*δ ≤ dist (a i j) (a i k)) ∧
      n i * (W i * stackPoleBound δ) ≤ B ∧
      2*B + W i * |Real.log ε| < stackingHalfGapHeight α i)
    {k l : ℕ} (hk : 0 < k) (hl : l ≤ ell) (hkl : k < l) (x : stackCylinder)
    (xk : x ∈ stackRetained ell n a ε k) (xl : x ∈ stackRetained ell n a ε l) :
    stackingSheetField ell n a w α k x < stackingSheetField ell n a w α l x := by
  let J := fun i => stackingInterfaceField ell n a w i x
  have bd (i) (hi : stackAway ell n a ε i x) :
      J i ≤ B ∧ (0 < i ∧ i < ell → B - J i < stackingHalfGapHeight α i) := by
    unfold J stackingInterfaceField
    split
    · rename_i h
      obtain ⟨hW,hj,sep,b,g⟩ := hw i h
      obtain ⟨lo,up⟩ := stack_pole_sum (a i) (w i) hd hd1 he he1 hW hj sep x (hi h)
      exact ⟨up.trans b,fun _ => by linarith⟩
    · rename_i h
      exact ⟨hb,fun e => (h e).elim⟩
  have inc (i) (hi : 0 < i ∧ i < ell) : α i < α (i+1) := by
    obtain ⟨hW,_,_,_,g⟩ := hw i hi
    unfold stackingHalfGapHeight at g
    linarith [mul_nonneg hW (abs_nonneg (Real.log ε))]
  have mono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ ell) : α i ≤ α j := by
    induction hij with
    | refl => exact le_rfl
    | @step j h ih => exact (ih (Nat.le_of_succ_le hj)).trans (inc j ⟨hi.trans_le h,hj⟩).le
  have u := upsilon_ge_one (by norm_num : (0:ℝ)<4/5) (by norm_num)
    (by norm_num [criticality]) x.1.property
  have growth := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (mono k l hk hkl.le hl))
  have gk := (bd k xk.2).2 (by omega)
  have gl := (bd (l-1) xl.1).2 (by omega)
  unfold stackingHalfGapHeight at gk gl
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at gl
  change α k * _ + J (k-1) - J k < α l * _ + J (l-1) - J l
  by_cases e : k+1 = l
  · rw [← e,Nat.add_sub_cancel] at gl
    subst l
    rw [Nat.add_sub_cancel]
    linarith only [gk,growth,(bd (k-1) xk.1).1,(bd (k+1) xl.2).1]
  linarith only [gk,gl,growth,(bd (k-1) xk.1).1,(bd l xl.2).1,
    mono (k+1) (l-1) (by omega) (by omega) (by omega),mono k l hk hkl.le hl]

end SteklovLean.Realization.Finite.BridgeScale
