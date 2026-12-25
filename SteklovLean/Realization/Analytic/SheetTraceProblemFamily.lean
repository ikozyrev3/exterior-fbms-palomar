module

public import SteklovLean.Realization.Analytic.SheetNeumannSeries
public import SteklovLean.Realization.Analytic.TraceErrorOperator

@[expose] public section

/-! The trace problem of lem:sheet in abstract form when the trace spaces depend on the cut, as for sheets with both full and
half holes. -/

noncomputable section
namespace Steklov.Realization.Analytic

section
variable {ι : Type*} [Fintype ι]

/-- A block operator with bounded entries, for families of spaces. -/
theorem exists_matrixOperator_family {X Y : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] (T : ∀ i j, X i →L[ℝ] Y j) {ε : ℝ} (hε : 0 ≤ ε)
    (hT : ∀ i j, ‖T i j‖ ≤ ε) :
    ∃ A : (∀ i, X i) →L[ℝ] (∀ j, Y j), ‖A‖ ≤ Fintype.card ι * ε ∧ ∀ z j, A z j = ∑ i, T i j (z i) := by
  refine ⟨ContinuousLinearMap.pi fun j => ∑ i, (T i j).comp (ContinuousLinearMap.proj i), ?_, fun z j => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have h1 (i : ι) (_ : i ∈ Finset.univ) : ‖(T i j).comp (ContinuousLinearMap.proj i) z‖ ≤ ε * ‖z‖ :=
      ((T i j).le_opNorm (z i)).trans (mul_le_mul (hT i j) (norm_le_pi_norm z i) (norm_nonneg _) hε)
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]
  · rw [ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply]
    rfl

theorem exists_blockError_family {X Y : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] (V : ∀ _ j : ι, Y j) (T : ∀ i j, X i →L[ℝ] Y j) {ε : ℝ}
    (hε : 0 ≤ ε) (hV : ∀ i j, ‖V i j‖ ≤ ε) (hT : ∀ i j, ‖T i j‖ ≤ ε) :
    ∃ A : (ι → ℝ) × (∀ i, X i) →L[ℝ] (∀ j, Y j), ‖A‖ ≤ 2 * (Fintype.card ι * ε) ∧
      ∀ z j, A z j = ∑ i, z.1 i • V i j + ∑ i, T i j (z.2 i) := by
  obtain ⟨A1, h1, h1'⟩ := exists_matrixOperator_family (X := fun _ : ι => ℝ) (Y := Y)
    (fun i j => (ContinuousLinearMap.id ℝ ℝ).smulRight (V i j)) hε (fun i j => by
      refine ContinuousLinearMap.opNorm_le_bound _ hε fun c => ?_
      change ‖c • V i j‖ ≤ _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hV i j) (norm_nonneg c))
  obtain ⟨A2, h2, h2'⟩ := exists_matrixOperator_family T hε hT
  refine ⟨A1.comp (ContinuousLinearMap.fst ℝ _ _) + A2.comp (ContinuousLinearMap.snd ℝ _ _), ?_, fun z j => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have h3 := (A1.le_opNorm z.1).trans (mul_le_mul h1 (norm_fst_le z) (norm_nonneg _) (by positivity))
    have h4 := (A2.le_opNorm z.2).trans (mul_le_mul h2 (norm_snd_le z) (norm_nonneg _) (by positivity))
    refine (norm_add_le (A1 z.1) (A2 z.2)).trans ?_
    linarith
  · change A1 z.1 j + A2 z.2 j = _
    rw [h1', h2']
    rfl

variable [DecidableEq ι] {A : ι → Type*} {X V W : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, CompleteSpace (X i)] [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] (evV : ∀ j, V j →ₗ[ℝ] (A j → ℝ)) (evW : ∀ j, W j →ₗ[ℝ] (A j → ℝ))
  (rX : ∀ j, X j →ₗ[ℝ] (A j → ℝ)) (mean : ∀ j, V j →L[ℝ] ℝ) (pr : ∀ j, V j →L[ℝ] X j)

/-- Mean and zero-mean part at every cut. -/
def splitTracesFamily : (∀ j, V j) →L[ℝ] (ι → ℝ) × (∀ j, X j) :=
  (ContinuousLinearMap.pi fun j => (mean j).comp (ContinuousLinearMap.proj j)).prod
    (ContinuousLinearMap.pi fun j => (pr j).comp (ContinuousLinearMap.proj j))

omit [DecidableEq ι] [∀ i, CompleteSpace (X i)] in
theorem norm_splitTracesFamily_le (hmean : ∀ j, ‖mean j‖ ≤ 1) (hpr : ∀ j, ‖pr j‖ ≤ 2) : ‖splitTracesFamily mean pr‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Y => ?_
  have h1 : ‖(splitTracesFamily mean pr Y).1‖ ≤ 2 * ‖Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h := ((mean j).le_opNorm (Y j)).trans (mul_le_mul (hmean j) (norm_le_pi_norm Y j) (norm_nonneg _) zero_le_one)
    exact h.trans (by linarith [norm_nonneg Y])
  have h2 : ‖(splitTracesFamily mean pr Y).2‖ ≤ 2 * ‖Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    exact ((pr j).le_opNorm (Y j)).trans (mul_le_mul (hpr j) (norm_le_pi_norm Y j) (norm_nonneg _) (by norm_num))
  exact max_le h1 h2

/-- **The trace problem, abstract form, for trace spaces that depend on the cut.** `own` and `ownN` are the readings at the cut
`j` of the datum of the lift from `i`: those of the datum if `i = j` and zero otherwise. -/
theorem abstract_sheet_problem_family (hevV : ∀ j, Function.Injective (evV j)) (hevW : ∀ j, Function.Injective (evW j))
    (hmean : ∀ j, ‖mean j‖ ≤ 1) (hpr : ∀ j, ‖pr j‖ ≤ 2) (hsplit : ∀ j F x, evV j F x = mean j F + rX j (pr j F) x)
    (one : ∀ j, W j) (hone : ∀ j, ‖one j‖ ≤ 1) (hone1 : ∀ j x, evW j (one j) x = 1) (P : ∀ j, X j →L[ℝ] W j) {ε C K : ℝ}
    (hε : 0 ≤ ε) (hC : 1 ≤ C) (hK : 0 ≤ K) (hP : ∀ j, ‖P j‖ ≤ K) (g : ι → ι → ℝ) (pv pn : ∀ _ j : ι, A j → ℝ)
    (lv ln own ownN : ∀ i j : ι, X i → A j → ℝ)
    (howneq : ∀ j f x, own j j f x = rX j f x) (hownne : ∀ i j, i ≠ j → ∀ f x, own i j f x = 0)
    (hownNeq : ∀ j f x, ownN j j f x = evW j (P j f) x) (hownNne : ∀ i j, i ≠ j → ∀ f x, ownN i j f x = 0)
    (hpv : ∀ i j, ∃ F : V j, ‖F‖ ≤ ε ∧ ∀ x, pv i j x = g j i + evV j F x)
    (hpn : ∀ i j, ∃ N : W j, ‖N‖ ≤ ε ∧ ∀ x, pn i j x = (if i = j then -1 else 0) + evW j N x)
    (hlv : ∀ i j f, ∃ F : V j, ‖F‖ ≤ ε * ‖f‖ ∧ ∀ x, lv i j f x = own i j f x + evV j F x)
    (hln : ∀ i j f, ∃ N : W j, ‖N‖ ≤ ε * ‖f‖ ∧ ∀ x, ln i j f x = ownN i j f x + evW j N x)
    (hlv1 : ∀ i j (c : ℝ) f f' x, lv i j (c • f + f') x = c * lv i j f x + lv i j f' x)
    (hln1 : ∀ i j (c : ℝ) f f' x, ln i j (c • f + f') x = c * ln i j f x + ln i j f' x)
    (G : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hG : ∀ b j, G b j = ∑ i, g j i * b i) (hGinv : ∀ m, ‖G.symm m‖ ≤ C * ‖m‖)
    (hsmall : C * (4 * (Fintype.card ι * ε)) ≤ 1 / 2) (Y : ∀ j, V j) :
    ∃ (b : ι → ℝ) (f : ∀ i, X i) (N : ∀ j, W j),
      (∀ j x, ∑ i, b i * pv i j x + ∑ i, lv i j (f i) x = evV j (Y j) x) ∧
      (∀ j x, ∑ i, b i * pn i j x + ∑ i, ln i j (f i) x =
        -(G.symm (fun j => mean j (Y j)) j) + evW j (P j (pr j (Y j))) x + evW j (N j) x) ∧
      ‖b‖ ≤ 4 * C * ‖Y‖ ∧ ‖f‖ ≤ 4 * C * ‖Y‖ ∧
      ‖N‖ ≤ 16 * C * ((1 + K) * C + 1) * (Fintype.card ι * ε) * ‖Y‖ := by
  have hown1 (i j : ι) (c : ℝ) (f f' : X i) (x : A j) : own i j (c • f + f') x = c * own i j f x + own i j f' x := by
    by_cases h : i = j
    · subst h
      simp only [howneq, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [hownne i j h, mul_zero, add_zero]
  have hownN1 (i j : ι) (c : ℝ) (f f' : X i) (x : A j) : ownN i j (c • f + f') x = c * ownN i j f x + ownN i j f' x := by
    by_cases h : i = j
    · subst h
      simp only [hownNeq, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [hownNne i j h, mul_zero, add_zero]
  have hownS (z : ∀ i, X i) (j : ι) (x : A j) : ∑ i, own i j (z i) x = rX j (z j) x := by
    rw [Finset.sum_eq_single j (fun i _ h => hownne i j h _ x) (fun h => (h (Finset.mem_univ j)).elim), howneq]
  have hownNS (z : ∀ i, X i) (j : ι) (x : A j) : ∑ i, ownN i j (z i) x = evW j (P j (z j)) x := by
    rw [Finset.sum_eq_single j (fun i _ h => hownNne i j h _ x) (fun h => (h (Finset.mem_univ j)).elim), hownNeq]
  choose VP hVPn hVPr using hpv
  choose WP hWPn hWPr using hpn
  have hTV (i j : ι) : ∃ T : X i →L[ℝ] V j, ‖T‖ ≤ ε ∧ ∀ f, evV j (T f) = fun x => lv i j f x - own i j f x := by
    refine exists_errorOperator (evV j) (hevV j) _ ?_ hε fun f => ?_
    · intro c f f'
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlv1, hown1]
      ring
    · exact (hlv i j f).imp fun F hF => ⟨hF.1, funext fun x => (sub_eq_iff_eq_add'.mpr (hF.2 x)).symm⟩
  have hTW (i j : ι) : ∃ T : X i →L[ℝ] W j, ‖T‖ ≤ ε ∧
      ∀ f, evW j (T f) = fun x => ln i j f x - ownN i j f x := by
    refine exists_errorOperator (evW j) (hevW j) _ ?_ hε fun f => ?_
    · intro c f f'
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hln1, hownN1]
      ring
    · exact (hln i j f).imp fun F hF => ⟨hF.1, funext fun x => (sub_eq_iff_eq_add'.mpr (hF.2 x)).symm⟩
  choose TV hTVn hTVr using hTV
  choose TW hTWn hTWr using hTW
  obtain ⟨EV, hEVn, hEVr⟩ := exists_blockError_family VP TV hε hVPn hTVn
  obtain ⟨EW, hEWn, hEWr⟩ := exists_blockError_family WP TW hε hWPn hTWn
  let S := splitTracesFamily mean pr
  let A0 : ((ι → ℝ) × (∀ i, X i)) ≃L[ℝ] ((ι → ℝ) × (∀ i, X i)) :=
    ContinuousLinearEquiv.prodCongr G (ContinuousLinearEquiv.refl ℝ _)
  let N0 : ((ι → ℝ) × (∀ i, X i)) →L[ℝ] (∀ j, W j) :=
    ContinuousLinearMap.pi fun j =>
      -(((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (∀ i, X i))).smulRight (one j)) +
      ((P j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := X) j)).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (∀ i, X i))
  have hN0v (z) (j : ι) : N0 z j = -(z.1 j • one j) + P j (z.2 j) := rfl
  have hN0r (z) (j : ι) (x : A j) : evW j (N0 z j) x = -(z.1 j) + evW j (P j (z.2 j)) x := by
    rw [hN0v, map_add, map_neg, map_smul]
    change -(z.1 j * evW j (one j) x) + _ = _
    rw [hone1, mul_one]
  have hN0 : ‖N0‖ ≤ 1 + K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h1 : ‖-(z.1 j • one j)‖ ≤ ‖z‖ := by
      rw [norm_neg, norm_smul]
      exact (mul_le_mul ((norm_le_pi_norm z.1 j).trans (norm_fst_le z)) (hone j) (norm_nonneg _)
        (norm_nonneg _)).trans_eq (mul_one _)
    have h2 : ‖P j (z.2 j)‖ ≤ K * ‖z‖ :=
      ((P j).le_opNorm _).trans (mul_le_mul (hP j) ((norm_le_pi_norm z.2 j).trans (norm_snd_le z)) (norm_nonneg _) hK)
    calc ‖N0 z j‖ ≤ ‖-(z.1 j • one j)‖ + ‖P j (z.2 j)‖ := norm_add_le _ _
      _ ≤ (1 + K) * ‖z‖ := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hcard : 0 ≤ (Fintype.card ι : ℝ) * ε := by positivity
  have hSn : ‖S‖ ≤ 2 := norm_splitTracesFamily_le mean pr hmean hpr
  have hE0 : ‖S.comp EV‖ ≤ 4 * (Fintype.card ι * ε) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hSn hEVn (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hE1 : ‖EW‖ ≤ 4 * (Fintype.card ι * ε) := hEWn.trans (by linarith)
  have hA0 (y) : ‖A0.symm y‖ ≤ C * ‖y‖ := by
    refine max_le ((hGinv y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) hC0)) ?_
    exact (norm_snd_le y).trans (le_mul_of_one_le_left (norm_nonneg y) hC)
  obtain ⟨z, ⟨hz, -⟩, hzn, hzN⟩ := sheet_neumannSeries A0 (S.comp EV) N0 EW hC0 (by positivity : 0 ≤ 1 + K)
    (by positivity) hA0 hE0 hE1 hN0 hsmall (S Y)
  have hSY : ‖S Y‖ ≤ 2 * ‖Y‖ := (S.le_opNorm Y).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg Y))
  have hzn' : ‖z‖ ≤ 4 * C * ‖Y‖ := hzn.trans ((mul_le_mul_of_nonneg_left hSY (by positivity)).trans_eq (by ring))
  have hreadV (j : ι) (x : A j) : evV j (EV z j) x =
      ∑ i, z.1 i * evV j (VP i j) x + (∑ i, lv i j (z.2 i) x - rX j (z.2 j) x) := by
    have h1 : ∑ i, evV j (TV i j (z.2 i)) x = ∑ i, lv i j (z.2 i) x - rX j (z.2 j) x := by
      simp only [hTVr, Finset.sum_sub_distrib, hownS]
    rw [hEVr, map_add, map_sum, map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, h1]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  have hreadW (j : ι) (x : A j) : evW j (EW z j) x =
      ∑ i, z.1 i * evW j (WP i j) x + (∑ i, ln i j (z.2 i) x - evW j (P j (z.2 j)) x) := by
    have h1 : ∑ i, evW j (TW i j (z.2 i)) x = ∑ i, ln i j (z.2 i) x - evW j (P j (z.2 j)) x := by
      simp only [hTWr, Finset.sum_sub_distrib, hownNS]
    rw [hEWr, map_add, map_sum, map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, h1]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨z.1, z.2, N0 z + EW z - N0 (A0.symm (S Y)), fun j x => ?_, fun j x => ?_, (norm_fst_le z).trans hzn',
    (norm_snd_le z).trans hzn', ?_⟩
  · have h1 : G z.1 j + mean j (EV z j) = mean j (Y j) := congrFun (congrArg Prod.fst hz) j
    have h2 : z.2 j + pr j (EV z j) = pr j (Y j) := congrFun (congrArg Prod.snd hz) j
    have h3 := congrFun (congrArg (rX j) h2) x
    rw [map_add, Pi.add_apply] at h3
    have h4 := hreadV j x
    have h5 : ∑ i, z.1 i * pv i j x = G z.1 j + ∑ i, z.1 i * evV j (VP i j) x := by
      rw [hG, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hVPr i j x]
      ring
    have h6 := hsplit j (EV z j) x
    have h7 := hsplit j (Y j) x
    linarith
  · have h1 : ∑ i, z.1 i * pn i j x = -(z.1 j) + ∑ i, z.1 i * evW j (WP i j) x := by
      have h2 : ∑ i, z.1 i * (if i = j then (-1 : ℝ) else 0) = -(z.1 j) := by simp
      rw [← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hWPr i j x]
      ring
    have h4 := hreadW j x
    have h5 : (N0 z + EW z - N0 (A0.symm (S Y))) j = N0 z j + EW z j - N0 (A0.symm (S Y)) j := rfl
    have h6 := hN0r (A0.symm (S Y)) j x
    change _ = -(G.symm (fun j => mean j (Y j)) j) + evW j (P j (pr j (Y j))) x at h6
    rw [h5, map_sub, map_add, Pi.sub_apply, Pi.add_apply, h6, hN0r, h1]
    linarith
  · refine hzN.trans ?_
    calc 2 * C * ((1 + K) * C + 1) * (4 * (Fintype.card ι * ε)) * ‖S Y‖
        ≤ 2 * C * ((1 + K) * C + 1) * (4 * (Fintype.card ι * ε)) * (2 * ‖Y‖) :=
          mul_le_mul_of_nonneg_left hSY (by positivity)
      _ = _ := by ring

end


end Steklov.Realization.Analytic
