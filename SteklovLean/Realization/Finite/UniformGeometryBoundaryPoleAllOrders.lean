module

public import SteklovLean.Realization.Finite.BoundaryKernelFrechetRate
public import SteklovLean.Realization.Finite.BoundaryPoleJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every genuine joint Frechet derivative of the ORIGINAL boundary pole
field, including its radial zero mode, is O(d⁻¹) on a compact moving-height
window. The centered nonzero-mode series has the stronger O(d^10) bound;
the sole inverse-gap loss comes from the actual zero-mode coefficient. -/
theorem boundaryCylinderPolePullback_joint_allOrders_critical_compact_bound
    (n : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ∀ v : AddCircle (2 * Real.pi), ∀ phi : ℝ,
        ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ =>
          boundaryCylinderPolePullback (realizationCriticalParameter d) v
            (realizationCriticalHeight d + q.1) q.2) (x, phi)‖ ≤ C / d := by
  obtain ⟨Cₛ, hCₛ, hseries⟩ :=
    boundaryPoleJetSeries_joint_allOrders_critical_compact_bound n 0 0 hK
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_abs.continuousOn
  have hradial (m : ℕ) : ∃ W : ℝ, 0 < W ∧ ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv m radialW t| ≤ W := by
    cases m with
    | zero =>
        refine ⟨1, by norm_num, ?_⟩
        intro t _
        simpa only [iteratedDeriv_zero] using radialW_abs_le_one t
    | succ m =>
        obtain ⟨W, hW, hbound⟩ := radialW_iteratedDeriv_succ_exp_bound m
        refine ⟨W, hW, ?_⟩
        intro t ht
        have hexp : Real.exp (-2 * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        exact (hbound t).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hW.le)
  choose W hWpos hWbound using hradial
  obtain ⟨_, _, hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨Cₛ + W n, add_pos hCₛ (hWpos n), ?_⟩
  filter_upwards [hseries, hgeometry (max B 0) (le_max_right _ _), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
      with d hseriesAtScale hgeom hdpos hdhalf
  intro x hx v phi
  have hxb : |x| ≤ max B 0 :=
    (hB (mem_image_of_mem abs hx)).trans (le_max_left B 0)
  have hd : 0 < d := hdpos
  have hdle : d ≤ 1 := by linarith
  have hc := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)).2
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let Aseries : ℝ × ℝ → ℝ := fun q => boundaryPoleJetSeries 0 0 c (T + q.1) q.2
  let Z : ℝ × ℝ → ℝ := fun q => (1 / (2 * d)) * radialW (T + q.1)
  let P : ℝ × ℝ → ℝ := fun q => boundaryCylinderPolePullback c v (T + q.1) q.2
  have hfar := (hgeom x hxb).1
  have hfar' : Real.artanh c + 1 < T + x := by simpa [c, T] using hfar
  have hcrit : criticality c = d :=
    realizationCriticalParameter_criticality (by linarith : d ≤ 1)
  have hsplit : P =ᶠ[𝓝 (x, phi)] fun q => Aseries q + Z q := by
    have hnear : {q : ℝ × ℝ | Real.artanh c + 1 < T + q.1} ∈ 𝓝 (x, phi) :=
      (isOpen_Ioi.preimage (continuous_const.add continuous_fst)).mem_nhds
        (by simpa [c] using hfar')
    filter_upwards [hnear] with q hq
    have hvalue := boundaryCylinderPolePullback_centered_eq_jetSeries hc hc1
      (le_of_lt hq) v q.2
    rw [hcrit] at hvalue
    dsimp [P, Aseries, Z]
    calc
      _ = radialW (T + q.1) / (2 * d) + boundaryPoleJetSeries 0 0 c (T + q.1) q.2 := by
        linarith
      _ = boundaryPoleJetSeries 0 0 c (T + q.1) q.2 +
          (1 / (2 * d)) * radialW (T + q.1) := by ring
  have hseriesAt : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => boundaryPoleJetSeries 0 0 c p.1 p.2) (T + x, phi) := by
    have hdomain : (T + x, phi) ∈ Ioi (Real.artanh c + 1) ×ˢ (univ : Set ℝ) :=
      ⟨hfar', mem_univ _⟩
    exact (boundaryPoleJetSeries_joint_contDiffOn 0 0 hc hc1).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hdomain)
  have hshift : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (T + q.1, q.2)) (x, phi) := by
    fun_prop
  have hAseries : ContDiffAt ℝ ∞ Aseries (x, phi) := by
    exact hseriesAt.comp (x, phi) hshift
  have hZ : ContDiffAt ℝ ∞ Z (x, phi) := by
    dsimp [Z]
    fun_prop
  have hF : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => radialW (T + q.1)) (x, phi) := by
    fun_prop
  have hAjet := hseriesAtScale x hx phi
  have hWjet :
      ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => radialW (T + q.1)) (x, phi)‖ ≤ W n := by
    let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hpull := scalarLinearPullback_iteratedFDeriv_bound L isOpen_univ
      radialW_contDiff.contDiffOn n (x := (T + x, phi)) (mem_univ (T + x))
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
    have hLn : ‖L‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
    have htpos : 0 ≤ T + x := by
      have hartanh : 0 ≤ Real.artanh c := Real.artanh_nonneg (by linarith : (0 : ℝ) ≤ c)
      linarith [hfar, hartanh]
    have hscalar : |iteratedDeriv n radialW (T + x)| ≤ W n := hWbound n (T + x) htpos
    have hbase : ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => radialW q.1)
        (T + x, phi)‖ ≤ W n := by
      calc
        _ ≤ |iteratedDeriv n radialW (T + x)| * ‖L‖ ^ n := hpull
        _ ≤ W n :=
          (mul_le_mul_of_nonneg_right hscalar (pow_nonneg (norm_nonneg L) n)).trans
            (mul_le_of_le_one_right (hWpos n).le hLn)
    have htranslate := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
      (f := fun q : ℝ × ℝ => radialW q.1) n (T, 0) (x, phi)
    have htranslate' :
        iteratedFDeriv ℝ n (fun q : ℝ × ℝ => radialW (T + q.1)) (x, phi) =
          iteratedFDeriv ℝ n (fun q : ℝ × ℝ => radialW q.1) (T + x, phi) := by
      simpa only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, zero_add] using htranslate
    rw [htranslate']
    exact hbase
  have hZjet : ‖iteratedFDeriv ℝ n Z (x, phi)‖ ≤ W n / (2 * d) := by
    change ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ =>
      (1 / (2 * d)) • radialW (T + q.1)) (x, phi)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hF.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * d))]
    calc
      _ ≤ (1 / (2 * d)) * W n :=
        mul_le_mul_of_nonneg_left hWjet (by positivity)
      _ = W n / (2 * d) := by ring
  have hcenterJet : ‖iteratedFDeriv ℝ n Aseries (x, phi)‖ ≤ Cₛ * d ^ (10 : ℕ) := by
    exact hAjet
  have hsmall : d ^ (10 : ℕ) ≤ 1 / d := by
    apply (le_div_iff₀ hd).2
    have hpow : d ^ (11 : ℕ) ≤ 1 := pow_le_one₀ hd.le hdle
    simpa only [pow_succ, mul_comm] using hpow
  have hmain :
      ‖iteratedFDeriv ℝ n P (x, phi)‖ ≤
          (Cₛ + W n) / d := by
    rw [(hsplit.iteratedFDeriv ℝ n).eq_of_nhds,
      fun_iteratedFDeriv_add_apply (f := Aseries) (g := Z)
        (hAseries.of_le (by simp)) (hZ.of_le (by simp))]
    calc
      _ ≤ Cₛ * d ^ (10 : ℕ) + W n / (2 * d) :=
        (norm_add_le _ _).trans (add_le_add hcenterJet hZjet)
      _ ≤ Cₛ / d + W n / d := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hsmall) hCₛ.le
        · apply div_le_div_of_nonneg_left (hWpos n).le hd (by nlinarith)
      _ = (Cₛ + W n) / d := by rw [add_div]
  simpa [P, c, T] using hmain


end SteklovLean.Realization.Finite


