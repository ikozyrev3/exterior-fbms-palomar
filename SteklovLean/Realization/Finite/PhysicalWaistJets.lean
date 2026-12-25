module

public import SteklovLean.Realization.Finite.InverseJetInduction
public import SteklovLean.Realization.Finite.PhysicalWaistVariation

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every real exponential operator jet has exactly its positive value as norm. -/
theorem norm_iteratedFDeriv_real_exp (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp x‖ = Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he : iteratedDeriv n Real.exp = Real.exp := by
    simpa only [one_mul,one_pow] using iteratedDeriv_exp_const_mul n 1
  rw [he,Real.norm_eq_abs,abs_of_pos (Real.exp_pos x)]

/-- An actual positive exponential has waist-normalized jets controlled by
jets of its logarithmic parameter. No bound on the exponential value is needed. -/
theorem normalized_exp_jet_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x : E} (n : ℕ) (hs : ContDiffAt ℝ ∞ h x) (D : ℝ)
    (hb : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k h x‖ ≤ D^k) :
    ‖iteratedFDeriv ℝ n (Real.exp ∘ h) x‖ / Real.exp (h x) ≤ n.factorial * D^n := by
  have hc := norm_iteratedFDeriv_comp_le_of_contDiffAt n hs Real.contDiff_exp.contDiffAt
    (Real.exp (h x)) D (fun k hk => (norm_iteratedFDeriv_real_exp k (h x)).le) hb
  apply (div_le_iff₀ (Real.exp_pos (h x))).mpr
  calc
    _ ≤ (n.factorial:ℝ) * Real.exp (h x) * D^n := hc
    _ = ((n.factorial:ℝ)*D^n)*Real.exp (h x) := by ring

/-- Original physical log waist in the original constrained input coordinates. -/
def doublingChartLogPhysicalWaist (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (d : ℝ) (e : ZMod gamma ⊕ ZMod b) (v : DoublingInputVariations gamma b) : ℝ :=
  d⁻¹ * doublingVarsigma (polygonDoublingInputChart gamma b v) +
    Real.log (doublingChartWaistRatio gamma b e v)

/-- Exponentiating the actual log waist recovers the original physical waist,
including both original full and half bridge-label families. -/
theorem doublingChartLogPhysicalWaist_exp {gamma b : ℕ} [NeZero gamma] [NeZero b]
    (d : ℝ) (e : ZMod gamma ⊕ ZMod b) (v : DoublingInputVariations gamma b)
    (hp : 0 < doublingChartWaistRatio gamma b e v) :
    Real.exp (doublingChartLogPhysicalWaist gamma b d e v) =
      doublingChartPhysicalWaist gamma b d e v := by
  simp only [doublingChartLogPhysicalWaist,Real.exp_add,Real.exp_log hp,
    doublingChartPhysicalWaist,finiteDoublingWaistScale,div_eq_mul_inv,mul_comm]

/-- Genuine smoothness at positive actual waist ratios. -/
theorem doublingChartLogPhysicalWaist_contDiffAt {gamma b : ℕ} [NeZero gamma] [NeZero b]
    (d : ℝ) (e : ZMod gamma ⊕ ZMod b) (v : DoublingInputVariations gamma b)
    (hp : 0 < doublingChartWaistRatio gamma b e v) :
    ContDiffAt ℝ ∞ (doublingChartLogPhysicalWaist gamma b d e) v := by
  have hs := (doublingCoordinateProjections_contDiff (I := ZMod gamma) (J := ZMod b)).1.comp
    (polygonDoublingInputChart_contDiff gamma b)
  exact (contDiff_const.mul hs).contDiffAt.add
    ((doublingChartWaistRatio_contDiff gamma b e).contDiffAt.log hp.ne')

/-- On ONE fixed original input ball all finite collections of log-waist
jets are O(1/d), uniformly in BOTH original bridge-label families. -/
theorem doublingChartLogPhysicalWaist_fixed_ball_jets
    (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r : ℝ, 0 < r ∧
      (∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r → ∀ e,
        0 < doublingChartWaistRatio gamma b e v) ∧
      ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
        ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
          ∀ e : ZMod gamma ⊕ ZMod b, ∀ k ≤ n,
            ‖iteratedFDeriv ℝ k (doublingChartLogPhysicalWaist gamma b d e) v‖ ≤ C/d := by
  obtain ⟨r,L,hr,hL,hpos,hlip⟩ := doublingChartWaistRatio_log_uniform_lipschitz gamma b
  let K := Metric.closedBall (0 : DoublingInputVariations gamma b) r
  have hK : IsCompact K := isCompact_closedBall _ _
  let sigma := fun v : DoublingInputVariations gamma b =>
    doublingVarsigma (polygonDoublingInputChart gamma b v)
  have hsigma : ContDiff ℝ ∞ sigma :=
    (doublingCoordinateProjections_contDiff (I := ZMod gamma) (J := ZMod b)).1.comp
      (polygonDoublingInputChart_contDiff gamma b)
  have hlogs (e : ZMod gamma ⊕ ZMod b) (v : DoublingInputVariations gamma b) (hv : v ∈ K) :
      ContDiffAt ℝ ∞ (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v := by
    apply (doublingChartWaistRatio_contDiff gamma b e).contDiffAt.log
    exact (hpos v (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv) e).ne'
  refine ⟨r,hr,hpos,?_⟩
  intro n
  have hb : ∀ p : Fin (n+1) × (ZMod gamma ⊕ ZMod b), ∃ A : ℝ, 0 < A ∧ ∀ v ∈ K,
      ‖iteratedFDeriv ℝ p.1 sigma v‖ +
        ‖iteratedFDeriv ℝ p.1 (fun w => Real.log (doublingChartWaistRatio gamma b p.2 w)) v‖ ≤ A := by
    intro p
    have hc : ContinuousOn (fun v : DoublingInputVariations gamma b =>
        ‖iteratedFDeriv ℝ p.1 sigma v‖ +
          ‖iteratedFDeriv ℝ p.1 (fun w => Real.log (doublingChartWaistRatio gamma b p.2 w)) v‖) K := by
      intro v hv
      have hn := continuous_norm (E := ContinuousMultilinearMap ℝ
        (fun _ : Fin p.1 => DoublingInputVariations gamma b) ℝ)
      have hj := (hsigma.contDiffAt (x := v)).continuousAt_iteratedFDeriv (k := p.1) (by simp)
      have hl := (hlogs p.2 v hv).continuousAt_iteratedFDeriv (k := p.1) (by simp)
      exact ((hn.continuousAt.comp hj).add (hn.continuousAt.comp hl)).continuousWithinAt
    obtain ⟨A,hA⟩ := hK.bddAbove_image hc
    refine ⟨max A 0+1,by positivity,?_⟩
    intro v hv
    exact (hA (mem_image_of_mem _ hv)).trans (by linarith [le_max_left A 0])
  choose A hA ha using hb
  let C := (∑ p : Fin (n+1) × (ZMod gamma ⊕ ZMod b), A p)+1
  have hC : 1 ≤ C := by
    have hh := Finset.sum_nonneg (fun p (_ : p ∈ Finset.univ) => (hA p).le)
    dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro d hd hd1 v hv e k hk
  have hvK : v ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hv
  let p : Fin (n+1) × (ZMod gamma ⊕ ZMod b) := (⟨k,by omega⟩,e)
  have hbC : ‖iteratedFDeriv ℝ k sigma v‖ +
      ‖iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖ ≤ C := by
    have hs := Finset.single_le_sum (s := Finset.univ) (a := p)
      (fun p (_ : p ∈ Finset.univ) => (hA p).le) (Finset.mem_univ p)
    exact (ha p v hvK).trans (by dsimp [C]; linarith)
  have hs : ContDiffAt ℝ k sigma v := hsigma.contDiffAt.of_le (by simp)
  have hl : ContDiffAt ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v :=
    (hlogs e v hvK).of_le (by simp)
  have heq : doublingChartLogPhysicalWaist gamma b d e =
      d⁻¹ • sigma + (fun w => Real.log (doublingChartWaistRatio gamma b e w)) := rfl
  rw [heq]
  simp only [Pi.smul_def]
  rw [iteratedFDeriv_add_apply (hs.const_smul d⁻¹) hl,
    iteratedFDeriv_const_smul_apply' hs]
  have hlogdiv : ‖iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖ ≤
      ‖iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖ / d := by
    apply (le_div_iff₀ hd).mpr
    exact mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ k
      (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v)) hd1
  calc
    _ ≤ ‖d⁻¹ • iteratedFDeriv ℝ k sigma v‖ +
        ‖iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖ := norm_add_le (d⁻¹ • iteratedFDeriv ℝ k sigma v)
          (iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v)
    _ ≤ ‖d⁻¹‖ * ‖iteratedFDeriv ℝ k sigma v‖ +
        ‖iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖ :=
      add_le_add (ContinuousMultilinearMap.opNorm_smul_le d⁻¹ (iteratedFDeriv ℝ k sigma v)) le_rfl
    _ = ‖iteratedFDeriv ℝ k sigma v‖ / d +
        ‖iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖ := by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),div_eq_mul_inv,mul_comm]
    _ ≤ (‖iteratedFDeriv ℝ k sigma v‖ +
        ‖iteratedFDeriv ℝ k (fun w => Real.log (doublingChartWaistRatio gamma b e w)) v‖)/d := by
      rw [add_div]; exact add_le_add (le_refl _) hlogdiv
    _ ≤ C/d := div_le_div_of_nonneg_right hbC hd.le


/-- The SAME actual prescribed-force family has ALL waist-normalized force
jets bounded by explicit powers d^(-n), on ONE fixed open force ball. Actual
positive physical waists, native admissibility and exact targets are retained. -/
theorem polygonDoublingForceVariation_normalized_physical_waist_jets
    (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B C : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ 0 < C ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces gamma b, ‖F‖ < delta →
        ContDiffAt ℝ ∞ (polygonDoublingForceVariation gamma b r d) F ∧
        ‖polygonDoublingForceVariation gamma b r d F‖ ≤ B*‖F‖+C*(d*Real.log (1/d)) ∧
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingForceVariation gamma b r d F) ∧
          criticalDoublingResidualMap d z = (0,0,F)) ∧
        ∀ e : ZMod gamma ⊕ ZMod b,
          0 < doublingChartPhysicalWaist gamma b d e (polygonDoublingForceVariation gamma b r d F)) ∧
      ∀ n : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ F : IndependentDoublingForces gamma b, ‖F‖ < delta →
          ‖iteratedFDeriv ℝ n (polygonDoublingForceVariation gamma b r d) F‖ ≤ A ∧
          ∀ e : ZMod gamma ⊕ ZMod b,
          ‖iteratedFDeriv ℝ n
            (doublingChartPhysicalWaist gamma b d e ∘ polygonDoublingForceVariation gamma b r d) F‖ /
            doublingChartPhysicalWaist gamma b d e (polygonDoublingForceVariation gamma b r d F) ≤
              A * (1/d)^n := by
  obtain ⟨r,delta0,B,C,hr,hdelta0,hB,hC,hbase,hjets⟩ :=
    polygonDoublingForceVariation_uniform_all_jets gamma b
  obtain ⟨s,hs,hpos,hlog⟩ := doublingChartLogPhysicalWaist_fixed_ball_jets gamma b
  let delta := min delta0 (s/(2*B))
  have hdelta : 0 < delta := lt_min hdelta0 (by positivity)
  have herr : ∀ᶠ d : ℝ in 𝓝[>] 0, C*(d*Real.log (1/d)) < s/2 := by
    have ht : Tendsto (fun d : ℝ => C*(d*Real.log (1/d))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul C
    exact ht.eventually_lt_const (by positivity : (0:ℝ)<s/2)
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces gamma b, ‖F‖ < delta →
      ‖polygonDoublingForceVariation gamma b r d F‖ ≤ s := by
    filter_upwards [hbase,herr] with d hd he
    intro F hF
    have hF0 := hF.trans_le (min_le_left delta0 (s/(2*B)))
    have hFB : B*‖F‖ < s/2 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*B)).mp
        (hF.trans_le (min_le_right delta0 (s/(2*B))))
      nlinarith
    have hh := (hd F hF0).2.1
    linarith
  have hfinite := eventual_uniform_finite_orders (𝓝[>] (0:ℝ))
    (Metric.ball (0 : IndependentDoublingForces gamma b) delta0)
    (fun d F n => ‖iteratedFDeriv ℝ n (polygonDoublingForceVariation gamma b r d) F‖)
    (fun n => by
      obtain ⟨K,hK,hb⟩ := hjets n
      exact ⟨K,hK,hb.mono (fun d hd F hF => hd F
        (by simpa only [Metric.mem_ball,dist_zero_right] using hF))⟩)
  refine ⟨r,delta,B,C,hr,hdelta,hB,hC,?_,?_⟩
  · filter_upwards [hbase,hsmall] with d hd hds
    intro F hF
    have hh := hd F (hF.trans_le (min_le_left delta0 (s/(2*B))))
    refine ⟨hh.1,hh.2.1,hh.2.2,?_⟩
    intro e
    rw [← doublingChartLogPhysicalWaist_exp d e _ (hpos _ (hds F hF) e)]
    exact Real.exp_pos _
  · intro n
    obtain ⟨D,hD,hdjets⟩ := hfinite n
    obtain ⟨L,hL,hljets⟩ := hlog n
    let V : ℝ := (n.factorial:ℝ)*L*D^n
    have hV : 1 ≤ V := by
      have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
      have hd : (1:ℝ) ≤ D^n := one_le_pow₀ hD
      have hp : (1:ℝ) ≤ (n.factorial:ℝ)*L := by nlinarith
      dsimp [V]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hd)]
    obtain ⟨J,hJ,hraw⟩ := hjets n
    refine ⟨max J ((n.factorial:ℝ)*V^n),lt_of_lt_of_le hJ (le_max_left _ _),?_⟩
    have hdpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    have hdle : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ 1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds |>.mono (fun d hd => hd.le)
    filter_upwards [hbase,hsmall,hdjets,hdpos,hdle,hraw] with d hd hds hdj hd0 hd1 hdr
    intro F hF
    have hF0 := hF.trans_le (min_le_left delta0 (s/(2*B)))
    refine ⟨(hdr F hF0).trans (le_max_left _ _),?_⟩
    intro e
    have hFmem : F ∈ Metric.ball (0 : IndependentDoublingForces gamma b) delta0 := by
      simpa only [Metric.mem_ball,dist_zero_right] using hF0
    let g := polygonDoublingForceVariation gamma b r d
    let h := doublingChartLogPhysicalWaist gamma b d e ∘ g
    have hg := (hd F hF0).1
    have hratio := hpos _ (hds F hF) e
    have hl := doublingChartLogPhysicalWaist_contDiffAt d e (g F) hratio
    have hh : ContDiffAt ℝ ∞ h F := hl.comp F hg
    have hlogbounds : ∀ k ≤ n, ‖iteratedFDeriv ℝ k h F‖ ≤ V/d := by
      intro k hk
      have hc := norm_iteratedFDeriv_comp_le_of_contDiffAt k hg hl (L/d) D
        (fun j hj => hljets d hd0 hd1 (g F) (hds F hF) e j (hj.trans hk))
        (fun j hj hjk => (hdj F hFmem j (hjk.trans hk)).trans (le_self_pow₀ hD (by omega)))
      calc
        _ ≤ (k.factorial:ℝ)*(L/d)*D^k := hc
        _ ≤ (n.factorial:ℝ)*(L/d)*D^n := by gcongr
        _ = V/d := by dsimp [V]; ring
    have hVD : 1 ≤ V/d := (le_div_iff₀ hd0).mpr (by simpa only [one_mul] using hd1.trans hV)
    have hc := normalized_exp_jet_bound n hh (V/d)
      (fun k hk hkn => (hlogbounds k hkn).trans (le_self_pow₀ hVD (by omega)))
    have heq : Real.exp ∘ h =ᶠ[𝓝 F] doublingChartPhysicalWaist gamma b d e ∘ g := by
      have hnear := ((doublingChartWaistRatio_contDiff gamma b e).contDiffAt.comp F hg).continuousAt.eventually
        (Ioi_mem_nhds hratio)
      filter_upwards [hnear] with G hG
      exact doublingChartLogPhysicalWaist_exp d e (g G) hG
    have hjet := (heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
    rw [hjet] at hc
    have hvalue : Real.exp (h F) = doublingChartPhysicalWaist gamma b d e (g F) :=
      doublingChartLogPhysicalWaist_exp d e (g F) hratio
    rw [hvalue] at hc
    calc
      _ ≤ (n.factorial:ℝ)*(V/d)^n := hc
      _ = ((n.factorial:ℝ)*V^n)*(1/d)^n := by
        simp only [div_eq_mul_inv,one_mul,mul_pow]; ring
      _ ≤ max J ((n.factorial:ℝ)*V^n)*(1/d)^n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SteklovLean.Realization.Finite


