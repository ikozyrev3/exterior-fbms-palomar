module

public import SteklovLean.Realization.Finite.BoundaryPoleSeriesJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Genuine JOINT source-height/relative-angle derivative of every original
mixed boundary-pole jet series. Summable operator bounds justify the exchange. -/
theorem boundaryPoleJetSeries_joint_hasFDerivAt (m l : ℕ) {c : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (p : ℝ × ℝ)
    (ht : Real.artanh c+1 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => boundaryPoleJetSeries m l c q.1 q.2)
      (boundaryPoleJetSeries (m+1) l c p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+
       boundaryPoleJetSeries m (l+1) c p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let R := fun (k : ℕ) (q : ℝ × ℝ) =>
    iteratedDeriv (m+1) (boundaryPoleCoefficient c (k+1)) q.1*
      iteratedDeriv l (fun t : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*t)) q.2
  let A := fun (k : ℕ) (q : ℝ × ℝ) =>
    iteratedDeriv m (boundaryPoleCoefficient c (k+1)) q.1*
      iteratedDeriv (l+1) (fun t : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*t)) q.2
  let F := fun (k : ℕ) (q : ℝ × ℝ) =>
    iteratedDeriv m (boundaryPoleCoefficient c (k+1)) q.1*
      iteratedDeriv l (fun t : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*t)) q.2
  let G := fun k q => R k q • ContinuousLinearMap.fst ℝ ℝ ℝ+
    A k q • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hder (k : ℕ) (q : ℝ × ℝ) : HasFDerivAt (F k) (G k q) q := by
    have hcos : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (((k+1 : ℕ) : ℝ)*t)) := by fun_prop
    have hr := (ContDiff.differentiable_iteratedDeriv' m
      ((boundaryPoleCoefficient_contDiff c (k+1)).of_le (by simp)) q.1).hasDerivAt
    have ha := (ContDiff.differentiable_iteratedDeriv' l (hcos.of_le (by simp)) q.2).hasDerivAt
    have hfst : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
    have hdr := hr.comp_hasFDerivAt q hfst
    have hda := ha.comp_hasFDerivAt q hsnd
    have hh := hdr.mul hda
    convert! hh using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [G,R,A,iteratedDeriv_succ]
    ring
  obtain ⟨br,hbr,hboundr⟩ := boundaryPoleMode_mixed_iteratedDeriv_uniform_majorant (m+1) l
  obtain ⟨ba,hba,hbounda⟩ := boundaryPoleMode_mixed_iteratedDeriv_uniform_majorant m (l+1)
  have hnorm (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ Ioi (Real.artanh c+1) ×ˢ (univ : Set ℝ)) :
      ‖G k q‖ ≤ br k+ba k := by
    have hr : ‖R k q‖ ≤ br k := by
      simpa only [boundaryPoleMode_mixed_iteratedDeriv] using hboundr c hc hc1 k q.1 q.2 hq.1.le
    have ha : ‖A k q‖ ≤ ba k := by
      simpa only [boundaryPoleMode_mixed_iteratedDeriv] using hbounda c hc hc1 k q.1 q.2 hq.1.le
    calc
      _ ≤ ‖R k q • ContinuousLinearMap.fst ℝ ℝ ℝ‖+
          ‖A k q • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ ‖R k q‖+‖A k q‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ _ := add_le_add hr ha
  have hp : p ∈ Ioi (Real.artanh c+1) ×ˢ (univ : Set ℝ) := ⟨ht,mem_univ _⟩
  have hs := hasFDerivAt_tsum_of_isPreconnected (hbr.add hba)
    (isOpen_Ioi.prod isOpen_univ) ((convex_Ioi (Real.artanh c+1)).isPreconnected.prod isPreconnected_univ)
    (fun k q _ => hder k q) hnorm hp
    (Summable.of_norm (boundaryPoleJetSeries_summable_norm m l hc hc1 ht.le p.2)) hp
  have hr : Summable (fun k => R k p) :=
    Summable.of_norm (boundaryPoleJetSeries_summable_norm (m+1) l hc hc1 ht.le p.2)
  have ha : Summable (fun k => A k p) :=
    Summable.of_norm (boundaryPoleJetSeries_summable_norm m (l+1) hc hc1 ht.le p.2)
  dsimp only [G] at hs
  rw [(hr.smul_const _).tsum_add (ha.smul_const _),hr.tsum_smul_const,ha.tsum_smul_const] at hs
  exact hs

/-- Every original mixed series is jointly C-infinity on the actual far
height/angle domain, derived from the jointly differentiated series tower. -/
theorem boundaryPoleJetSeries_joint_contDiffOn (m l : ℕ) {c : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => boundaryPoleJetSeries m l c p.1 p.2)
      (Ioi (Real.artanh c+1) ×ˢ (univ : Set ℝ)) := by
  let U := Ioi (Real.artanh c+1) ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hd (m l : ℕ) (p : ℝ × ℝ) (hp : p ∈ U) :=
    boundaryPoleJetSeries_joint_hasFDerivAt m l hc hc1 p hp.1
  have hall : ∀ n : ℕ, ∀ m l : ℕ,
      ContDiffOn ℝ n (fun p : ℝ × ℝ => boundaryPoleJetSeries m l c p.1 p.2) U := by
    intro n
    induction n with
    | zero =>
      intro m l
      exact contDiffOn_zero.mpr (fun p hp => (hd m l p hp).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro m l
      rw [show ((n+1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      refine ⟨fun p hp => (hd m l p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
      have hh : ContDiffOn ℝ n (fun p : ℝ × ℝ =>
          boundaryPoleJetSeries (m+1) l c p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+
          boundaryPoleJetSeries m (l+1) c p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
        ((ih (m+1) l).smul contDiffOn_const).add
        ((ih m (l+1)).smul contDiffOn_const)
      apply hh.congr
      intro p hp
      exact (hd m l p hp).fderiv
  exact contDiffOn_infty.mpr (fun n => hall n m l)

/-- Uniform far-tail bound for EVERY genuine joint Frechet operator norm
of every original mixed boundary-pole jet, uniform in both variables and c. -/
theorem boundaryPoleJetSeries_joint_allOrders_far_bound (n m l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2 : ℝ) ≤ c → c < 1 → ∀ p : ℝ × ℝ,
      Real.artanh c+1 < p.1 →
      ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => boundaryPoleJetSeries m l c q.1 q.2) p‖ ≤
        C*Real.exp (-(p.1-Real.artanh c)) := by
  induction n generalizing m l with
  | zero =>
    obtain ⟨C,hC,hbound⟩ := boundaryPoleJetSeries_far_bound m l
    refine ⟨C,hC,?_⟩
    intro c hc hc1 p hp
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hbound c hc hc1 p.1 p.2 hp.le
  | succ n ih =>
    obtain ⟨Cr,hCr,hr⟩ := ih (m+1) l
    obtain ⟨Ca,hCa,ha⟩ := ih m (l+1)
    refine ⟨Cr+Ca,add_pos hCr hCa,?_⟩
    intro c hc hc1 p hp
    let R := fun q : ℝ × ℝ => boundaryPoleJetSeries (m+1) l c q.1 q.2
    let A := fun q : ℝ × ℝ => boundaryPoleJetSeries m (l+1) c q.1 q.2
    have hR : ContDiffAt ℝ ∞ R p :=
      (boundaryPoleJetSeries_joint_contDiffOn (m+1) l hc hc1).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)
    have hA : ContDiffAt ℝ ∞ A p :=
      (boundaryPoleJetSeries_joint_contDiffOn m (l+1) hc hc1).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)
    have he : fderiv ℝ (fun q : ℝ × ℝ => boundaryPoleJetSeries m l c q.1 q.2) =ᶠ[𝓝 p]
        (fun q => R q • ContinuousLinearMap.fst ℝ ℝ ℝ+A q • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hp] with q hq
      exact (boundaryPoleJetSeries_joint_hasFDerivAt m l hc hc1 q hq).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ n).eq_of_nhds,
      fun_iteratedFDeriv_add_apply (f := fun q => R q • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (g := fun q => A q • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((hR.smul contDiffAt_const).of_le (by simp))
        ((hA.smul contDiffAt_const).of_le (by simp))]
    have hsmul {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f p)
        (v : (ℝ × ℝ) →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1) :
        ‖iteratedFDeriv ℝ n (fun q => f q • v) p‖ ≤ ‖iteratedFDeriv ℝ n f p‖ := by
      have hh := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).norm_iteratedFDeriv_comp_left hf
        (show (n : ℕ∞ω) ≤ ∞ by simp)
      have hn : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ 1 := by
        simpa only [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul] using hv
      exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hn)
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (fun q => R q • ContinuousLinearMap.fst ℝ ℝ ℝ) p‖+
          ‖iteratedFDeriv ℝ n (fun q => A q • ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ := norm_add_le _ _
      _ ≤ ‖iteratedFDeriv ℝ n R p‖+‖iteratedFDeriv ℝ n A p‖ :=
        add_le_add (hsmul hR _ (ContinuousLinearMap.norm_fst_le ..))
          (hsmul hA _ (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ Cr*Real.exp (-(p.1-Real.artanh c))+Ca*Real.exp (-(p.1-Real.artanh c)) :=
        add_le_add (hr c hc hc1 p hp) (ha c hc hc1 p hp)
      _ = _ := by ring

/-- On bounded moving offsets, EVERY joint height/angle Frechet jet of the
original series is O(d^10), uniformly over the entire relative-angle lift. -/
theorem boundaryPoleJetSeries_joint_allOrders_critical_compact_bound
    (n m l : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ∀ phi : ℝ,
        ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ =>
          boundaryPoleJetSeries m l (realizationCriticalParameter d)
            (realizationCriticalHeight d+q.1) q.2) (x,phi)‖ ≤ C*d^(10 : ℕ) := by
  obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨C,hC,hbound⟩ := boundaryPoleJetSeries_joint_allOrders_far_bound n m l
  obtain ⟨A,hA,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C*Real.exp (max B 0),by positivity,?_⟩
  filter_upwards [hgeometry (max B 0) (le_max_right _ _),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hgeom hdpos hdhalf
  intro x hx phi
  have hxb : |x| ≤ max B 0 := (hB (mem_image_of_mem abs hx)).trans (le_max_left B 0)
  have hd0 : 0 < d := hdpos
  have hc := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,by linarith⟩)).2
  have he := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun q : ℝ × ℝ => boundaryPoleJetSeries m l (realizationCriticalParameter d) q.1 q.2)
    n (realizationCriticalHeight d,0) (x,phi)
  have hh := hbound _ hc hc1 (realizationCriticalHeight d+x,phi) (hgeom x hxb).1
  have hn : ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ =>
      boundaryPoleJetSeries m l (realizationCriticalParameter d)
        (realizationCriticalHeight d+q.1) q.2) (x,phi)‖ =
      ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ =>
        boundaryPoleJetSeries m l (realizationCriticalParameter d) q.1 q.2)
        (realizationCriticalHeight d+x,phi)‖ := by
    simpa only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,zero_add] using congrArg norm he
  rw [hn]
  have heq := realizationCriticalHeight_exp_one_shift hd0 x
  change Real.exp (-(realizationCriticalHeight d+x-Real.artanh (realizationCriticalParameter d))) = _ at heq
  rw [heq] at hh
  have hexp : Real.exp (-x) ≤ Real.exp (max B 0) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hxb).1])
  have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (pow_nonneg hd0.le 10))
  exact hh.trans (by nlinarith only [hm])

end SteklovLean.Realization.Finite


