module

public import SteklovLean.Realization.Finite.BoundaryCubicFifthJointJets
public import SteklovLean.Realization.Finite.BoundaryCubicSeventhCoefficientJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- Every mixed mode sum through total order five is jointly continuous
all the way to the native straight boundary. -/
theorem boundaryCubicSeventhMixedJet_continuousOn (m l : ℕ) (hml : m+l ≤ 5) {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) :
    ContinuousOn (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1} := by
  obtain ⟨C,hC,hbound⟩ := boundaryCubicSeventhMixedJet_uniform_majorant m l hml
  have hu : Summable (fun k : ℕ => C/(((k+1:ℕ):ℝ)^2)) := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left C
  unfold boundaryCubicSeventhMixedJet
  refine continuousOn_tsum (u := fun k : ℕ => C/(((k+1:ℕ):ℝ)^2)) ?_ hu ?_
  · intro k
    have hr := (boundaryCubicSeventhDampedRadialMode_contDiff hc hc1 k).continuous_iteratedDeriv m (by simp)
    have ha : Continuous (iteratedDeriv l (fun x : ℝ => Real.cos (((k+1:ℕ):ℝ)*x))) := by
      have hh : ContDiff ℝ ∞ (fun x : ℝ => Real.cos (((k+1:ℕ):ℝ)*x)) := by fun_prop
      exact hh.continuous_iteratedDeriv l (by simp)
    exact ((hr.comp continuous_fst).mul (ha.comp continuous_snd)).continuousOn
  · intro k q hq
    exact hbound c hc hc1 q.1 hq q.2 k

/-- The mixed sums have their genuine joint Fréchet derivatives, with
both source and angular directions retained. -/
theorem boundaryCubicSeventhMixedJet_joint_hasFDerivAt (m l : ℕ) (hml : m+l < 5) {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2)
      (boundaryCubicSeventhMixedJet (m+1) l c p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       boundaryCubicSeventhMixedJet m (l+1) c p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let R := fun (k : ℕ) (q : ℝ × ℝ) =>
    iteratedDeriv (m+1) (boundaryCubicSeventhDampedRadialMode c k) q.1 *
      iteratedDeriv l (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) q.2
  let A := fun (k : ℕ) (q : ℝ × ℝ) =>
    iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) q.1 *
      iteratedDeriv (l+1) (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) q.2
  let F := fun (k : ℕ) (q : ℝ × ℝ) =>
    iteratedDeriv m (boundaryCubicSeventhDampedRadialMode c k) q.1 *
      iteratedDeriv l (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) q.2
  let G := fun k q => R k q • ContinuousLinearMap.fst ℝ ℝ ℝ +
    A k q • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hder (k : ℕ) (q : ℝ × ℝ) : HasFDerivAt (F k) (G k q) q := by
    have hcos : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (((k+1:ℕ):ℝ)*t)) := by fun_prop
    have hr := (ContDiff.differentiable_iteratedDeriv' m
      ((boundaryCubicSeventhDampedRadialMode_contDiff hc hc1 k).of_le (by simp)) q.1).hasDerivAt
    have ha := (ContDiff.differentiable_iteratedDeriv' l (hcos.of_le (by simp)) q.2).hasDerivAt
    have hfst : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
    have hh := (hr.comp_hasFDerivAt q hfst).mul (ha.comp_hasFDerivAt q hsnd)
    convert! hh using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [G,R,A,iteratedDeriv_succ]
    ring
  obtain ⟨Cr,hCr,hboundr⟩ := boundaryCubicSeventhMixedJet_uniform_majorant (m+1) l (by omega)
  obtain ⟨Ca,hCa,hbounda⟩ := boundaryCubicSeventhMixedJet_uniform_majorant m (l+1) (by omega)
  let u : ℕ → ℝ := fun k => (Cr+Ca)/(((k+1:ℕ):ℝ)^2)
  have hu : Summable u := by
    have hs : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [u,mul_one_div] using ((summable_nat_add_iff 1).mpr hs).mul_left (Cr+Ca)
  have hnorm (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) : ‖G k q‖ ≤ u k := by
    have hr : ‖R k q‖ ≤ Cr/(((k+1:ℕ):ℝ)^2) := hboundr c hc hc1 q.1 hq.1.le q.2 k
    have ha : ‖A k q‖ ≤ Ca/(((k+1:ℕ):ℝ)^2) := hbounda c hc hc1 q.1 hq.1.le q.2 k
    calc
      _ ≤ ‖R k q • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
          ‖A k q • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ ‖R k q‖+‖A k q‖ := by
        simp only [norm_smul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ _ := by dsimp [u]; simpa only [add_div,Real.norm_eq_abs] using add_le_add hr ha
  have hp' : p ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := ⟨hp,mem_univ _⟩
  have hs := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioi.prod isOpen_univ)
    ((convex_Ioi (0:ℝ)).isPreconnected.prod isPreconnected_univ)
    (fun k q _ => hder k q) hnorm hp'
    (boundaryCubicSeventhMixedJet_summable hc hc1 hp.le m l (by omega) p.2) hp'
  have hr : Summable (fun k => R k p) :=
    boundaryCubicSeventhMixedJet_summable hc hc1 hp.le (m+1) l (by omega) p.2
  have ha : Summable (fun k => A k p) :=
    boundaryCubicSeventhMixedJet_summable hc hc1 hp.le m (l+1) (by omega) p.2
  dsimp only [G] at hs
  rw [(hr.smul_const _).tsum_add (ha.smul_const _),hr.tsum_smul_const,ha.tsum_smul_const] at hs
  exact hs

/-- The original mixed sums are jointly C^n on the open physical side
whenever n further derivatives stay within total order five. -/
theorem boundaryCubicSeventhMixedJet_joint_contDiffOn (n m l : ℕ) (hnml : n+m+l ≤ 5) {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2)
      (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := by
  let U : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hall : ∀ n m l : ℕ, n+m+l ≤ 5 →
      ContDiffOn ℝ n (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2) U := by
    intro n
    induction n with
    | zero =>
      intro m l hm
      apply contDiffOn_zero.mpr
      exact (boundaryCubicSeventhMixedJet_continuousOn m l (by omega) hc hc1).mono
        (fun q hq => show 0 ≤ q.1 from (show 0 < q.1 from hq.1).le)
    | succ n ih =>
      intro m l hm
      rw [show ((n+1:ℕ):ℕ∞ω) = (n:ℕ∞ω)+1 by simp]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      refine ⟨fun p hp => (boundaryCubicSeventhMixedJet_joint_hasFDerivAt m l (by omega) hc hc1 p hp.1).differentiableAt.differentiableWithinAt,by simp,?_⟩
      have hh : ContDiffOn ℝ n (fun p : ℝ × ℝ =>
          boundaryCubicSeventhMixedJet (m+1) l c p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+
          boundaryCubicSeventhMixedJet m (l+1) c p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
        ((ih (m+1) l (by omega)).smul contDiffOn_const).add
          ((ih m (l+1) (by omega)).smul contDiffOn_const)
      apply hh.congr
      intro p hp
      exact (boundaryCubicSeventhMixedJet_joint_hasFDerivAt m l (by omega) hc hc1 p hp.1).fderiv
  exact hall n m l hnml

/-- The actual cubic seventh-order residual is jointly C⁵ at every open-side
point, rather than merely separately differentiable. -/
theorem boundaryPoleCubicSeventhResidual_joint_contDiffAt_five {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) {q : ℝ × ℝ} (hq : 0 < q.1) :
    ContDiffAt ℝ 5 (fun x : ℝ × ℝ => boundaryPoleCubicSeventhResidual c x.1 x.2) q := by
  have hs := boundaryCubicSeventhMixedJet_joint_contDiffOn 5 0 0 (by norm_num) hc hc1
  have hqU : q ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := ⟨hq,mem_univ _⟩
  have ht := hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hqU)
  simpa only [boundaryCubicSeventhMixedJet,boundaryCubicSeventhDampedRadialMode,iteratedDeriv_zero,
    boundaryPoleCubicSeventhResidual,boundaryCubicSeventhCoefficient,Nat.cast_ofNat] using ht

/-- Genuine joint Fréchet jets of every mixed residual series are uniformly
bounded through total order five, including arbitrary approach to the edge. -/
theorem boundaryCubicSeventhMixedJet_joint_frechet_uniform_bound (n m l : ℕ) (hnml : n+m+l ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 → ∀ p : ℝ × ℝ,
      0 < p.1 → ‖iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2) p‖ ≤ C := by
  induction n generalizing m l with
  | zero =>
    obtain ⟨C,hC,hbound⟩ := boundaryPoleCubicSeventhResidual_mixed_jets_uniform_bound m l (by omega)
    refine ⟨C,hC,?_⟩
    intro c hc hc1 p hp
    rw [norm_iteratedFDeriv_zero]
    have he := boundaryPoleCubicSeventhResidual_mixed_iteratedDeriv hc hc1 hp m l (by omega) p.2
    rw [← he]
    simpa only [Real.norm_eq_abs] using hbound c hc hc1 p.1 hp p.2
  | succ n ih =>
    obtain ⟨Cr,hCr,hr⟩ := ih (m+1) l (by omega)
    obtain ⟨Ca,hCa,ha⟩ := ih m (l+1) (by omega)
    refine ⟨Cr+Ca,add_pos hCr hCa,?_⟩
    intro c hc hc1 p hp
    let R := fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet (m+1) l c q.1 q.2
    let A := fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m (l+1) c q.1 q.2
    have hqU : p ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := ⟨hp,mem_univ _⟩
    have hR : ContDiffAt ℝ n R p :=
      (boundaryCubicSeventhMixedJet_joint_contDiffOn n (m+1) l (by omega) hc hc1).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds hqU)
    have hA : ContDiffAt ℝ n A p :=
      (boundaryCubicSeventhMixedJet_joint_contDiffOn n m (l+1) (by omega) hc hc1).contDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds hqU)
    have he : fderiv ℝ (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2) =ᶠ[𝓝 p]
        (fun q => R q • ContinuousLinearMap.fst ℝ ℝ ℝ+A q • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hp] with q hq
      exact (boundaryCubicSeventhMixedJet_joint_hasFDerivAt m l (by omega) hc hc1 q hq).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ n).eq_of_nhds,
      fun_iteratedFDeriv_add_apply (f := fun q => R q • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (g := fun q => A q • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (hR.smul contDiffAt_const) (hA.smul contDiffAt_const)]
    have hsmul {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ n f p)
        (v : (ℝ × ℝ) →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1) :
        ‖iteratedFDeriv ℝ n (fun q => f q • v) p‖ ≤ ‖iteratedFDeriv ℝ n f p‖ := by
      have hh := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).norm_iteratedFDeriv_comp_left hf le_rfl
      have hn : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ 1 := by
        simpa only [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul] using hv
      exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hn)
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (fun q => R q • ContinuousLinearMap.fst ℝ ℝ ℝ) p‖+
          ‖iteratedFDeriv ℝ n (fun q => A q • ContinuousLinearMap.snd ℝ ℝ ℝ) p‖ := norm_add_le _ _
      _ ≤ ‖iteratedFDeriv ℝ n R p‖+‖iteratedFDeriv ℝ n A p‖ :=
        add_le_add (hsmul hR _ (ContinuousLinearMap.norm_fst_le ..))
          (hsmul hA _ (ContinuousLinearMap.norm_snd_le ..))
      _ ≤ Cr+Ca := add_le_add (hr c hc hc1 p hp) (ha c hc hc1 p hp)

/-- All genuine Fréchet derivatives through order five of the actual
seventh residual share parameter-uniform bounds on the open half-plane. -/
theorem boundaryPoleCubicSeventhResidual_frechet_jets_uniform_bound (n : ℕ) (hn : n ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 → ∀ p : ℝ × ℝ,
      0 < p.1 → ‖iteratedFDeriv ℝ n
        (fun q : ℝ × ℝ => boundaryPoleCubicSeventhResidual c q.1 q.2) p‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := boundaryCubicSeventhMixedJet_joint_frechet_uniform_bound n 0 0 (by omega)
  refine ⟨C,hC,?_⟩
  intro c hc hc1 p hp
  have hh := hbound c hc hc1 p hp
  simpa only [boundaryCubicSeventhMixedJet,boundaryCubicSeventhDampedRadialMode,iteratedDeriv_zero,
    boundaryPoleCubicSeventhResidual,boundaryCubicSeventhCoefficient] using hh


/-- The true joint derivative extends continuously to the closed side;
the resulting derivative is the genuine within-half-plane derivative. -/
theorem boundaryCubicSeventhMixedJet_joint_hasFDerivWithinAt (m l : ℕ) (hml : m+l < 5) {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    HasFDerivWithinAt (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2)
      (boundaryCubicSeventhMixedJet (m+1) l c p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       boundaryCubicSeventhMixedJet m (l+1) c p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      {q : ℝ × ℝ | 0 ≤ q.1} p := by
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let F : ℝ × ℝ → ℝ := fun q => boundaryCubicSeventhMixedJet m l c q.1 q.2
  let G : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q =>
    boundaryCubicSeventhMixedJet (m+1) l c q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    boundaryCubicSeventhMixedJet m (l+1) c q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hUH : U ⊆ H := fun q h => (show 0 < q.1 from h).le
  have hcl : closure U = H := nativeOpenHalfPlane_closure
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hUconv : Convex ℝ U := by
    have he : U = (Ioi (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 < q.1) ↔ (0 < q.1 ∧ True)
      simp
    rw [he]
    exact (convex_Ioi _).prod convex_univ
  have hF : ContinuousOn F H := boundaryCubicSeventhMixedJet_continuousOn m l (by omega) hc hc1
  have hG : ContinuousOn G H :=
    ((boundaryCubicSeventhMixedJet_continuousOn (m+1) l (by omega) hc hc1).smul continuousOn_const).add
      ((boundaryCubicSeventhMixedJet_continuousOn m (l+1) (by omega) hc hc1).smul continuousOn_const)
  have hdiff : DifferentiableOn ℝ F U := by
    intro q hq
    exact (boundaryCubicSeventhMixedJet_joint_hasFDerivAt m l hml hc hc1 q hq).differentiableAt.differentiableWithinAt
  have he : fderiv ℝ F =ᶠ[𝓝[U] p] G := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (boundaryCubicSeventhMixedJet_joint_hasFDerivAt m l hml hc hc1 q hq).fderiv
  have hlim : Tendsto (fun q => fderiv ℝ F q) (𝓝[U] p) (𝓝 (G p)) := by
    have hh := (hG p hp).tendsto.mono_left (nhdsWithin_mono p hUH)
    exact hh.congr' he.symm
  have hfcont : ∀ q ∈ closure U, ContinuousWithinAt F U q := by
    intro q hq
    rw [hcl] at hq
    exact (hF q hq).mono hUH
  have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hUconv hUopen hfcont hlim
  simpa [hcl,F,G,H] using hh

/-- On the whole closed half-plane the seventh residual and its mixed sums
have genuine within-domain C^n regularity through total order five. -/
theorem boundaryCubicSeventhMixedJet_joint_contDiffOn_closed (n m l : ℕ) (hnml : n+m+l ≤ 5) {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1} := by
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  have hU : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hall : ∀ n m l : ℕ, n+m+l ≤ 5 →
      ContDiffOn ℝ n (fun q : ℝ × ℝ => boundaryCubicSeventhMixedJet m l c q.1 q.2) H := by
    intro n
    induction n with
    | zero =>
      intro m l hm
      exact contDiffOn_zero.mpr (boundaryCubicSeventhMixedJet_continuousOn m l (by omega) hc hc1)
    | succ n ih =>
      intro m l hm
      rw [show ((n+1:ℕ):ℕ∞ω) = (n:ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
      refine ⟨by simp, ?_⟩
      refine ⟨(fun p : ℝ × ℝ =>
          boundaryCubicSeventhMixedJet (m+1) l c p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+
          boundaryCubicSeventhMixedJet m (l+1) c p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ), ?_, ?_⟩
      · exact ((ih (m+1) l (by omega)).smul contDiffOn_const).add
          ((ih m (l+1) (by omega)).smul contDiffOn_const)
      · intro p hp
        exact boundaryCubicSeventhMixedJet_joint_hasFDerivWithinAt m l (by omega) hc hc1 p hp
  exact hall n m l hnml

/-- The literal seventh-order residual is C⁵ within the closed native
half-plane, including at the marked point. -/
theorem boundaryPoleCubicSeventhResidual_closed_contDiffOn_five {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) :
    ContDiffOn ℝ 5 (fun q : ℝ × ℝ => boundaryPoleCubicSeventhResidual c q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1} := by
  have hh := boundaryCubicSeventhMixedJet_joint_contDiffOn_closed 5 0 0 (by norm_num) hc hc1
  simpa only [boundaryCubicSeventhMixedJet,boundaryCubicSeventhDampedRadialMode,iteratedDeriv_zero,
    boundaryPoleCubicSeventhResidual,boundaryCubicSeventhCoefficient,Nat.cast_ofNat] using hh


/-- Uniform bounds for the genuine within-half-plane Fréchet jets of the
literal seventh residual hold at every edge point, including the pole. -/
theorem boundaryPoleCubicSeventhResidual_closed_frechet_jet_uniform_bound (n : ℕ) (hn : n ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 → ∀ p : ℝ × ℝ,
      0 ≤ p.1 → ‖iteratedFDerivWithin ℝ n
        (fun q : ℝ × ℝ => boundaryPoleCubicSeventhResidual c q.1 q.2)
        {q : ℝ × ℝ | 0 ≤ q.1} p‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := boundaryPoleCubicSeventhResidual_frechet_jets_uniform_bound n hn
  refine ⟨C,hC,?_⟩
  intro c hc hc1 p hp
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  let H : Set (ℝ × ℝ) := {q | 0 ≤ q.1}
  let F : ℝ × ℝ → ℝ := fun q => boundaryPoleCubicSeventhResidual c q.1 q.2
  have hU : UniqueDiffOn ℝ H := by
    have he : H = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change (0 ≤ q.1) ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hUH : U ⊆ H := fun q h => (show 0 < q.1 from h).le
  have hpcl : p ∈ closure U := by rw [nativeOpenHalfPlane_closure]; exact hp
  have : NeBot (𝓝[U] p) := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have hF : ContDiffOn ℝ 5 F H := boundaryPoleCubicSeventhResidual_closed_contDiffOn_five hc hc1
  have hcont : ContinuousWithinAt (fun q => ‖iteratedFDerivWithin ℝ n F H q‖) H p :=
    (hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hn) hU p hp).norm
  have hlim : Tendsto (fun q => ‖iteratedFDerivWithin ℝ n F H q‖) (𝓝[U] p)
      (𝓝 ‖iteratedFDerivWithin ℝ n F H p‖) := hcont.tendsto.mono_left (nhdsWithin_mono p hUH)
  apply le_of_tendsto_of_tendsto (b := 𝓝[U] p) hlim (tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hqpos : 0 < q.1 := hq
  have hFq := boundaryPoleCubicSeventhResidual_joint_contDiffAt_five hc hc1 hqpos
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (hFq.of_le (by exact_mod_cast hn)) hqpos.le]
  exact hbound c hc hc1 q hqpos


end SteklovLean.Realization.Finite
