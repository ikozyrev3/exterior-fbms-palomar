module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import SteklovLean.Realization.Finite.ReflectedTwoHeightJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Coordinate gradient on the ORIGINAL three relative coordinates, with
both independent heights and the relative angle in the standard product norm. -/
def threeCoordinateGradient (a b c : ℝ) : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
  a • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)+
  b • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)+
  c • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ

/-- The standard product-coordinate gradient has its actual operator bound. -/
theorem threeCoordinateGradient_norm_le (a b c : ℝ) :
    ‖threeCoordinateGradient a b c‖ ≤ |a|+|b|+|c| := by
  let P1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P3 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hP1 : ‖P1‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
  have hP2 : ‖P2‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
  have hP3 : ‖P3‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have h1 := norm_add_le (a • P1+b • P2) (c • P3)
  have h2 := norm_add_le (a • P1) (b • P2)
  have ha : ‖a • P1‖ ≤ |a| := by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hP1
  have hb : ‖b • P2‖ ≤ |b| := by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hP2
  have hc : ‖c • P3‖ ≤ |c| := by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hP3
  exact h1.trans (by linarith)

/-- GENUINE joint derivative of every original reflected mixed jet series.
Summable OPERATOR bounds justify differentiation of the original natural-order sum. -/
theorem greenReflectedMixedJetSeries_joint_hasFDerivAt (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : (ℝ × ℝ) × ℝ)
    (ht : Real.artanh c+1 < p.1.1) (hs : Real.artanh c+1 < p.1.2) :
    HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c q.1.1 q.1.2 q.2)
      (threeCoordinateGradient
        (greenReflectedMixedJetSeries (m+1) r l c p.1.1 p.1.2 p.2)
        (greenReflectedMixedJetSeries m (r+1) l c p.1.1 p.1.2 p.2)
        (greenReflectedMixedJetSeries m r (l+1) c p.1.1 p.1.2 p.2)) p := by
  let P1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P3 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let F := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm m r l c (k+2) q.1.1 q.1.2 q.2
  let R := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm (m+1) r l c (k+2) q.1.1 q.1.2 q.2
  let S := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm m (r+1) l c (k+2) q.1.1 q.1.2 q.2
  let A := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm m r (l+1) c (k+2) q.1.1 q.1.2 q.2
  let G := fun k q => R k q • P1+S k q • P2+A k q • P3
  have hder (k : ℕ) (q : (ℝ × ℝ) × ℝ) : HasFDerivAt (F k) (G k q) q := by
    have hcos : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (((k+2 : ℕ) : ℝ)*t)) := by fun_prop
    have hr := (ContDiff.differentiable_iteratedDeriv' m
      ((greenDecayingMode_contDiff c (k+2)).of_le (by simp)) q.1.1).hasDerivAt
    have hs := (ContDiff.differentiable_iteratedDeriv' r
      ((greenDecayingMode_contDiff c (k+2)).of_le (by simp)) q.1.2).hasDerivAt
    have ha := (ContDiff.differentiable_iteratedDeriv' l (hcos.of_le (by simp)) q.2).hasDerivAt
    have hfst : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.1)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) q := hasFDerivAt_fst
    have h1 : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.1.1) P1 q :=
      hasFDerivAt_fst.comp q hfst
    have h2 : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.1.2) P2 q :=
      hasFDerivAt_snd.comp q hfst
    have h3 : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.2) P3 q := hasFDerivAt_snd
    have hh := ((((hr.comp_hasFDerivAt q h1).const_mul
      (greenModeReflection c (k+2)/(2*((k+2 : ℕ) : ℝ)*(((k+2 : ℕ) : ℝ)^2-1)))).mul
        (hs.comp_hasFDerivAt q h2)).mul (ha.comp_hasFDerivAt q h3))
    convert! hh using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [G,R,S,A,P1,P2,P3,greenReflectedMixedTerm,iteratedDeriv_succ]
    ring
  obtain ⟨br,hbr,hbrbound⟩ := greenReflectedMixedTerm_uniform_majorant (m+1) r l
  obtain ⟨bs,hbs,hbsbound⟩ := greenReflectedMixedTerm_uniform_majorant m (r+1) l
  obtain ⟨ba,hba,hbabound⟩ := greenReflectedMixedTerm_uniform_majorant m r (l+1)
  let U := (Ioi (Real.artanh c+1) ×ˢ Ioi (Real.artanh c+1)) ×ˢ (univ : Set ℝ)
  have hnorm (k : ℕ) (q : (ℝ × ℝ) × ℝ) (hq : q ∈ U) : ‖G k q‖ ≤ br k+bs k+ba k := by
    have hr : ‖R k q‖ ≤ br k := hbrbound c hc hc1 k q.1.1 q.1.2 q.2 hq.1.1.le hq.1.2.le
    have hs : ‖S k q‖ ≤ bs k := hbsbound c hc hc1 k q.1.1 q.1.2 q.2 hq.1.1.le hq.1.2.le
    have ha : ‖A k q‖ ≤ ba k := hbabound c hc hc1 k q.1.1 q.1.2 q.2 hq.1.1.le hq.1.2.le
    exact (threeCoordinateGradient_norm_le (R k q) (S k q) (A k q)).trans
      (by simpa only [Real.norm_eq_abs] using add_le_add (add_le_add hr hs) ha)
  have hp : p ∈ U := ⟨⟨ht,hs⟩,mem_univ _⟩
  have hsum := hasFDerivAt_tsum_of_isPreconnected ((hbr.add hbs).add hba)
    ((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ)
    (((convex_Ioi (Real.artanh c+1)).isPreconnected.prod (convex_Ioi (Real.artanh c+1)).isPreconnected).prod isPreconnected_univ)
    (fun k q _ => hder k q) hnorm hp
    (Summable.of_norm (greenReflectedMixedTerm_summable_norm m r l hc hc1 ht.le hs.le p.2)) hp
  have hr : Summable (fun k => R k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm (m+1) r l hc hc1 ht.le hs.le p.2)
  have hs' : Summable (fun k => S k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm m (r+1) l hc hc1 ht.le hs.le p.2)
  have ha : Summable (fun k => A k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm m r (l+1) hc hc1 ht.le hs.le p.2)
  dsimp only [G] at hsum
  rw [((hr.smul_const P1).add (hs'.smul_const P2)).tsum_add (ha.smul_const P3),
    (hr.smul_const P1).tsum_add (hs'.smul_const P2),hr.tsum_smul_const,hs'.tsum_smul_const,ha.tsum_smul_const] at hsum
  exact hsum

/-- Actual JOINT C-infinity of EVERY reflected mixed jet, on its original
open two-height far domain and the entire angular lift. -/
theorem greenReflectedMixedJetSeries_joint_contDiffOn (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c p.1.1 p.1.2 p.2)
      ((Ioi (Real.artanh c+1) ×ˢ Ioi (Real.artanh c+1)) ×ˢ (univ : Set ℝ)) := by
  let U := (Ioi (Real.artanh c+1) ×ˢ Ioi (Real.artanh c+1)) ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ
  have hd (m r l : ℕ) (p : (ℝ × ℝ) × ℝ) (hp : p ∈ U) :=
    greenReflectedMixedJetSeries_joint_hasFDerivAt m r l hc hc1 p hp.1.1 hp.1.2
  have hall : ∀ n : ℕ, ∀ m r l : ℕ, ContDiffOn ℝ n
      (fun p : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c p.1.1 p.1.2 p.2) U := by
    intro n
    induction n with
    | zero =>
      intro m r l
      exact contDiffOn_zero.mpr (fun p hp => (hd m r l p hp).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro m r l
      rw [show ((n+1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      refine ⟨fun p hp => (hd m r l p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
      have hh : ContDiffOn ℝ n (fun p : (ℝ × ℝ) × ℝ => threeCoordinateGradient
          (greenReflectedMixedJetSeries (m+1) r l c p.1.1 p.1.2 p.2)
          (greenReflectedMixedJetSeries m (r+1) l c p.1.1 p.1.2 p.2)
          (greenReflectedMixedJetSeries m r (l+1) c p.1.1 p.1.2 p.2)) U := by
        unfold threeCoordinateGradient
        exact (((ih (m+1) r l).smul contDiffOn_const).add
          ((ih m (r+1) l).smul contDiffOn_const)).add ((ih m r (l+1)).smul contDiffOn_const)
      apply hh.congr
      intro p hp
      exact (hd m r l p hp).fderiv
  exact contDiffOn_infty.mpr (fun n => hall n m r l)

/-- ALL JOINT reflected Frechet operator norms retain the ORIGINAL
exponential far-tail rate, uniformly in both heights, angle and c. -/
theorem greenReflectedMixedJetSeries_joint_allOrders_far_bound (n m r l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ p : (ℝ × ℝ) × ℝ,
      Real.artanh c+1 < p.1.1 → Real.artanh c+1 < p.1.2 →
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ =>
        greenReflectedMixedJetSeries m r l c q.1.1 q.1.2 q.2) p‖ ≤
          C*Real.exp (-2*(p.1.1+p.1.2-2*Real.artanh c)) := by
  induction n generalizing m r l with
  | zero =>
    obtain ⟨C,hC,hbound⟩ := greenReflectedMixedJetSeries_far_bound m r l
    refine ⟨C,hC,?_⟩
    intro c hc hc1 p ht hs
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hbound c hc hc1 p.1.1 p.1.2 p.2 ht.le hs.le
  | succ n ih =>
    obtain ⟨Cr,hCr,hr⟩ := ih (m+1) r l
    obtain ⟨Cs,hCs,hs⟩ := ih m (r+1) l
    obtain ⟨Ca,hCa,ha⟩ := ih m r (l+1)
    refine ⟨Cr+Cs+Ca,by positivity,?_⟩
    intro c hc hc1 p ht hp
    let R := fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries (m+1) r l c q.1.1 q.1.2 q.2
    let S := fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m (r+1) l c q.1.1 q.1.2 q.2
    let A := fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r (l+1) c q.1.1 q.1.2 q.2
    let P1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let P2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let P3 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    have hP1 : ‖P1‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    have hP2 : ‖P2‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (ContinuousLinearMap.norm_snd_le ..) (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    have hP3 : ‖P3‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
    have hR : ContDiffAt ℝ ∞ R p := (greenReflectedMixedJetSeries_joint_contDiffOn (m+1) r l hc hc1).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds ⟨⟨ht,hp⟩,mem_univ _⟩)
    have hS : ContDiffAt ℝ ∞ S p := (greenReflectedMixedJetSeries_joint_contDiffOn m (r+1) l hc hc1).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds ⟨⟨ht,hp⟩,mem_univ _⟩)
    have hA : ContDiffAt ℝ ∞ A p := (greenReflectedMixedJetSeries_joint_contDiffOn m r (l+1) hc hc1).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds ⟨⟨ht,hp⟩,mem_univ _⟩)
    have he : fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c q.1.1 q.1.2 q.2) =ᶠ[𝓝 p]
        (fun q => R q • P1+S q • P2+A q • P3) := by
      filter_upwards [((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds
        (show p ∈ (Ioi (Real.artanh c+1) ×ˢ Ioi (Real.artanh c+1)) ×ˢ (univ : Set ℝ) from ⟨⟨ht,hp⟩,mem_univ _⟩)] with q hq
      exact (greenReflectedMixedJetSeries_joint_hasFDerivAt m r l hc hc1 q hq.1.1 hq.1.2).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ n).eq_of_nhds,
      fun_iteratedFDeriv_add_apply (f := fun q => R q • P1+S q • P2) (g := fun q => A q • P3)
        (((hR.smul contDiffAt_const).add (hS.smul contDiffAt_const)).of_le (by simp))
        ((hA.smul contDiffAt_const).of_le (by simp)),
      fun_iteratedFDeriv_add_apply (f := fun q => R q • P1) (g := fun q => S q • P2)
        ((hR.smul contDiffAt_const).of_le (by simp)) ((hS.smul contDiffAt_const).of_le (by simp))]
    have hsmul {f : ((ℝ × ℝ) × ℝ) → ℝ} (hf : ContDiffAt ℝ ∞ f p)
        (v : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1) :
        ‖iteratedFDeriv ℝ n (fun q => f q • v) p‖ ≤ ‖iteratedFDeriv ℝ n f p‖ := by
      have hh := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).norm_iteratedFDeriv_comp_left hf
        (show (n : ℕ∞ω) ≤ ∞ by simp)
      have hn : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight v‖ ≤ 1 := by
        simpa only [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul] using hv
      exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hn)
    have hR' := hsmul hR P1 hP1
    have hS' := hsmul hS P2 hP2
    have hA' := hsmul hA P3 hP3
    have hn1 := norm_add_le (iteratedFDeriv ℝ n (fun q => R q • P1) p+
      iteratedFDeriv ℝ n (fun q => S q • P2) p) (iteratedFDeriv ℝ n (fun q => A q • P3) p)
    have hn2 := norm_add_le (iteratedFDeriv ℝ n (fun q => R q • P1) p) (iteratedFDeriv ℝ n (fun q => S q • P2) p)
    have h1 := hr c hc hc1 p ht hp
    have h2 := hs c hc hc1 p ht hp
    have h3 := ha c hc hc1 p ht hp
    nlinarith only [hn1,hn2,hR',hS',hA',h1,h2,h3]

/-- ALL joint orders of EVERY original reflected mixed jet retain O(d^40)
after the simultaneous critical-height shift, uniformly on bounded offsets
and the ENTIRE real angular lift. -/
theorem greenReflectedMixedJetSeries_joint_allOrders_critical_bound
    (n m r l : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x xp phi : ℝ, |x| ≤ M → |xp| ≤ M →
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ =>
        greenReflectedMixedJetSeries m r l (realizationCriticalParameter d)
          (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) ((x,xp),phi)‖ ≤ C*d^(40 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedJetSeries_joint_allOrders_far_bound n m r l
  obtain ⟨A,hA,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C*Real.exp (4*M),by positivity,?_⟩
  filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hgeom hdpos hdhalf
  intro x xp phi hx hxp
  have hd0 : 0 < d := hdpos
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have he := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l (realizationCriticalParameter d) q.1.1 q.1.2 q.2)
    n ((realizationCriticalHeight d,realizationCriticalHeight d),0) ((x,xp),phi)
  have hn : ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ =>
      greenReflectedMixedJetSeries m r l (realizationCriticalParameter d)
        (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) ((x,xp),phi)‖ =
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ =>
        greenReflectedMixedJetSeries m r l (realizationCriticalParameter d) q.1.1 q.1.2 q.2)
        ((realizationCriticalHeight d+x,realizationCriticalHeight d+xp),phi)‖ := by
    simpa only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,zero_add] using congrArg norm he
  rw [hn]
  have hh := hbound _ hc.1 hc.2 ((realizationCriticalHeight d+x,realizationCriticalHeight d+xp),phi)
    (hgeom x hx).1 (hgeom xp hxp).1
  have hscale : Real.exp (-2*(realizationCriticalHeight d+x+(realizationCriticalHeight d+xp)-
      2*Real.artanh (realizationCriticalParameter d))) = d^(40 : ℕ)*Real.exp (-2*(x+xp)) := by
    have he : -2*(realizationCriticalHeight d+x+(realizationCriticalHeight d+xp)-
        2*Real.artanh (realizationCriticalParameter d)) =
        -2*(realizationCriticalHeight d+x-Real.artanh (realizationCriticalParameter d))+
        -2*(realizationCriticalHeight d+xp-Real.artanh (realizationCriticalParameter d)) := by ring
    rw [he,Real.exp_add,realizationCriticalHeight_exp_shift hd0 x,realizationCriticalHeight_exp_shift hd0 xp,
      show (40 : ℕ) = 20+20 by norm_num,pow_add,
      show -2*(x+xp) = -2*x+-2*xp by ring,Real.exp_add]
    ring
  change _ ≤ C*Real.exp (-2*(realizationCriticalHeight d+x+(realizationCriticalHeight d+xp)-
    2*Real.artanh (realizationCriticalParameter d))) at hh
  rw [hscale] at hh
  have hexp : Real.exp (-2*(x+xp)) ≤ Real.exp (4*M) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).1,(abs_le.mp hxp).1])
  have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (pow_nonneg hd0.le 40))
  exact hh.trans (by nlinarith only [hm])

/-- EVERY joint jet of the ACTUAL original reflected series has O(d^40)
on arbitrary compact relative-coordinate carriers, with NO off-diagonal restriction. -/
theorem greenReflectedSeries_joint_allOrders_critical_compact_bound (n : ℕ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ =>
        greenReflectedSeries (realizationCriticalParameter d) (realizationCriticalHeight d+q.1.2)
          (realizationCriticalHeight d+q.1.1,q.2)) z‖ ≤ C*d^(40 : ℕ) := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ => max |z.1.1| |z.1.2|) := by fun_prop
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc.continuousOn
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedJetSeries_joint_allOrders_critical_bound n 0 0 0 (le_max_right M 0)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro z hz
  have hb : max |z.1.1| |z.1.2| ≤ max M 0 :=
    (hM (mem_image_of_mem _ hz)).trans (le_max_left M 0)
  have hx : |z.1.1| ≤ max M 0 := (le_max_left _ _).trans hb
  have hxp : |z.1.2| ≤ max M 0 := (le_max_right _ _).trans hb
  simpa only [greenReflectedMixedJetSeries_zero] using hd z.1.1 z.1.2 z.2 hx hxp

end SteklovLean.Realization.Finite


