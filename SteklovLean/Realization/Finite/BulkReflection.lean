module

public import SteklovLean.Realization.Finite.BulkInterior
public import SteklovLean.Realization.Finite.ReflectedJointJets
public import SteklovLean.Realization.Finite.ReflectedUnitGapJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
namespace BulkReflection

variable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem greenReflectedMixedJetSeries_joint_hasFDerivAt (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hg : 1 ≤ a+b-2*Real.artanh c) (p : (ℝ × ℝ) × ℝ)
    (ht : a < p.1.1) (hs : b < p.1.2) :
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
  obtain ⟨br,hbr,hbrbound⟩ := greenReflectedMixedTerm_unit_gap_majorant (m+1) r l
  obtain ⟨bs,hbs,hbsbound⟩ := greenReflectedMixedTerm_unit_gap_majorant m (r+1) l
  obtain ⟨ba,hba,hbabound⟩ := greenReflectedMixedTerm_unit_gap_majorant m r (l+1)
  let U := (Ioi a ×ˢ Ioi b) ×ˢ (univ : Set ℝ)
  have hnorm (k : ℕ) (q : (ℝ × ℝ) × ℝ) (hq : q ∈ U) : ‖G k q‖ ≤ br k+bs k+ba k := by
    have hr : ‖R k q‖ ≤ br k := hbrbound c hc hc1 k q.1.1 q.1.2 q.2 (ha.trans hq.1.1.le) (hb.trans hq.1.2.le) (hg.trans (sub_le_sub_right (add_le_add hq.1.1.le hq.1.2.le) _))
    have hs : ‖S k q‖ ≤ bs k := hbsbound c hc hc1 k q.1.1 q.1.2 q.2 (ha.trans hq.1.1.le) (hb.trans hq.1.2.le) (hg.trans (sub_le_sub_right (add_le_add hq.1.1.le hq.1.2.le) _))
    have ha : ‖A k q‖ ≤ ba k := hbabound c hc hc1 k q.1.1 q.1.2 q.2 (ha.trans hq.1.1.le) (hb.trans hq.1.2.le) (hg.trans (sub_le_sub_right (add_le_add hq.1.1.le hq.1.2.le) _))
    exact (threeCoordinateGradient_norm_le (R k q) (S k q) (A k q)).trans
      (by simpa only [Real.norm_eq_abs] using add_le_add (add_le_add hr hs) ha)
  have hp : p ∈ U := ⟨⟨ht,hs⟩,mem_univ _⟩
  have hsum := hasFDerivAt_tsum_of_isPreconnected ((hbr.add hbs).add hba)
    ((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ)
    (((convex_Ioi a).isPreconnected.prod (convex_Ioi b).isPreconnected).prod isPreconnected_univ)
    (fun k q _ => hder k q) hnorm hp
    (Summable.of_norm (greenReflectedMixedTerm_summable_norm_unit_gap m r l hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)) hp
  have hr : Summable (fun k => R k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm_unit_gap (m+1) r l hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)
  have hs' : Summable (fun k => S k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm_unit_gap m (r+1) l hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)
  have ha : Summable (fun k => A k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm_unit_gap m r (l+1) hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)
  dsimp only [G] at hsum
  rw [((hr.smul_const P1).add (hs'.smul_const P2)).tsum_add (ha.smul_const P3),
    (hr.smul_const P1).tsum_add (hs'.smul_const P2),hr.tsum_smul_const,hs'.tsum_smul_const,ha.tsum_smul_const] at hsum
  exact hsum

/-- Actual JOINT C-infinity of EVERY reflected mixed jet, on its original
open gap rectangle and the entire angular lift. -/
theorem greenReflectedMixedJetSeries_joint_contDiffOn (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hg : 1 ≤ a+b-2*Real.artanh c) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c p.1.1 p.1.2 p.2)
      ((Ioi a ×ˢ Ioi b) ×ˢ (univ : Set ℝ)) := by
  let U := (Ioi a ×ˢ Ioi b) ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ
  have hd (m r l : ℕ) (p : (ℝ × ℝ) × ℝ) (hp : p ∈ U) :=
    greenReflectedMixedJetSeries_joint_hasFDerivAt ha hb m r l hc hc1 hg p hp.1.1 hp.1.2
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
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 → 1 ≤ a+b-2*Real.artanh c → ∀ p : (ℝ × ℝ) × ℝ,
      a < p.1.1 → b < p.1.2 →
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ =>
        greenReflectedMixedJetSeries m r l c q.1.1 q.1.2 q.2) p‖ ≤
          C*Real.exp (-2*(p.1.1+p.1.2-2*Real.artanh c)) := by
  induction n generalizing m r l with
  | zero =>
    obtain ⟨C,hC,hbound⟩ := greenReflectedMixedJetSeries_far_bound_unit_gap m r l
    refine ⟨C,hC,?_⟩
    intro c hc hc1 hg p ht hs
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hbound c hc hc1 p.1.1 p.1.2 p.2 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _))
  | succ n ih =>
    obtain ⟨Cr,hCr,hr⟩ := ih (m+1) r l
    obtain ⟨Cs,hCs,hs⟩ := ih m (r+1) l
    obtain ⟨Ca,hCa,hangle⟩ := ih m r (l+1)
    refine ⟨Cr+Cs+Ca,by positivity,?_⟩
    intro c hc hc1 hg p ht hp
    let R := fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries (m+1) r l c q.1.1 q.1.2 q.2
    let S := fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m (r+1) l c q.1.1 q.1.2 q.2
    let A := fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r (l+1) c q.1.1 q.1.2 q.2
    let P1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let P2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let P3 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    have hP1 : ‖P1‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simp)
    have hP2 : ‖P2‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simp)
    have hP3 : ‖P3‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
    have hR : ContDiffAt ℝ ∞ R p := (greenReflectedMixedJetSeries_joint_contDiffOn ha hb (m+1) r l hc hc1 hg).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds ⟨⟨ht,hp⟩,mem_univ _⟩)
    have hS : ContDiffAt ℝ ∞ S p := (greenReflectedMixedJetSeries_joint_contDiffOn ha hb m (r+1) l hc hc1 hg).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds ⟨⟨ht,hp⟩,mem_univ _⟩)
    have hA : ContDiffAt ℝ ∞ A p := (greenReflectedMixedJetSeries_joint_contDiffOn ha hb m r (l+1) hc hc1 hg).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds ⟨⟨ht,hp⟩,mem_univ _⟩)
    have he : fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c q.1.1 q.1.2 q.2) =ᶠ[𝓝 p]
        (fun q => R q • P1+S q • P2+A q • P3) := by
      filter_upwards [((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds
        (show p ∈ (Ioi a ×ˢ Ioi b) ×ˢ (univ : Set ℝ) from ⟨⟨ht,hp⟩,mem_univ _⟩)] with q hq
      exact (greenReflectedMixedJetSeries_joint_hasFDerivAt ha hb m r l hc hc1 hg q hq.1.1 hq.1.2).fderiv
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
    have h1 := hr c hc hc1 hg p ht hp
    have h2 := hs c hc hc1 hg p ht hp
    have h3 := hangle c hc hc1 hg p ht hp
    nlinarith only [hn1,hn2,hR',hS',hA',h1,h2,h3]

end BulkReflection
namespace BulkInterior

def extensionField (c s : ℝ) (z : ℝ × ℝ) : ℝ :=
  field c s z - 2 * greenReflectedSeries c s z

theorem extension_eq {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (base : AddCircle (2 * Real.pi)) (ht : Real.artanh c ≤ t) (hs : t < s) (φ : ℝ) :
    extensionField c s (t,φ) = interiorCylinderTwoPointPullback c base t s φ := by
  have hn : Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ) := by
    intro he
    have := congrArg norm he
    simp [Complex.norm_exp] at this
    linarith
  have he := interiorCylinderTwoPointPullback_sub_target_eq_error hc hc1 base ht (ht.trans_lt hs) hn
  unfold interiorTwoPointError at he
  simp only [extensionField, field]
  linarith

theorem field_smooth {A c t s : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ha : |c⁻¹ - Real.artanh c| ≤ A) (ht : 0 ≤ t) (hs : t+1 ≤ s) (φ : ℝ) :
    ContDiffAt ℝ ∞ (field c s) (t,φ) := by
  let p := params c t s φ
  have he : (fun z => (p,z-(t,φ))) (t,φ) = (p,0) := by simp
  have h := smooth (mem ha ht hs φ)
  change ContDiffAt ℝ ∞ profile (p,0) at h
  rw [← he] at h
  apply (h.comp (t,φ) (f := fun z => (p,z-(t,φ))) (by fun_prop)).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually
    (gt_mem_nhds (show (t,φ).1 < s by dsimp; linarith))] with z hz
  change field c s z = profile (params c t s φ,z.1-t,z.2-φ)
  simpa using (profile_eq hc hc1 hd t s φ (z.1-t) (z.2-φ) (by linarith)).symm

def insertHeight : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem full_bound (A b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℝ}, 0 < c → c < 1 → criticality c ≠ 0 →
      |c⁻¹ - Real.artanh c| ≤ A → 1 ≤ b-2*Real.artanh c →
      ∀ t s φ : ℝ, 0 < t → b < s → t+1 ≤ s →
      ContDiffAt ℝ ∞ (extensionField c s) (t,φ) ∧
      ‖iteratedFDeriv ℝ n (extensionField c s) (t,φ)‖ ≤ B := by
  obtain ⟨C,hC,hbound⟩ := BulkReflection.greenReflectedMixedJetSeries_joint_allOrders_far_bound
    (le_refl 0) hb n 0 0 0
  obtain ⟨D,hD,hfield⟩ := bound A n
  refine ⟨D+2*(C*‖insertHeight‖^n), by positivity, ?_⟩
  intro c hc hc1 hd ha hg t s φ ht hs hts
  have hg' : 1 ≤ 0+b-2*Real.artanh c := by simpa
  let f := fun q : (ℝ × ℝ) × ℝ => greenReflectedSeries c q.1.2 (q.1.1,q.2)
  have hf : ContDiffAt ℝ ∞ f ((t,s),φ) := by
    have hh := (BulkReflection.greenReflectedMixedJetSeries_joint_contDiffOn
      (le_refl 0) hb 0 0 0 hc hc1 hg').contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds (x := ((t,s),φ)) ⟨⟨ht,hs⟩,mem_univ φ⟩)
    simpa only [greenReflectedMixedJetSeries_zero] using hh
  have hnorm : ‖iteratedFDeriv ℝ n f ((t,s),φ)‖ ≤ C := by
    have hh := hbound c hc hc1 hg' ((t,s),φ) ht hs
    simp only [greenReflectedMixedJetSeries_zero] at hh
    exact hh.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by linarith)))
  let a : (ℝ × ℝ) × ℝ := ((0,s),0)
  have he (z : ℝ × ℝ) : a + insertHeight z = ((z.1,s),z.2) := by simp [a,insertHeight]
  have hf' : ContDiffAt ℝ ∞ f (a+insertHeight (t,φ)) := by rw [he]; exact hf
  have hR : ContDiffAt ℝ ∞ (greenReflectedSeries c s) (t,φ) := by
    have hh := hf'.comp (t,φ) (f := fun z => a+insertHeight z) (by fun_prop)
    simpa only [Function.comp_def,he,f,Prod.mk.eta] using hh
  have hN := field_smooth hc hc1 hd ha ht.le hts φ
  refine ⟨hN.sub (contDiffAt_const.mul hR), ?_⟩
  have hh := affineLinearPullback_iteratedFDeriv_norm_bound_at insertHeight a n (t,φ) hf'
  simp only [he,f,Prod.mk.eta] at hh
  change ‖iteratedFDeriv ℝ n (fun z => field c s z - (2:ℝ) • greenReflectedSeries c s z) (t,φ)‖ ≤ _
  rw [fun_iteratedFDeriv_sub_apply (f := field c s) (g := fun z => (2:ℝ) • greenReflectedSeries c s z)
    (hN.of_le (by simp)) ((contDiffAt_const.mul hR).of_le (by simp))]
  apply (norm_sub_le _ _).trans
  rw [iteratedFDeriv_const_smul_apply' (hR.of_le (by simp)),norm_smul,show ‖(2 : ℝ)‖ = 2 by norm_num]
  exact add_le_add (hfield hc hc1 hd ha t s φ ht.le hts)
    (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hnorm (by positivity))) (by norm_num))

/-- The lower strip includes the boundary. At its edge the derivatives
are those of the smooth extension agreeing with the native field inside. -/
theorem critical_bound (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ s : ℝ, realizationCriticalHeight d - 1 ≤ s →
      ∀ t φ : ℝ, Real.artanh (realizationCriticalParameter d) ≤ t →
        t ≤ realizationCriticalHeight d - 3 →
        let c := realizationCriticalParameter d
        (∀ base, extensionField c s (t,φ) = interiorCylinderTwoPointPullback c base t s φ) ∧
        ContDiffAt ℝ ∞ (extensionField c s) (t,φ) ∧
        ‖iteratedFDeriv ℝ n (extensionField c s) (t,φ)‖ ≤ B := by
  obtain ⟨C,hC,hbound⟩ := criticalPhysicalLogConstants_eventually_bound
  obtain ⟨B,hB,hfull⟩ := full_bound (2+C) (1+2*C) (by positivity) n
  obtain ⟨_,_,hfar⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound,hfar (2+2*C) (by positivity), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hbd hh hd hd'
  intro s hs t φ ht ht'
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hp := Real.artanh_pos hc
  have ha : |Real.artanh (realizationCriticalParameter d)| ≤ C :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hbd
  have hi : (realizationCriticalParameter d)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hc.1]
    linarith [realizationCriticalParameter_ge_half hd'.le]
  have hh' := (hh (-(2+2*C)) (by rw [abs_neg,abs_of_pos (by positivity)])).1
  refine ⟨fun base => extension_eq hc.1 hc.2 base ht (by linarith) φ,
    hfull hc.1 hc.2 ?_ ?_ ?_ t s φ (hp.trans_le ht) (by linarith) (by linarith)⟩
  · rw [realizationCriticalParameter_criticality (by linarith)]
    exact hd.ne'
  · exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_pos (inv_pos.mpr hc.1)]; exact hi) ha)
  · linarith [le_abs_self (Real.artanh (realizationCriticalParameter d))]


