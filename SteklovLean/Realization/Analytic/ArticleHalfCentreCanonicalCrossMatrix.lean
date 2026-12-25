module

public import SteklovLean.Realization.Analytic.ArticleReceivingBudgetMonotone
public import SteklovLean.Realization.Analytic.CanonicalHalfReceivingTrace

@[expose] public section

/-! The article's finite half-centre geometry supplies a genuine matrix of
canonical cross-centre value/conormal traces. Each entry uses the actual
source lift and receiving circle; a finite explicit log-rate constant controls
all off-diagonal entries. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter Topology
open Steklov.Realization.Analytic.Interface
local instance localInstance_cd1fef11_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1000000

structure ArticleHalfCentreCanonicalCrossTraceEntry
    {b : ℕ} {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ : Fin b→ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hR1 : R≤1)
    (F : Fin b→HalfMeanZeroC2Jet α) (M : ℝ) (i j : Fin b) where
  valueJet : HalfIntervalC2Jet α
  conormalJet : HalfIntervalC1Jet α
  value_reading : ∀ x, valueJet.val.1 x=
    filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t (θ i) R
      (halfNeumannC2EvenExtension (F i).val).val
      (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).1
      (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).2
      (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val,θ j)
        (x.val : AddCircle (2*Real.pi)) R)
  conormal_reading : ∀ x, conormalJet.val.1 x=
    filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t.val) (t.val,θ j)
      (x.val : AddCircle (2*Real.pi)) R
      (filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t (θ i) R
        (halfNeumannC2EvenExtension (F i).val).val
        (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).1
        (halfDataCorrectionCLM hd0 hd t (θ i) hcentre hR hR1 hα hα1 hδ hδ1 (F i)).2)
  norm_bound : ‖valueJet‖+‖conormalJet‖≤M*R*(1+|Real.log R|)^2*‖F i‖

def articleHalfCentreCanonicalCrossTraceRateConstant
    {b : ℕ} (α : ℝ≥0) (δ d : ℝ)
    (t : Ici (filledDoublingA d)) (θ : Fin b→ℝ) : ℝ :=
  let k := filledDoublingScale d t.val
  finiteReceivingHalfExplicitLogRateConstant Finset.univ α δ 0 d t.val
    (fun ij : Fin b×Fin b =>
      k*dist (t.val,(θ ij.2 : AddCircle (2*Real.pi)))
        (t.val,(θ ij.1 : AddCircle (2*Real.pi)))/2)
    (fun _ => k/k)

theorem articleHalfCentreCanonicalCrossTraceRateConstant_le_inverse_neck_forty_one
    {b : ℕ} {d δ gap : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hgap : 0 < gap) (A : Fin b → AddCircle (2 * Real.pi))
    (hangles : ∀ i j : Fin b, i ≠ j → gap ≤ dist (A i) (A j))
    (t : Ici (filledDoublingA d)) (ht : t.val = filledDoublingA d)
    (θ : Fin b → ℝ)
    (hθ : ∀ i, (θ i : AddCircle (2 * Real.pi)) = A i) :
    articleHalfCentreCanonicalCrossTraceRateConstant α δ d t θ ≤
      max (articleBoundaryReceivingPolynomialConstant α δ 0)
        (articleBoundaryReceivingPolynomialConstant α δ (gap / 8)) * (1 / |d|) ^ 41 := by
  classical
  let k := filledDoublingScale d t.val
  let q : Fin b × Fin b → ℝ := fun ij =>
    k * dist (t.val, (θ ij.2 : AddCircle (2 * Real.pi)))
      (t.val, (θ ij.1 : AddCircle (2 * Real.pi))) / 2
  let a : Fin b × Fin b → ℝ := fun _ => k / k
  let C : ℝ := max (articleBoundaryReceivingPolynomialConstant α δ 0)
    (articleBoundaryReceivingPolynomialConstant α δ (gap / 8))
  let X : ℝ := 1 / |d|
  have hk : 0 < k := by
    dsimp [k]
    rw [ht]
    exact filledDoublingScale_pos hd0.le hd (by simp)
  have hklo : 1 / 2 ≤ k := by
    dsimp [k]
    rw [ht, filledDoublingScale_at_boundary_height hd0.le hd]
    exact filledDoublingC_lower hd
  have hratio : k / k = 1 := div_self hk.ne'
  have hX : 1 ≤ X := by
    dsimp [X]
    simpa [one_div] using hd0.one_le_inv' hd
  have hpow : 0 ≤ X ^ 41 := pow_nonneg (by positivity : 0 ≤ X) 41
  have hβ : 0 ≤ gap / 8 := by positivity
  have hP0 : 0 ≤ articleBoundaryReceivingPolynomialConstant α δ 0 :=
    articleBoundaryReceivingPolynomialConstant_nonneg hα hα1 hδ hδ1 (by norm_num)
  have hPβ : 0 ≤ articleBoundaryReceivingPolynomialConstant α δ (gap / 8) :=
    articleBoundaryReceivingPolynomialConstant_nonneg hα hα1 hδ hδ1 hβ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCX : 0 ≤ C * X ^ 41 := mul_nonneg hC hpow
  have hfinite :
      finiteReceivingHalfExplicitLogRateConstant Finset.univ α δ 0 d t.val q a ≤ C * X ^ 41 := by
    unfold finiteReceivingHalfExplicitLogRateConstant
    apply (pi_norm_le_iff_of_nonneg hCX).2
    intro ij
    let p : Fin b × Fin b := ij.val
    have hap : a p = 1 := by dsimp [a]; exact hratio
    have hqnonneg : 0 ≤ q p := by
      dsimp [q]
      positivity
    have hanonneg : 0 ≤ a p := by
      dsimp [a]
      positivity
    have hratenonneg := receivingHalfExplicitTraceLogRateConstant_nonneg
      hα hα1 δ 0 d t.val hqnonneg hanonneg
    have hratenonneg' : 0 ≤
        receivingHalfExplicitTraceLogRateConstant α δ 0 d t.val (q p) 1 := by
      simpa [hap] using hratenonneg
    have hrate := articleBoundary_receiving_rate_le_inverse_neck_forty_one
      (δ := δ) (d := d) (b := q p) hα hα1 hδ hδ1 hd0 hd (by simpa [q] using hqnonneg)
    have hqfloor : q p = 0 ∨ gap / 8 ≤ q p := by
      by_cases hij : p.1 = p.2
      · left
        dsimp [q]
        rw [hij, dist_self]
        simp
      · right
        have hneq : p.2 ≠ p.1 := fun h => hij h.symm
        have hangle : gap ≤ dist (θ p.2 : AddCircle (2 * Real.pi))
            (θ p.1 : AddCircle (2 * Real.pi)) := by
          simpa only [hθ p.2, hθ p.1] using hangles p.2 p.1 hneq
        have hprod : gap ≤ dist (t.val, (θ p.2 : AddCircle (2 * Real.pi)))
            (t.val, (θ p.1 : AddCircle (2 * Real.pi))) := by
          rw [Prod.dist_eq]
          exact hangle.trans (le_max_right _ _)
        have hmul := mul_le_mul hklo hprod (by positivity) (by positivity)
        dsimp [q]
        nlinarith [hmul]
    have hrateC : receivingHalfExplicitTraceLogRateConstant α δ 0 d t.val (q p) 1 ≤
        C * X ^ 41 := by
      have hbound : receivingHalfExplicitTraceLogRateConstant α δ 0 d t.val (q p) 1 ≤
          articleBoundaryReceivingPolynomialConstant α δ (q p) * X ^ 41 := by
        simpa [X, ← ht] using hrate
      rcases hqfloor with hzero | hfloor
      ·
        have hboundC : articleBoundaryReceivingPolynomialConstant α δ (q p) * X ^ 41 ≤
            C * X ^ 41 := by
          rw [hzero]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
        simpa [hzero] using hbound.trans hboundC
      · have hmono := articleBoundaryReceivingPolynomialConstant_receiver_antitone
          hα hα1 (δ := δ) hδ hδ1 (b₁ := gap / 8) (b₂ := q p) (by positivity) hfloor
        have hboundC : articleBoundaryReceivingPolynomialConstant α δ (q p) * X ^ 41 ≤
            C * X ^ 41 :=
          mul_le_mul_of_nonneg_right (hmono.trans (le_max_right _ _)) hpow
        exact hbound.trans hboundC
    change |receivingHalfExplicitTraceLogRateConstant α δ 0 d t.val (q p) (k / k)| ≤
      C * X ^ 41
    rw [hratio, abs_of_nonneg hratenonneg']
    exact hrateC
  simpa [articleHalfCentreCanonicalCrossTraceRateConstant, q, a, C, X] using hfinite

theorem exact_doubling_half_centres_canonical_cross_trace_matrix_of_representatives
    {ι : Type*} {b : ℕ} (waistData : ExactDoublingCentreOffsets ι)
    (angles : ExactDoublingHalfCentreAngles b)
    {d δ : ℝ} (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hR : 0<articleDoublingCutRadius waistData d)
    (hsmall : 2*articleDoublingCutRadius waistData d<1)
    (hR1 : articleDoublingCutRadius waistData d≤1)
    (hgeometry : ∀ i j : Fin b, i≠j →
      ∃ θi θj : ℝ,
        (θi : AddCircle (2*Real.pi))=angles.angle d i ∧
        (θj : AddCircle (2*Real.pi))=angles.angle d j ∧
        articleDoublingCutRadius waistData d+
            (filledDoublingScale d (filledDoublingA d)/
              filledDoublingScale d (filledDoublingA d))*
              articleDoublingCutRadius waistData d <
          filledDoublingScale d (filledDoublingA d)*
            dist (filledDoublingA d,(θj : AddCircle (2*Real.pi)))
              (filledDoublingA d,(θi : AddCircle (2*Real.pi))))
    (θ : Fin b→ℝ) (hθ : ∀ i, (θ i : AddCircle (2*Real.pi))=angles.angle d i)
    (F : Fin b→HalfMeanZeroC2Jet α) :
      let t : Ici (filledDoublingA d) := ⟨filledDoublingA d,by simp⟩
      ∃ M : ℝ, M=articleHalfCentreCanonicalCrossTraceRateConstant α δ d t θ ∧
        0≤M ∧ ∀ i j : Fin b, i≠j →
        Nonempty (ArticleHalfCentreCanonicalCrossTraceEntry
          hd0 hd hδ hδ1 hα hα1 t θ rfl hR hR1 F M i j) := by
  have hsep := exact_doubling_half_centres_receiver_gap_for_lifts
    waistData angles hgeometry θ hθ
  have hk : 0<filledDoublingScale d (filledDoublingA d) :=
    filledDoublingScale_pos hd0.le hd (by simp)
  have hratio : filledDoublingScale d (filledDoublingA d)/
      filledDoublingScale d (filledDoublingA d)=1 := div_self hk.ne'
  have hgeom : ∀ i j : Fin b, i≠j →
      2*articleDoublingCutRadius waistData d < filledDoublingScale d (filledDoublingA d)*
        dist (filledDoublingA d,(θ j : AddCircle (2*Real.pi)))
          (filledDoublingA d,(θ i : AddCircle (2*Real.pi))) := by
    intro i j hij
    have h := hsep i j hij
    rw [hratio] at h
    nlinarith
  let t : Ici (filledDoublingA d) := ⟨filledDoublingA d,by simp⟩
  have htrunc : t.val≤filledDoublingT d+0 := by
    change filledDoublingA d≤filledDoublingT d+0
    rw [filledDoublingT]
    have hinv : 1≤1/|d| := hd0.one_le_inv hd
    linarith [hd0.log_nonneg hd]
  dsimp only
  obtain ⟨M,hMspec,hM,hentries⟩ := articleFiniteCanonicalCrossTraceMatrix
    hd0 hd hδ hδ1 hα hα1 t θ rfl hR hsmall hR1 htrunc hgeom F
  refine ⟨M,?_,hM,?_⟩
  · simpa [articleHalfCentreCanonicalCrossTraceRateConstant, t] using hMspec
  · intro i j hij
    obtain ⟨V,N,hV,hN,hbound⟩ := hentries i j hij
    have hentry : ArticleHalfCentreCanonicalCrossTraceEntry
        hd0 hd hδ hδ1 hα hα1 t θ rfl hR hR1 F M i j :=
      ⟨V,N,hV,hN,by simpa only [t] using hbound⟩
    exact ⟨hentry⟩


end Steklov.Realization.Analytic
