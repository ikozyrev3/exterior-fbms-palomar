module

public import SteklovLean.Realization.Finite.BoundaryForceNativeRate
public import SteklovLean.Realization.Finite.GenusZeroParameters

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Evenness of the ORIGINAL parameter-dependent article kernel. -/
theorem boundaryArticleKernel_even (c theta : ℝ) :
    boundaryArticleKernel c (-theta) = boundaryArticleKernel c theta := by
  simp only [boundaryArticleKernel,boundaryShiftKernel_even]

theorem boundaryArticleKernel_deriv_neg (c theta : ℝ) :
    deriv (boundaryArticleKernel c) (-theta) = -deriv (boundaryArticleKernel c) theta := by
  have he : (fun x : ℝ => boundaryArticleKernel c (-x)) = boundaryArticleKernel c :=
    funext (boundaryArticleKernel_even c)
  have hd := deriv_comp_neg (boundaryArticleKernel c) theta
  rw [he] at hd
  linarith

/-- Native angular representative invariance, for the actual kernel derivative. -/
theorem boundaryArticleKernel_deriv_eq_of_coe_eq (c theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    deriv (boundaryArticleKernel c) theta = deriv (boundaryArticleKernel c) psi := by
  have he : (fun x : ℝ => boundaryArticleKernel c (theta+x)) =
      (fun x : ℝ => boundaryArticleKernel c (psi+x)) := by
    funext x
    apply boundaryArticleKernel_eq_of_coe_eq
    simp only [Real.Angle.coe_add,h]
  have hd := congrArg (fun f : ℝ → ℝ => deriv f 0) he
  simpa only [deriv_comp_const_add,add_zero] using hd

/-- Genuine smoothness at EVERY punctured native representative, for all
actual 0<c<1; this excludes using deriv's singular default in equilibrium. -/
theorem boundaryArticleKernel_contDiffAt_native {c theta : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hn : (theta : Real.Angle) ≠ 0) :
    ContDiffAt ℝ ∞ (boundaryArticleKernel c) theta := by
  obtain ⟨r,hr,ha⟩ := angle_exists_positive_representative (theta : Real.Angle) hn
  have hk := boundaryArticleKernel_contDiffAt hc hc1 hr
  have hg : ContDiffAt ℝ ∞ (fun x : ℝ => r+(x-theta)) theta := by fun_prop
  have hk' : ContDiffAt ℝ ∞ (boundaryArticleKernel c) (r+(theta-theta)) := by simpa using hk
  have he : (fun x : ℝ => boundaryArticleKernel c (r+(x-theta))) = boundaryArticleKernel c := by
    funext x
    apply boundaryArticleKernel_eq_of_coe_eq
    rw [Real.Angle.coe_add,Real.Angle.coe_sub,ha]
    abel
  have hh := hk'.comp theta hg
  change ContDiffAt ℝ ∞ (fun x : ℝ => boundaryArticleKernel c (r+(x-theta))) theta at hh
  rw [he] at hh
  exact hh

/-- Cyclic reflection cancels the ACTUAL article-kernel forces at EVERY
polygon vertex, without replacing c by its critical limit. -/
theorem regularPolygon_article_derivative_sum_zero (c : ℝ) (n : ℕ) [NeZero n] (i : ZMod n) :
    (∑ k : ZMod n, if i=k then (0:ℝ) else deriv (boundaryArticleKernel c)
      (regularPolygonPhase n i-regularPolygonPhase n k)) = 0 := by
  classical
  let e : ZMod n ≃ ZMod n := Function.Involutive.toPerm
    (fun k => i+i-k) (by intro k; dsimp; abel)
  let f : ZMod n → ℝ := fun k => if i=k then 0 else deriv (boundaryArticleKernel c)
    (regularPolygonPhase n i-regularPolygonPhase n k)
  have he (k : ZMod n) : i=e k ↔ i=k := by
    change i=i+i-k ↔ i=k
    constructor
    · intro h; linear_combination -h
    · intro h; subst k; abel
  have hf (k : ZMod n) : f (e k) = -f k := by
    by_cases h : i=k
    · simp only [f,ite_eq_left h,ite_eq_left ((he k).mpr h),neg_zero]
    · simp only [f,ite_eq_right h,ite_eq_right ((he k).not.mpr h)]
      exact (boundaryArticleKernel_deriv_eq_of_coe_eq c _ _
        (regularPolygonPhase_mirror_relative n i k)).trans (boundaryArticleKernel_deriv_neg c _)
  have hs := e.sum_comp f
  simp only [hf,Finset.sum_neg_distrib] at hs
  change (∑ k, f k) = 0
  linarith

theorem regularPolygon_article_derivative_sum_erase_zero (c : ℝ) (n : ℕ) [NeZero n] (i : ZMod n) :
    (∑ k ∈ Finset.univ.erase i, deriv (boundaryArticleKernel c)
      (regularPolygonPhase n i-regularPolygonPhase n k)) = 0 := by
  classical
  have h := regularPolygon_article_derivative_sum_zero c n i
  have he : (∑ k ∈ Finset.univ.erase i, if i=k then (0:ℝ) else
      deriv (boundaryArticleKernel c) (regularPolygonPhase n i-regularPolygonPhase n k)) =
      ∑ k : ZMod n, if i=k then (0:ℝ) else
      deriv (boundaryArticleKernel c) (regularPolygonPhase n i-regularPolygonPhase n k) := by
    simpa using Finset.sum_erase_add Finset.univ
      (fun k => if i=k then (0:ℝ) else deriv (boundaryArticleKernel c)
        (regularPolygonPhase n i-regularPolygonPhase n k)) (Finset.mem_univ i)
  rw [← he] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hk))]


/-- Exact native OTHER-source derivative in the ORIGINAL real phase difference. -/
theorem boundaryOtherSource_trace_deriv_real_difference {c : ℝ} (hc : 0<c) (hc1 : c<1)
    (v w : ℝ) (hne : (w : Real.Angle) ≠ (v : Real.Angle)) :
    deriv (fun phi : ℝ => boundaryCylinderPoleFieldExtension c (v : Real.Angle)
      (boundaryCylinderPoint c ((w : Real.Angle)+(phi : Real.Angle)))) 0 =
      deriv (boundaryArticleKernel c) (w-v) := by
  obtain ⟨theta,ht,ha⟩ := angle_exists_positive_representative
    ((w : Real.Angle)-(v : Real.Angle)) (sub_ne_zero.mpr hne)
  have hw : (w : Real.Angle) = (v : Real.Angle)+(theta : Real.Angle) := by rw [ha]; abel
  have hd := boundaryOtherSource_trace_deriv_eq hc hc1 ht
    (v : Real.Angle) (w : Real.Angle) hw
  exact hd.trans (boundaryArticleKernel_deriv_eq_of_coe_eq c theta (w-v) (by
    simpa only [Real.Angle.coe_sub] using ha))

/-- Actual genus-zero native data: NO full poles, b original polygon boundary
poles, unit normalized weights and the literal source digamma background. -/
def genusZeroNativeData (b : ℕ) [NeZero b] (d : ℝ) :
    FiniteDoublingData (realizationCriticalParameter d) (Fin 0) (ZMod b) where
  fullPole := Fin.elim0
  boundaryAngle j := (regularPolygonPhase b j : Real.Angle)
  fullWeight := Fin.elim0
  boundaryWeight _ := 1
  background := genusZeroBackground b d

theorem genusZeroNativeData_boundary_injective (b : ℕ) [NeZero b] (d : ℝ) :
    Function.Injective (genusZeroNativeData b d).boundaryAngle := regularPolygonPhase_injective b

/-- ALL actual normalized boundary forces vanish, with the source odd-part
regular derivative and genuine native fields. No height equation is assumed. -/
theorem genusZeroNativeData_boundary_force_zero (b : ℕ) [NeZero b] {d : ℝ}
    (hd : d ∈ Ioo (0:ℝ) (1/2)) (j : ZMod b) :
    finiteDoublingBoundaryForce d (genusZeroNativeData b d) j = 0 := by
  classical
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  rw [finiteDoublingBoundaryForce_derivative_sum (realizationCriticalParameter_ge_half hd.2.le) hc.2 d
    (genusZeroNativeData b d) (genusZeroNativeData_boundary_injective b d) (fun i => Fin.elim0 i)]
  simp only [genusZeroNativeData,Finset.univ_eq_empty,Finset.sum_empty,add_zero,one_mul,div_one]
  calc
    _ = ∑ k ∈ Finset.univ.erase j, deriv (boundaryArticleKernel (realizationCriticalParameter d))
        (regularPolygonPhase b j-regularPolygonPhase b k) := by
      refine Finset.sum_congr ?_ ?_
      · ext k; simp
      · intro k hk
        exact boundaryOtherSource_trace_deriv_real_difference hc.1 hc.2 _ _
          (fun he => (Finset.ne_of_mem_erase hk) ((regularPolygonPhase_injective b he).symm))
    _ = 0 := regularPolygon_article_derivative_sum_erase_zero _ b j


end SteklovLean.Realization.Finite


