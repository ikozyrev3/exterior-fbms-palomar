module

public import SteklovLean.Realization.Finite.FullForceJointJets
public import SteklovLean.Realization.Finite.FullHeightJointJets
public import SteklovLean.Realization.Finite.InteriorBoundaryForceWeightedJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual joint derivatives commute with a finite output family. -/
theorem finiteFamily_iteratedFDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type*} [Fintype A] {f : A → E → ℝ} (n : ℕ) (x : E)
    (hf : ∀ a, ContDiffAt ℝ ∞ (f a) x) :
    iteratedFDeriv ℝ n (fun y a => f a y) x =
      ContinuousMultilinearMap.pi (fun a => iteratedFDeriv ℝ n (f a) x) := by
  have hfull : ContDiffAt ℝ ∞ (fun y a => f a y) x := contDiffAt_pi.mpr hf
  apply ContinuousMultilinearMap.ext
  intro v
  funext a
  have he := (ContinuousLinearMap.proj a : (A → ℝ) →L[ℝ] ℝ).iteratedFDeriv_comp_left hfull
    (i := n) (by simp)
  have hh := congrArg (fun M => M v) he
  exact hh.symm

/-- Every coordinate jet bound controls the FULL operator norm into a finite
output family, including empty output types and derivative order zero. -/
theorem finiteFamily_iteratedFDeriv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type*} [Fintype A] {f : A → E → ℝ} (n : ℕ) (x : E)
    (hf : ∀ a, ContDiffAt ℝ ∞ (f a) x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y a => f a y) x‖ ≤ C := by
  rw [finiteFamily_iteratedFDeriv_eq n x hf,ContinuousMultilinearMap.opNorm_pi]
  exact (pi_norm_le_iff_of_nonneg hC).mpr hb

/-- Actual joint operator bounds combine into the product norm without
losing orders or selecting coordinate derivatives in place of Frechet jets. -/
theorem prod_iteratedFDeriv_norm_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : E → G}
    (n : ℕ) (x : E) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    {C : ℝ} (hb : ‖iteratedFDeriv ℝ n f x‖ ≤ C) (hc : ‖iteratedFDeriv ℝ n g x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => (f y,g y)) x‖ ≤ C := by
  rw [iteratedFDeriv_prodMk hf hg (i := n) (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le hb hc

/-- The five COMPLETE original error blocks restricted to the article's
actual independent output indices. This is a smooth-germ assembly of native
errors, not a replacement definition of the moving-domain residual M_d. -/
def doublingCompleteResidualError (gamma b : ℕ) [NeZero gamma] [NeZero b] (d : ℝ)
    (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) : IndependentDoublingResiduals gamma b :=
  ((fun i => doublingCompleteFullHeightError d i.1 y),
    (fun j => doublingCompleteBoundaryHeightError d j.1 y),
    (fun i => doublingCompleteFullForceError true d i.1 y),
    (fun i => doublingCompleteFullForceError false d i.1 y),
    (fun j => doublingCompleteBoundaryForceError d j.1 y))

/-- Exact equality of the assembled five-block error with the ORIGINAL
independent native residual minus its literal limit on the actual carrier. -/
theorem doublingCompleteResidualError_eq_native {gamma b : ℕ} [NeZero gamma] [NeZero b]
    {d : ℝ} (z : AdmissibleCriticalDoublingCoordinates gamma b d)
    (hfar : ∀ i, Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset z.1 i) :
    doublingCompleteResidualError gamma b d z.1 =
      criticalDoublingResidualMap d z-limitingDoublingResidualMap gamma b z.1 := by
  have hd := z.2.1
  have hdom := z.2.2.2
  have hpos := z.2.2.1.1
  have hinj := z.2.2.1.2.2.2.1
  have hbinj := z.2.2.1.2.2.2.2
  have hlim (i : ZMod gamma) (a b' : DecidableEq (ZMod gamma)) :
      @limitingDoublingFullForce (ZMod gamma) (ZMod b) inferInstance a z.1 i =
      @limitingDoublingFullForce (ZMod gamma) (ZMod b) inferInstance b' z.1 i :=
    congrArg (fun dec => @limitingDoublingFullForce (ZMod gamma) (ZMod b) inferInstance dec z.1 i)
      (Subsingleton.elim _ _)
  have hblim (j : ZMod b) (a b' : DecidableEq (ZMod b)) :
      @limitingDoublingBoundaryForce (ZMod gamma) (ZMod b) inferInstance a z.1 j =
      @limitingDoublingBoundaryForce (ZMod gamma) (ZMod b) inferInstance b' z.1 j :=
    congrArg (fun dec => @limitingDoublingBoundaryForce (ZMod gamma) (ZMod b) inferInstance dec z.1 j)
      (Subsingleton.elim _ _)
  apply Prod.ext
  · funext i
    exact doublingCompleteFullHeightError_eq_native hd z.1 hdom hinj i.1
  · apply Prod.ext
    · funext j
      exact (doublingCompleteBoundaryHeightError_eq_native
        (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩) z.1 hdom j.1).symm
    · apply Prod.ext
      · funext i
        have hh := doublingCompleteFullForceError_eq_native true hd z.1 hdom hinj hfar i.1 (hpos.1 i.1)
        rw [hlim i.1 _ (ZMod.decidableEq gamma)] at hh
        exact hh
      · apply Prod.ext
        · funext i
          have hh := doublingCompleteFullForceError_eq_native false hd z.1 hdom hinj hfar i.1 (hpos.1 i.1)
          rw [hlim i.1 _ (ZMod.decidableEq gamma)] at hh
          simpa only [doublingCompleteResidualError,criticalDoublingResidualMap,independentFiniteDoublingResiduals,
            independentFiniteDoublingForces,limitingDoublingResidualMap,Prod.snd_sub,Prod.fst_sub,
            Pi.sub_apply,sub_neg_eq_add,Bool.false_eq_true,ite_false] using hh
        · funext j
          have hh := (doublingCompleteBoundaryForceError_eq_native hd z.1 hdom hbinj
            (fun i => (hfar i).le) j.1).symm
          rw [hblim j.1 _ (ZMod.decidableEq b)] at hh
          exact hh

/-- Actual joint smoothness of the five complete native errors gives joint
smoothness of the ORIGINAL independent error vector, with its true indices. -/
theorem doublingCompleteResidualError_contDiffAt {gamma b : ℕ} [NeZero gamma] [NeZero b]
    (d : ℝ) (x : FiniteDoublingCoordinates (ZMod gamma) (ZMod b))
    (h1 : ∀ i : ZMod gamma, ContDiffAt ℝ ∞ (doublingCompleteFullHeightError d i) x)
    (h2 : ∀ i : ZMod b, ContDiffAt ℝ ∞ (doublingCompleteBoundaryHeightError d i) x)
    (h3 : ∀ i : ZMod gamma, ContDiffAt ℝ ∞ (doublingCompleteFullForceError true d i) x)
    (h4 : ∀ i : ZMod gamma, ContDiffAt ℝ ∞ (doublingCompleteFullForceError false d i) x)
    (h5 : ∀ i : ZMod b, ContDiffAt ℝ ∞ (doublingCompleteBoundaryForceError d i) x)
    : ContDiffAt ℝ ∞ (doublingCompleteResidualError gamma b d) x := by
  have hs1 : ContDiffAt ℝ ∞ (fun y (i : EvenReflectionIndex gamma) => doublingCompleteFullHeightError d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h1 i.1)
  have hs2 : ContDiffAt ℝ ∞ (fun y (i : EvenReflectionIndex b) => doublingCompleteBoundaryHeightError d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h2 i.1)
  have hs3 : ContDiffAt ℝ ∞ (fun y (i : EvenReflectionIndex gamma) => doublingCompleteFullForceError true d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h3 i.1)
  have hs4 : ContDiffAt ℝ ∞ (fun y (i : FreeReflectionIndex gamma) => doublingCompleteFullForceError false d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h4 i.1)
  have hs5 : ContDiffAt ℝ ∞ (fun y (i : FreeReflectionIndex b) => doublingCompleteBoundaryForceError d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h5 i.1)
  exact hs1.prodMk (hs2.prodMk (hs3.prodMk (hs4.prodMk hs5)))

/-- Bounds for EVERY actual component joint jet control the FULL independent
operator norm at the same order. This structural assembly keeps all five
source output blocks, including empty free-index families. -/
theorem doublingCompleteResidualError_iteratedFDeriv_norm_le {gamma b : ℕ} [NeZero gamma] [NeZero b]
    (d : ℝ) (n : ℕ) (x : FiniteDoublingCoordinates (ZMod gamma) (ZMod b))
    (h1 : ∀ i : ZMod gamma, ContDiffAt ℝ ∞ (doublingCompleteFullHeightError d i) x)
    (h2 : ∀ i : ZMod b, ContDiffAt ℝ ∞ (doublingCompleteBoundaryHeightError d i) x)
    (h3 : ∀ i : ZMod gamma, ContDiffAt ℝ ∞ (doublingCompleteFullForceError true d i) x)
    (h4 : ∀ i : ZMod gamma, ContDiffAt ℝ ∞ (doublingCompleteFullForceError false d i) x)
    (h5 : ∀ i : ZMod b, ContDiffAt ℝ ∞ (doublingCompleteBoundaryForceError d i) x)
    {C : ℝ} (hC : 0 ≤ C)
    (b1 : ∀ i : ZMod gamma, ‖iteratedFDeriv ℝ n (doublingCompleteFullHeightError d i) x‖ ≤ C)
    (b2 : ∀ i : ZMod b, ‖iteratedFDeriv ℝ n (doublingCompleteBoundaryHeightError d i) x‖ ≤ C)
    (b3 : ∀ i : ZMod gamma, ‖iteratedFDeriv ℝ n (doublingCompleteFullForceError true d i) x‖ ≤ C)
    (b4 : ∀ i : ZMod gamma, ‖iteratedFDeriv ℝ n (doublingCompleteFullForceError false d i) x‖ ≤ C)
    (b5 : ∀ i : ZMod b, ‖iteratedFDeriv ℝ n (doublingCompleteBoundaryForceError d i) x‖ ≤ C)
    : ‖iteratedFDeriv ℝ n (doublingCompleteResidualError gamma b d) x‖ ≤ C := by
  have hs1 : ContDiffAt ℝ ∞ (fun y (i : EvenReflectionIndex gamma) => doublingCompleteFullHeightError d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h1 i.1)
  have hb1 : ‖iteratedFDeriv ℝ n (fun y (i : EvenReflectionIndex gamma) => doublingCompleteFullHeightError d i.1 y) x‖ ≤ C :=
    finiteFamily_iteratedFDeriv_norm_le (f := fun (i : EvenReflectionIndex gamma) (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) => doublingCompleteFullHeightError d i.1 y) n x (fun i => h1 i.1) hC (fun i => b1 i.1)
  have hs2 : ContDiffAt ℝ ∞ (fun y (i : EvenReflectionIndex b) => doublingCompleteBoundaryHeightError d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h2 i.1)
  have hb2 : ‖iteratedFDeriv ℝ n (fun y (i : EvenReflectionIndex b) => doublingCompleteBoundaryHeightError d i.1 y) x‖ ≤ C :=
    finiteFamily_iteratedFDeriv_norm_le (f := fun (i : EvenReflectionIndex b) (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) => doublingCompleteBoundaryHeightError d i.1 y) n x (fun i => h2 i.1) hC (fun i => b2 i.1)
  have hs3 : ContDiffAt ℝ ∞ (fun y (i : EvenReflectionIndex gamma) => doublingCompleteFullForceError true d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h3 i.1)
  have hb3 : ‖iteratedFDeriv ℝ n (fun y (i : EvenReflectionIndex gamma) => doublingCompleteFullForceError true d i.1 y) x‖ ≤ C :=
    finiteFamily_iteratedFDeriv_norm_le (f := fun (i : EvenReflectionIndex gamma) (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) => doublingCompleteFullForceError true d i.1 y) n x (fun i => h3 i.1) hC (fun i => b3 i.1)
  have hs4 : ContDiffAt ℝ ∞ (fun y (i : FreeReflectionIndex gamma) => doublingCompleteFullForceError false d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h4 i.1)
  have hb4 : ‖iteratedFDeriv ℝ n (fun y (i : FreeReflectionIndex gamma) => doublingCompleteFullForceError false d i.1 y) x‖ ≤ C :=
    finiteFamily_iteratedFDeriv_norm_le (f := fun (i : FreeReflectionIndex gamma) (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) => doublingCompleteFullForceError false d i.1 y) n x (fun i => h4 i.1) hC (fun i => b4 i.1)
  have hs5 : ContDiffAt ℝ ∞ (fun y (i : FreeReflectionIndex b) => doublingCompleteBoundaryForceError d i.1 y) x :=
    contDiffAt_pi.mpr (fun i => h5 i.1)
  have hb5 : ‖iteratedFDeriv ℝ n (fun y (i : FreeReflectionIndex b) => doublingCompleteBoundaryForceError d i.1 y) x‖ ≤ C :=
    finiteFamily_iteratedFDeriv_norm_le (f := fun (i : FreeReflectionIndex b) (y : FiniteDoublingCoordinates (ZMod gamma) (ZMod b)) => doublingCompleteBoundaryForceError d i.1 y) n x (fun i => h5 i.1) hC (fun i => b5 i.1)
  unfold doublingCompleteResidualError
  exact prod_iteratedFDeriv_norm_le n x hs1 (hs2.prodMk (hs3.prodMk (hs4.prodMk hs5))) hb1
    (prod_iteratedFDeriv_norm_le n x hs2 (hs3.prodMk (hs4.prodMk hs5)) hb2
      (prod_iteratedFDeriv_norm_le n x hs3 (hs4.prodMk hs5) hb3
        (prod_iteratedFDeriv_norm_le n x hs4 hs5 hb4 hb5)))

end SteklovLean.Realization.Finite


