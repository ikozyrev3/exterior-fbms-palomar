module

public import SteklovLean.Realization.Finite.BoundaryRegularDiagonalNative
public import SteklovLean.Realization.Finite.GenusZeroForces
public import SteklovLean.Realization.Finite.StackingExponentialExtension

@[expose] public section

noncomputable section
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual other-pole boundary value in arbitrary ORIGINAL native
representatives. The singular diagonal is explicitly excluded. -/
theorem stackingOtherPole_eq_kernel (v w : Real.Angle) (hne : w ≠ v) :
    boundaryCylinderPoleFieldExtension (4/5) v (boundaryCylinderPoint (4/5) w) =
      boundaryArticleKernel (4/5) (Real.Angle.toReal w-Real.Angle.toReal v) := by
  have hn : boundaryCylinderPoint (4/5) w ≠ boundaryCylinderPoint (4/5) v := by
    intro h
    exact hne (congrArg Prod.snd h)
  rw [boundaryCylinderPoleFieldExtension,dite_eq_right hn,
    boundaryCylinderPoleField_eq_shiftKernel (by norm_num) (by norm_num) v _ rfl]
  apply boundaryArticleKernel_eq_of_coe_eq
  simp only [Real.Angle.coe_toReal,Real.Angle.coe_sub,boundaryCylinderPoint]

/-- Joint original field smoothness when BOTH evaluation and source phases
move in arbitrary genuine smooth real charts. Separation is only at p0. -/
theorem stackingOtherPole_joint_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p0 : E) (a b : E → ℝ)
    (ha : ContDiffAt ℝ ∞ a p0) (hb : ContDiffAt ℝ ∞ b p0)
    (hne : (a p0 : Real.Angle) ≠ (b p0 : Real.Angle)) :
    ContDiffAt ℝ ∞ (fun p => boundaryCylinderPoleFieldExtension (4/5) (b p : Real.Angle)
      (boundaryCylinderPoint (4/5) (a p : Real.Angle))) p0 := by
  have hn : ((a p0-b p0 : ℝ) : Real.Angle) ≠ 0 := by
    rw [Real.Angle.coe_sub]
    exact sub_ne_zero.mpr hne
  have hk := boundaryArticleKernel_contDiffAt_native
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) hn
  have hevent := (Real.Angle.continuous_coe.continuousAt.comp
    (ha.continuousAt.sub hb.continuousAt)).eventually_ne hn
  have he : (fun p => boundaryCylinderPoleFieldExtension (4/5) (b p : Real.Angle)
      (boundaryCylinderPoint (4/5) (a p : Real.Angle))) =ᶠ[nhds p0]
      (fun p => boundaryArticleKernel (4/5) (a p-b p)) := by
    filter_upwards [hevent] with p hp
    have hsep : (a p : Real.Angle) ≠ (b p : Real.Angle) := by
      change ((a p-b p : ℝ) : Real.Angle) ≠ 0 at hp
      rw [Real.Angle.coe_sub] at hp
      exact sub_ne_zero.mp hp
    rw [stackingOtherPole_eq_kernel _ _ hsep]
    apply boundaryArticleKernel_eq_of_coe_eq
    simp only [Real.Angle.coe_sub,Real.Angle.coe_toReal]
  have hcomp : ContDiffAt ℝ ∞ (fun p => boundaryArticleKernel (4/5) (a p-b p)) p0 := by
    convert! hk.comp p0 (ha.sub hb) using 1
  exact hcomp.congr_of_eventuallyEq he

/-- Full weighted neighbouring interface is jointly smooth in original
waists and BOTH phase sets. Inactive endpoints require no separation. -/
theorem stackingInterfaceField_joint_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p0 : E) (ell : ℕ) (n : ℕ → ℕ)
    (a b : (i : ℕ) → Fin (n i) → E → ℝ) (w : E → ℝ)
    (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) p0)
    (hb : ∀ i j, ContDiffAt ℝ ∞ (b i j) p0) (hw : ContDiffAt ℝ ∞ w p0)
    (i : ℕ) (hsep : 0 < i ∧ i < ell → ∀ j, (w p0 : Real.Angle) ≠ (a i j p0 : Real.Angle)) :
    ContDiffAt ℝ ∞ (fun p => stackingInterfaceField ell n (fun r k => (a r k p : Real.Angle))
      (fun r k => b r k p) i (boundaryCylinderPoint (4/5) (w p : Real.Angle))) p0 := by
  classical
  unfold stackingInterfaceField
  split_ifs with hi
  · apply ContDiffAt.sum
    intro k hk
    exact (hb i k).mul (stackingOtherPole_joint_contDiffAt p0 w (a i k) hw (ha i k) (hsep hi k))
  · exact contDiffAt_const

/-- The ACTUAL regular kernel value is jointly smooth in every original
phase and waist coordinate, assuming only original same/adjacent separation. -/
theorem stackingHeightKernelValue_joint_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p0 : E) (ell : ℕ) (n : ℕ → ℕ)
    (a b : (i : ℕ) → Fin (n i) → E → ℝ)
    (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) p0) (hb : ∀ i j, ContDiffAt ℝ ∞ (b i j) p0)
    (i : ℕ) (j : Fin (n i))
    (hself : ∀ k, k ≠ j → (a i j p0 : Real.Angle) ≠ (a i k p0 : Real.Angle))
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ k, (a i j p0 : Real.Angle) ≠ (a (i-1) k p0 : Real.Angle))
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ k, (a i j p0 : Real.Angle) ≠ (a (i+1) k p0 : Real.Angle)) :
    ContDiffAt ℝ ∞ (fun p => stackingHeightKernelValue ell n
      (fun r k => (a r k p : Real.Angle)) (fun r k => b r k p) i j) p0 := by
  classical
  dsimp only [stackingHeightKernelValue]
  apply ContDiffAt.sub
  · apply ContDiffAt.add
    · apply ContDiffAt.sum
      intro k hk
      exact (hb i k).mul (stackingOtherPole_joint_contDiffAt p0 (a i j) (a i k)
        (ha i j) (ha i k) (hself k (Finset.mem_erase.mp hk).1))
    · have he : (fun p => b i j p * boundaryCylinderPoleRegularPart (4/5) (a i j p : Real.Angle)
          (boundaryCylinderPoint (4/5) (a i j p : Real.Angle))) =
        (fun p => b i j p * ((4/5:ℝ)/(2*criticality (4/5))+boundaryArticleRegularDiagonal (4/5))) := by
        funext p
        rw [boundaryCylinderPoleRegularPart_self_eq (by norm_num) (by norm_num)]
      rw [he]
      exact (hb i j).mul contDiffAt_const
  · exact ((stackingInterfaceField_joint_contDiffAt p0 ell n a b (a i j) ha hb (ha i j) (i-1) hprev).add
      (stackingInterfaceField_joint_contDiffAt p0 ell n a b (a i j) ha hb (ha i j) (i+1) hnext)).div_const 2

/-- Genuine joint smoothness of the ORIGINAL height continuation in
ratio d=1/s, radial height, EVERY xi and EVERY phase coordinate, in any
actual smooth parameter chart. Geometric separation is imposed only at p0. -/
theorem stackingHeightExtension_joint_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p0 : E) (ell : ℕ) (n : ℕ → ℕ) (rho : ℕ → ℝ)
    (a xi : (i : ℕ) → Fin (n i) → E → ℝ) (d h : E → ℝ)
    (ha : ∀ i j, ContDiffAt ℝ ∞ (a i j) p0) (hxi : ∀ i j, ContDiffAt ℝ ∞ (xi i j) p0)
    (hd : ContDiffAt ℝ ∞ d p0) (hh : ContDiffAt ℝ ∞ h p0)
    (i : ℕ) (j : Fin (n i))
    (hself : ∀ k, k ≠ j → (a i j p0 : Real.Angle) ≠ (a i k p0 : Real.Angle))
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ k, (a i j p0 : Real.Angle) ≠ (a (i-1) k p0 : Real.Angle))
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ k, (a i j p0 : Real.Angle) ≠ (a (i+1) k p0 : Real.Angle)) :
    ContDiffAt ℝ ∞ (fun p => stackingHeightExtension ell n
      (fun r k => (a r k p : Real.Angle)) rho (fun r k => xi r k p) i j (d p) (h p)) p0 := by
  let b (r : ℕ) (k : Fin (n r)) (p : E) := rho r*Real.exp (d p*xi r k p)
  have hb : ∀ r k, ContDiffAt ℝ ∞ (b r k) p0 := by
    intro r k
    exact contDiffAt_const.mul ((hd.mul (hxi r k)).exp)
  have hR := (stackingHeightKernelValue_joint_contDiffAt p0 ell n a b ha hb i j
    hself hprev hnext).div_const (rho i)
  have hpack : ContDiffAt ℝ ∞ (fun p =>
      (d p,h p,xi i j p,stackingHeightKernelValue ell n (fun r k => (a r k p : Real.Angle))
        (fun r k => b r k p) i j/rho i,Real.log (2*(4/5:ℝ)/rho i))) p0 :=
    hd.prodMk (hh.prodMk ((hxi i j).prodMk (hR.prodMk contDiffAt_const)))
  exact stackingHeightScalarExtension_contDiff.contDiffAt.comp p0 hpack

/-- The actual finite ambient coordinates for height matching: d=1/s,
and all interface radial heights, real phases and waist corrections xi.
No smoothness or target solvability datum is stored in this carrier. -/
abbrev StackingFiniteHeightData (n : ℕ → ℕ) (ell : ℕ) :=
  ℝ × ((r : Fin (ell+1)) → ℝ × ((Fin (n r.val) → ℝ) × (Fin (n r.val) → ℝ)))

/-- Real phase coordinates, extended by zero outside the finite source
index range. Inactive endpoint values do not enter active neighbour sums. -/
def stackingHeightChartAngle (n : ℕ → ℕ) (ell r : ℕ) (k : Fin (n r))
    (p : StackingFiniteHeightData n ell) : ℝ :=
  if hr : r<ell+1 then (p.2 ⟨r,hr⟩).2.1 k else 0

def stackingHeightChartXi (n : ℕ → ℕ) (ell r : ℕ) (k : Fin (n r))
    (p : StackingFiniteHeightData n ell) : ℝ :=
  if hr : r<ell+1 then (p.2 ⟨r,hr⟩).2.2 k else 0

/-- Actual original geometric height extension in finite ambient source
coordinates. Gauge and zero-mean restrictions can subsequently be applied
by their actual linear inclusions. -/
def stackingFiniteHeightRow (n : ℕ → ℕ) (ell : ℕ) (rho : ℕ → ℝ)
    (i : Fin (ell+1)) (j : Fin (n i.val)) (p : StackingFiniteHeightData n ell) : ℝ :=
  stackingHeightExtension ell n
    (fun r k => (stackingHeightChartAngle n ell r k p : Real.Angle)) rho
    (fun r k => stackingHeightChartXi n ell r k p) i.val j p.1 (p.2 i).1

/-- All regularity hypotheses of the parameter lemma are DISCHARGED for
actual finite phase/xi/radial coordinate projections. Only native geometric
same/adjacent separation at the base point remains as a hypothesis. -/
theorem stackingFiniteHeightRow_contDiffAt (n : ℕ → ℕ) (ell : ℕ) (rho : ℕ → ℝ)
    (p0 : StackingFiniteHeightData n ell) (i : Fin (ell+1)) (j : Fin (n i.val))
    (hself : ∀ k, k ≠ j → (stackingHeightChartAngle n ell i.val j p0 : Real.Angle) ≠
      (stackingHeightChartAngle n ell i.val k p0 : Real.Angle))
    (hprev : 0 < i.val-1 ∧ i.val-1 < ell → ∀ k,
      (stackingHeightChartAngle n ell i.val j p0 : Real.Angle) ≠
      (stackingHeightChartAngle n ell (i.val-1) k p0 : Real.Angle))
    (hnext : 0 < i.val+1 ∧ i.val+1 < ell → ∀ k,
      (stackingHeightChartAngle n ell i.val j p0 : Real.Angle) ≠
      (stackingHeightChartAngle n ell (i.val+1) k p0 : Real.Angle)) :
    ContDiffAt ℝ ∞ (stackingFiniteHeightRow n ell rho i j) p0 := by
  let P (r : Fin (ell+1)) : StackingFiniteHeightData n ell →L[ℝ]
      (ℝ × ((Fin (n r.val) → ℝ) × (Fin (n r.val) → ℝ))) :=
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd _ _ _)
  have ha : ∀ r k, ContDiffAt ℝ ∞ (stackingHeightChartAngle n ell r k) p0 := by
    intro r k
    unfold stackingHeightChartAngle
    split_ifs with hr
    · let L : StackingFiniteHeightData n ell →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj k).comp
          ((ContinuousLinearMap.fst ℝ (Fin (n r) → ℝ) (Fin (n r) → ℝ)).comp
            ((ContinuousLinearMap.snd ℝ ℝ ((Fin (n r) → ℝ) × (Fin (n r) → ℝ))).comp (P ⟨r,hr⟩)))
      exact L.contDiff.contDiffAt
    · exact contDiffAt_const
  have hx : ∀ r k, ContDiffAt ℝ ∞ (stackingHeightChartXi n ell r k) p0 := by
    intro r k
    unfold stackingHeightChartXi
    split_ifs with hr
    · let L : StackingFiniteHeightData n ell →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj k).comp
          ((ContinuousLinearMap.snd ℝ (Fin (n r) → ℝ) (Fin (n r) → ℝ)).comp
            ((ContinuousLinearMap.snd ℝ ℝ ((Fin (n r) → ℝ) × (Fin (n r) → ℝ))).comp (P ⟨r,hr⟩)))
      exact L.contDiff.contDiffAt
    · exact contDiffAt_const
  have hh : ContDiffAt ℝ ∞ (fun p : StackingFiniteHeightData n ell => (p.2 i).1) p0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ((Fin (n i.val) → ℝ) × (Fin (n i.val) → ℝ))).comp (P i)).contDiff.contDiffAt
  exact stackingHeightExtension_joint_contDiffAt p0 ell n rho
    (stackingHeightChartAngle n ell) (stackingHeightChartXi n ell) Prod.fst
    (fun p => (p.2 i).1) ha hx contDiffAt_fst hh i.val j hself hprev hnext


end SteklovLean.Realization.Finite


