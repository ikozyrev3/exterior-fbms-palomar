module

public import SteklovLean.Realization.Finite.StackingNormalizedHeightCoordinates
public import SteklovLean.Realization.Finite.StackingPrescribedPhase

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Literal real local chart of the ORIGINAL native phase centre. -/
def stackingForceChartAngle (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) (p : StackingNormalizedHeightInput n m) : ℝ :=
  Real.Angle.toReal (v i.val j)+p.2.1.val i j

/-- The original exponential waist factor exp(xi/s), with d=1/s. -/
def stackingForceWaistFactor (n : ℕ → ℕ) (m : ℕ)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) (p : StackingNormalizedHeightInput n m) : ℝ :=
  Real.exp (p.1*(p.2.2 i).2.val j)

/-- Literal weighted original-kernel interaction, retaining the SOURCE
centre's exponential waist factor, not the observation centre's factor. -/
def stackingWeightedCrossForce (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : StackingNormalizedHeightInput n m) (i r : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  ∑ k, stackingForceWaistFactor n m r k p * deriv (boundaryArticleKernel (4/5))
    (stackingForceChartAngle n m v i j p-stackingForceChartAngle n m v r k p)

/-- No next-interface contribution after the last actual source interface. -/
def stackingWeightedNextForce (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : StackingNormalizedHeightInput n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  if h : i.val+1 < m+1 then stackingWeightedCrossForce n m v p i ⟨i.val+1,h⟩ j else 0

/-- Actual source normalized weighted force numerator, with exact q,
-1/2, -q/2 and -q^2/2 factors and finite endpoints retained. -/
def stackingWeightedForceAmbient (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (p : StackingNormalizedHeightInput n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  if hi : i=0 then stackingWeightedCrossForce n m v p i i j-
      (q/2)*stackingWeightedNextForce n m v p i j
  else q*stackingWeightedCrossForce n m v p i i j-
    (1/2:ℝ)*stackingWeightedCrossForce n m v p i ⟨i.val-1,by omega⟩ j-
      (q^2/2)*stackingWeightedNextForce n m v p i j

/-- Original finite-s force block on the SAME exact normalized variables
as the geometric height block. Exactly the fixed phase equation is omitted. -/
def stackingWeightedForceRows (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (p : StackingNormalizedHeightInput n m) : StackingFinitePhases n m :=
  stackingFiniteGaugeProjection n m (stackingWeightedForceAmbient n m v q p)

/-- Original oddness gives zero diagonal derivative. No smooth derivative
at the singular argument is assumed or used. -/
theorem stackingKernel_deriv_zero : deriv (boundaryArticleKernel (4/5)) 0=0 := by
  have hh := boundaryArticleKernel_deriv_neg (4/5) 0
  simp only [neg_zero] at hh
  linarith


/-- Exact agreement with the ESTABLISHED ratio-force map at d=0 for ALL
normalized height/xi data, with original first-polygon consistency explicit. -/
theorem stackingWeightedForceRows_zero_parameter (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hv : v 0=stackingFirstPolygon (n 0+1)) (q : ℝ)
    (x : StackingFinitePhases n m) (y : StackingHeightVariables n m) :
    stackingWeightedForceRows n m v q (0,(x,y)) = stackingFiniteRatioForce n m v (q,x) := by
  classical
  apply Subtype.ext
  funext i j
  change (if i=0 ∧ j=0 then 0 else stackingWeightedForceAmbient n m v q (0,(x,y)) i j) =
    (if i=0 ∧ j=0 then 0 else stackingFiniteRatioAmbientForce n m v (q,x.val) i j)
  by_cases hij : i=0 ∧ j=0
  · simp only [ite_eq_left hij]
  · simp only [ite_eq_right hij]
    by_cases hi : i=0
    · subst i
      have hj : j ≠ 0 := by intro h; exact hij ⟨rfl,h⟩
      by_cases hn : 0 < m <;>
        simp [stackingWeightedForceAmbient,stackingWeightedCrossForce,stackingWeightedNextForce,
        stackingForceWaistFactor,stackingForceChartAngle,stackingFiniteRatioAmbientForce,
        stackingFiniteAmbientForce,stackingFiniteRatioCorrection,stackingFiniteNextInteraction,hj,hv,hn] <;> ring
    · by_cases hn : i.val < m <;>
        simp [stackingWeightedForceAmbient,stackingWeightedCrossForce,stackingWeightedNextForce,
        stackingForceWaistFactor,stackingForceChartAngle,stackingFiniteRatioAmbientForce,
        stackingFiniteAmbientForce,stackingFiniteRatioCorrection,stackingFiniteNextInteraction,
        stackingFiniteSelfInteraction,stackingNextJointForce,hi,hn] <;> ring

/-- Exact ORIGINAL prescribed-force RHS at finite s: the observation
waist factor exp(d*xi_e), with normalization 1 on first interface and q
on later interfaces. The omitted force remains absent from input data. -/
def stackingWeightedPrescribedForcing (n : ℕ → ℕ) (m : ℕ) (q : ℝ)
    (f : StackingFinitePhases n m) (p : StackingNormalizedHeightInput n m) : StackingFinitePhases n m :=
  stackingFiniteGaugeProjection n m (fun i j =>
    (if i=0 then (1:ℝ) else q)*stackingForceWaistFactor n m i j p*f.val i j)

theorem stackingWeightedPrescribedForcing_zero_parameter (n : ℕ → ℕ) (m : ℕ) (q : ℝ)
    (f x : StackingFinitePhases n m) (y : StackingHeightVariables n m) :
    stackingWeightedPrescribedForcing n m q f (0,(x,y)) = stackingFiniteScaledForcing n m (q,f) := by
  apply Subtype.ext
  funext i j
  change (if i=0 ∧ j=0 then 0 else
    (if i=0 then (1:ℝ) else q)*stackingForceWaistFactor n m i j (0,(x,y))*f.val i j) = _
  rw [stackingFiniteScaledForcing_apply]
  have hf : f.val 0 0=0 := f.property
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      simp [stackingForceWaistFactor,hf]
    · simp [stackingForceWaistFactor,hj]
  · simp [stackingForceWaistFactor,hi]

/-- Full ORIGINAL matching residual on the exact source unknowns, with
ONE fixed source ratio q and rho_r=q^(r-1). The physical interpretation
requires q>0; no independent inconsistent height scale is substituted. -/
def stackingFullMatchingMap (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (f : StackingFinitePhases n m)
    (p : StackingNormalizedHeightInput n m) :
    StackingFinitePhases n m × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) :=
  (stackingWeightedForceRows n m v q p-stackingWeightedPrescribedForcing n m q f p,
    stackingNormalizedHeightRows n m v (fun r => q^(r-1)) p)

/-- Exact limiting force block of the FULL map is independent of ALL
radial/zero-mean xi variables, not just its derivative at one point. -/
theorem stackingFullMatchingMap_force_zero_parameter (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hv : v 0=stackingFirstPolygon (n 0+1)) (q : ℝ)
    (f x : StackingFinitePhases n m) (y : StackingHeightVariables n m) :
    (stackingFullMatchingMap n m v q f (0,(x,y))).1 =
      stackingFiniteRatioForce n m v (q,x)-stackingFiniteScaledForcing n m (q,f) := by
  exact congrArg₂ (fun a b : StackingFinitePhases n m => a-b)
    (stackingWeightedForceRows_zero_parameter n m v hv q x y)
    (stackingWeightedPrescribedForcing_zero_parameter n m q f x y)

@[fun_prop] theorem stackingForceChartAngle_contDiff (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    ContDiff ℝ ∞ (stackingForceChartAngle n m v i j) := by
  let X : StackingNormalizedHeightInput n m →L[ℝ] StackingFinitePhases n m :=
    (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  let L : StackingNormalizedHeightInput n m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
      ((StackingFinitePhases n m).subtypeL.comp X))
  exact contDiff_const.add L.contDiff

@[fun_prop] theorem stackingForceWaistFactor_contDiff (n : ℕ → ℕ) (m : ℕ)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    ContDiff ℝ ∞ (stackingForceWaistFactor n m i j) := by
  let Y : StackingNormalizedHeightInput n m →L[ℝ] StackingHeightVariables n m :=
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  let P : StackingNormalizedHeightInput n m →L[ℝ] (ℝ × StackingZeroMean (Fin (n i.val+1))) :=
    (ContinuousLinearMap.proj i).comp Y
  let L : StackingNormalizedHeightInput n m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((StackingZeroMean (Fin (n i.val+1))).subtypeL.comp
      ((ContinuousLinearMap.snd _ _ _).comp P))
  exact (contDiff_fst.mul L.contDiff).exp

/-- Actual weighted interaction term is smooth away from its native pole. -/
theorem stackingWeightedForceTerm_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p0 : StackingNormalizedHeightInput n m)
    (i r : Fin (m+1)) (j : Fin (n i.val+1)) (k : Fin (n r.val+1))
    (hsep : stackingShiftedPhase n m v p0.2.1 i j ≠ stackingShiftedPhase n m v p0.2.1 r k) :
    ContDiffAt ℝ ∞ (fun p => stackingForceWaistFactor n m r k p * deriv (boundaryArticleKernel (4/5))
      (stackingForceChartAngle n m v i j p-stackingForceChartAngle n m v r k p)) p0 := by
  have hn : ((stackingForceChartAngle n m v i j p0-stackingForceChartAngle n m v r k p0 : ℝ) : Real.Angle) ≠ 0 := by
    rw [Real.Angle.coe_sub]
    apply sub_ne_zero.mpr
    simpa only [stackingForceChartAngle,Real.Angle.coe_add,Real.Angle.coe_toReal,stackingShiftedPhase] using hsep
  have hs := (boundaryArticleKernel_contDiffAt_native
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) hn).derivWithin (m := ∞) (by simp)
  have hin := ((stackingForceChartAngle_contDiff n m v i j).contDiffAt (x := p0)).sub
    ((stackingForceChartAngle_contDiff n m v r k).contDiffAt (x := p0))
  have hk : ContDiffAt ℝ ∞ (fun p => deriv (boundaryArticleKernel (4/5))
      (stackingForceChartAngle n m v i j p-stackingForceChartAngle n m v r k p)) p0 := by
    convert! hs.comp p0 hin using 1
  exact (stackingForceWaistFactor_contDiff n m r k).contDiffAt.mul hk

theorem stackingWeightedCrossForce_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p0 : StackingNormalizedHeightInput n m)
    (i r : Fin (m+1)) (j : Fin (n i.val+1))
    (hsep : ∀ k, stackingShiftedPhase n m v p0.2.1 i j ≠ stackingShiftedPhase n m v p0.2.1 r k) :
    ContDiffAt ℝ ∞ (fun p => stackingWeightedCrossForce n m v p i r j) p0 := by
  unfold stackingWeightedCrossForce
  apply ContDiffAt.sum
  intro k hk
  exact stackingWeightedForceTerm_contDiffAt n m v p0 i r j k (hsep k)

theorem stackingWeightedSelfForce_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p0 : StackingNormalizedHeightInput n m)
    (i : Fin (m+1)) (j : Fin (n i.val+1))
    (hsep : ∀ k, k ≠ j → stackingShiftedPhase n m v p0.2.1 i j ≠ stackingShiftedPhase n m v p0.2.1 i k) :
    ContDiffAt ℝ ∞ (fun p => stackingWeightedCrossForce n m v p i i j) p0 := by
  classical
  unfold stackingWeightedCrossForce
  apply ContDiffAt.sum
  intro k hk
  by_cases hkj : k=j
  · subst k
    simpa only [sub_self,stackingKernel_deriv_zero,mul_zero] using
      (contDiffAt_const (𝕜 := ℝ) (n := ∞) (c := (0:ℝ)) (x := p0))
  · exact stackingWeightedForceTerm_contDiffAt n m v p0 i i j k (hsep k hkj)

theorem stackingWeightedNextForce_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p0 : StackingNormalizedHeightInput n m)
    (i : Fin (m+1)) (j : Fin (n i.val+1))
    (hadj : ∀ (r : Fin m) (a : Fin (n (r.val+1)+1)) (b : Fin (n r.val+1)),
      stackingShiftedPhase n m v p0.2.1 ⟨r.val+1,by omega⟩ a ≠
        stackingShiftedPhase n m v p0.2.1 ⟨r.val,by omega⟩ b) :
    ContDiffAt ℝ ∞ (fun p => stackingWeightedNextForce n m v p i j) p0 := by
  unfold stackingWeightedNextForce
  split_ifs with h
  · apply stackingWeightedCrossForce_contDiffAt
    intro k
    exact Ne.symm (hadj ⟨i.val,by omega⟩ k j)
  · exact contDiffAt_const

theorem stackingWeightedForceAmbient_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (p0 : StackingNormalizedHeightInput n m)
    (hself : ∀ i : Fin (m+1), Function.Injective (stackingShiftedPhase n m v p0.2.1 i))
    (hadj : ∀ (r : Fin m) (a : Fin (n (r.val+1)+1)) (b : Fin (n r.val+1)),
      stackingShiftedPhase n m v p0.2.1 ⟨r.val+1,by omega⟩ a ≠
        stackingShiftedPhase n m v p0.2.1 ⟨r.val,by omega⟩ b) :
    ContDiffAt ℝ ∞ (stackingWeightedForceAmbient n m v q) p0 := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hs := stackingWeightedSelfForce_contDiffAt n m v p0 i j
    (fun k hkj he => hkj ((hself i) he.symm))
  have hn := stackingWeightedNextForce_contDiffAt n m v p0 i j hadj
  unfold stackingWeightedForceAmbient
  split_ifs with hi
  · exact hs.sub (contDiffAt_const.mul hn)
  · have hp : ContDiffAt ℝ ∞ (fun p => stackingWeightedCrossForce n m v p i ⟨i.val-1,by omega⟩ j) p0 := by
      apply stackingWeightedCrossForce_contDiffAt
      intro k
      obtain ⟨r,rfl⟩ := Fin.eq_succ_of_ne_zero hi
      exact hadj r j k
    exact ((contDiffAt_const.mul hs).sub (contDiffAt_const.mul hp)).sub (contDiffAt_const.mul hn)

theorem stackingWeightedForceRows_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ) (p0 : StackingNormalizedHeightInput n m)
    (hself : ∀ i : Fin (m+1), Function.Injective (stackingShiftedPhase n m v p0.2.1 i))
    (hadj : ∀ (r : Fin m) (a : Fin (n (r.val+1)+1)) (b : Fin (n r.val+1)),
      stackingShiftedPhase n m v p0.2.1 ⟨r.val+1,by omega⟩ a ≠
        stackingShiftedPhase n m v p0.2.1 ⟨r.val,by omega⟩ b) :
    ContDiffAt ℝ ∞ (stackingWeightedForceRows n m v q) p0 :=
  (stackingFiniteGaugeProjection n m).toContinuousLinearMap.contDiff.contDiffAt.comp p0
    (stackingWeightedForceAmbient_contDiffAt n m v q p0 hself hadj)


/-- Genuine JOINT smoothness in the prescribed ORIGINAL force data and
all finite-s source unknowns, including the observation waist factors. -/
theorem stackingWeightedPrescribedForcing_joint_contDiff (n : ℕ → ℕ) (m : ℕ) (q : ℝ) :
    ContDiff ℝ ∞ (fun t : StackingFinitePhases n m × StackingNormalizedHeightInput n m =>
      stackingWeightedPrescribedForcing n m q t.1 t.2) := by
  let F : (StackingFinitePhases n m × StackingNormalizedHeightInput n m) →L[ℝ]
      ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) :=
    (StackingFinitePhases n m).subtypeL.comp (ContinuousLinearMap.fst _ _ _)
  have hs : ContDiff ℝ ∞ (fun t : StackingFinitePhases n m × StackingNormalizedHeightInput n m =>
      fun i j => (if i=0 then (1:ℝ) else q)*stackingForceWaistFactor n m i j t.2*t.1.val i j) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    let L : (StackingFinitePhases n m × StackingNormalizedHeightInput n m) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp F)
    exact (contDiff_const.mul ((stackingForceWaistFactor_contDiff n m i j).comp contDiff_snd)).mul L.contDiff
  exact (stackingFiniteGaugeProjection n m).toContinuousLinearMap.contDiff.comp hs

/-- The full assembled kernel-coordinate matching residual is jointly
C-infinity in ALL unknowns, d=1/s and ORIGINAL force parameters, for fixed
q and physical rho_r=q^(r-1), under only native same/adjacent separation. -/
theorem stackingFullMatchingMap_joint_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
    (t0 : StackingFinitePhases n m × StackingNormalizedHeightInput n m)
    (delta : ℝ) (hdelta : 0 < delta)
    (hsep : stackingPhaseMetricSeparated n m v t0.2.2.1 delta) :
    ContDiffAt ℝ ∞ (fun t : StackingFinitePhases n m × StackingNormalizedHeightInput n m =>
      stackingFullMatchingMap n m v q t.1 t.2) t0 := by
  have hself : ∀ i : Fin (m+1), Function.Injective (stackingShiftedPhase n m v t0.2.2.1 i) := by
    intro i j k he
    by_contra hjk
    have hh := hsep.1 i j k hjk
    rw [he,dist_self] at hh
    exact (not_lt_of_ge hdelta.le) hh
  have hadj : ∀ (r : Fin m) (a : Fin (n (r.val+1)+1)) (b : Fin (n r.val+1)),
      stackingShiftedPhase n m v t0.2.2.1 ⟨r.val+1,by omega⟩ a ≠
        stackingShiftedPhase n m v t0.2.2.1 ⟨r.val,by omega⟩ b := by
    intro r a b he
    have hh := hsep.2 r a b
    rw [he,dist_self] at hh
    exact (not_lt_of_ge hdelta.le) hh
  have hL := (stackingWeightedForceRows_contDiffAt n m v q t0.2 hself hadj).comp t0 contDiffAt_snd
  have hH := (stackingNormalizedHeightRows_contDiffAt_of_metricSeparated n m v
    (fun r => q^(r-1)) t0.2 delta hdelta hsep).comp t0 contDiffAt_snd
  exact (hL.sub (stackingWeightedPrescribedForcing_joint_contDiff n m q).contDiffAt).prodMk hH

end SteklovLean.Realization.Finite


