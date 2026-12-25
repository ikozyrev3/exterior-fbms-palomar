module

public import SteklovLean.Realization.Finite.StackingHeightJointSmoothness
public import SteklovLean.Realization.Finite.StackingPhaseSeparation

@[expose] public section

noncomputable section
open scoped ContDiff BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Exact normalized height/waist variables on ALL active source interfaces. -/
abbrev StackingHeightVariables (n : ℕ → ℕ) (m : ℕ) :=
  (i : Fin (m+1)) → ℝ × StackingZeroMean (Fin (n i.val+1))

/-- Exact source unknowns: d=1/s, gauge-fixed phases and independently
zero-mean waist corrections with one radial height per interface. -/
abbrev StackingNormalizedHeightInput (n : ℕ → ℕ) (m : ℕ) :=
  ℝ × (StackingFinitePhases n m × StackingHeightVariables n m)

/-- Explicit zero-based to source one-based interface count adapter. -/
abbrev stackingHeightSourceCount (n : ℕ → ℕ) (r : ℕ) : ℕ := n (r-1)+1

/-- Actual affine embedding into the proved finite ambient height chart.
Active source indices are 1,...,m+1; endpoint rows are zero and carry no
unknowns. Original native base phases are lifted only by their toReal. -/
def stackingNormalizedHeightEmbedding (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : StackingNormalizedHeightInput n m) :
    StackingFiniteHeightData (stackingHeightSourceCount n) (m+2) :=
  (p.1,fun r => if hr : 0 < r.val ∧ r.val < m+2 then
    let i : Fin (m+1) := ⟨r.val-1,by omega⟩
    ((p.2.2 i).1,((fun k => Real.Angle.toReal (v (r.val-1) k)+p.2.1.val i k),(p.2.2 i).2.val))
    else 0)

/-- The embedding is genuinely smooth by the original linear coordinate
projections, not by assuming source-map regularity. -/
theorem stackingNormalizedHeightEmbedding_contDiff (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) :
    ContDiff ℝ ∞ (stackingNormalizedHeightEmbedding n m v) := by
  let X : StackingNormalizedHeightInput n m →L[ℝ] StackingFinitePhases n m :=
    (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  let Y : StackingNormalizedHeightInput n m →L[ℝ] StackingHeightVariables n m :=
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  let P (i : Fin (m+1)) : StackingNormalizedHeightInput n m →L[ℝ]
      (ℝ × StackingZeroMean (Fin (n i.val+1))) := (ContinuousLinearMap.proj i).comp Y
  unfold stackingNormalizedHeightEmbedding
  apply ContDiff.prodMk contDiff_fst
  apply contDiff_pi.mpr
  intro r
  split_ifs with hr
  · let i : Fin (m+1) := ⟨r.val-1,by omega⟩
    have hh : ContDiff ℝ ∞ (fun p : StackingNormalizedHeightInput n m => (p.2.2 i).1) :=
      ((ContinuousLinearMap.fst _ _ _).comp (P i)).contDiff
    let A : StackingNormalizedHeightInput n m →L[ℝ] (Fin (n i.val+1) → ℝ) :=
      (ContinuousLinearMap.proj i).comp ((StackingFinitePhases n m).subtypeL.comp X)
    have ha : ContDiff ℝ ∞ (fun p : StackingNormalizedHeightInput n m =>
        fun k => Real.Angle.toReal (v (r.val-1) k)+p.2.1.val i k) :=
      contDiff_const.add A.contDiff
    have hx : ContDiff ℝ ∞ (fun p : StackingNormalizedHeightInput n m => (p.2.2 i).2.val) :=
      ((StackingZeroMean (Fin (n i.val+1))).subtypeL.comp
        ((ContinuousLinearMap.snd _ _ _).comp (P i))).contDiff
    exact hh.prodMk (ha.prodMk hx)
  · exact contDiff_const

/-- Original real phase coordinates at each active source interface. -/
theorem stackingNormalizedHeightEmbedding_angle (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) j
        (stackingNormalizedHeightEmbedding n m v p) =
      Real.Angle.toReal (v i.val j)+p.2.1.val i j := by
  have hi : i.val+1 < m+2 := by have := i.isLt; omega
  have hpos : (0 : Fin (m+3)) < ⟨i.val+1,by omega⟩ := by
    change 0 < i.val+1
    omega
  simp [stackingHeightChartAngle,stackingNormalizedHeightEmbedding,stackingHeightSourceCount,hi,hpos,
    show i.val+1 < m+2+1 by omega]

/-- Exact ORIGINAL native centres, not merely ordered representatives. -/
theorem stackingNormalizedHeightEmbedding_native_angle (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) j
        (stackingNormalizedHeightEmbedding n m v p) : Real.Angle) =
      stackingShiftedPhase n m v p.2.1 i j := by
  rw [stackingNormalizedHeightEmbedding_angle,Real.Angle.coe_add,Real.Angle.coe_toReal]
  rfl


/-- The source first phase is EXACTLY fixed at zero whenever the original
base configuration uses that gauge. -/
theorem stackingNormalizedHeightEmbedding_gauge (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hv : v 0 0=0)
    (p : StackingNormalizedHeightInput n m) :
    stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) 1 0
      (stackingNormalizedHeightEmbedding n m v p) = 0 := by
  have hh := stackingNormalizedHeightEmbedding_angle n m v p 0 0
  have hx : p.2.1.val 0 0=0 := p.2.1.property
  simpa only [Fin.val_zero,zero_add,hv,Real.Angle.toReal_zero,hx,add_zero] using hh

/-- Full active ORIGINAL height map on the EXACT source normalized variables. -/
def stackingNormalizedHeightRows (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (p : StackingNormalizedHeightInput n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  stackingFiniteHeightRow (stackingHeightSourceCount n) (m+2) rho ⟨i.val+1,by omega⟩ j
    (stackingNormalizedHeightEmbedding n m v p)

/-- Joint infinite smoothness on the EXACT source phase gauge and
zero-mean waist spaces. Native same/adjacent separation hypotheses are
on the actual shifted original centres; all coordinate and one-based
index hypotheses of the ambient theorem are discharged here. -/
theorem stackingNormalizedHeightRows_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (p0 : StackingNormalizedHeightInput n m)
    (hself : ∀ i : Fin (m+1), Function.Injective (stackingShiftedPhase n m v p0.2.1 i))
    (hadj : ∀ (r : Fin m) (j : Fin (n (r.val+1)+1)) (k : Fin (n r.val+1)),
      stackingShiftedPhase n m v p0.2.1 ⟨r.val+1,by omega⟩ j ≠
        stackingShiftedPhase n m v p0.2.1 ⟨r.val,by omega⟩ k) :
    ContDiffAt ℝ ∞ (stackingNormalizedHeightRows n m v rho) p0 := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hs : ∀ k, k ≠ j →
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) j
        (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle) ≠
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) k
        (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle) := by
    intro k hkj
    rw [stackingNormalizedHeightEmbedding_native_angle,stackingNormalizedHeightEmbedding_native_angle]
    exact fun he => hkj ((hself i) he.symm)
  have hp : 0 < (i.val+1)-1 ∧ (i.val+1)-1 < m+2 → ∀ k,
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) j
        (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle) ≠
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) ((i.val+1)-1) k
        (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle) := by
    intro h k
    have hi0 : 0 < i.val := by omega
    have hne : i ≠ 0 := by intro h0; simp [h0] at hi0
    obtain ⟨r,rfl⟩ := Fin.eq_succ_of_ne_zero hne
    rw [stackingNormalizedHeightEmbedding_native_angle n m v p0 r.succ j]
    change stackingShiftedPhase n m v p0.2.1 r.succ j ≠
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (r.val+1) k
        (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle)
    have he := stackingNormalizedHeightEmbedding_native_angle n m v p0 r.castSucc k
    change (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (r.val+1) k
      (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle) =
        stackingShiftedPhase n m v p0.2.1 r.castSucc k at he
    rw [he]
    exact hadj r j k
  have hn : 0 < (i.val+1)+1 ∧ (i.val+1)+1 < m+2 → ∀ k,
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) j
        (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle) ≠
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) ((i.val+1)+1) k
        (stackingNormalizedHeightEmbedding n m v p0) : Real.Angle) := by
    intro h k
    let r : Fin m := ⟨i.val,by omega⟩
    let ip : Fin (m+1) := ⟨i.val+1,by omega⟩
    have he := stackingNormalizedHeightEmbedding_native_angle n m v p0 ip k
    rw [stackingNormalizedHeightEmbedding_native_angle,he]
    have hh := hadj r k j
    convert! Ne.symm hh using 1
  have hd := stackingFiniteHeightRow_contDiffAt (stackingHeightSourceCount n) (m+2) rho
    (stackingNormalizedHeightEmbedding n m v p0) ⟨i.val+1,by omega⟩ j hs hp hn
  exact hd.comp p0 (stackingNormalizedHeightEmbedding_contDiff n m v).contDiffAt

/-- The native metric separation already proved for the ORIGINAL phase
IFT family discharges ALL geometry assumptions of normalized height
smoothness, for arbitrary radial/zero-mean waist data and arbitrary d. -/
theorem stackingNormalizedHeightRows_contDiffAt_of_metricSeparated (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (rho : ℕ → ℝ)
    (p0 : StackingNormalizedHeightInput n m) (delta : ℝ) (hdelta : 0 < delta)
    (hsep : stackingPhaseMetricSeparated n m v p0.2.1 delta) :
    ContDiffAt ℝ ∞ (stackingNormalizedHeightRows n m v rho) p0 := by
  apply stackingNormalizedHeightRows_contDiffAt n m v rho p0
  · intro i j k he
    by_contra hjk
    have hh := hsep.1 i j k hjk
    rw [he,dist_self] at hh
    exact (not_lt_of_ge hdelta.le) hh
  · intro r j k he
    have hh := hsep.2 r j k
    rw [he,dist_self] at hh
    exact (not_lt_of_ge hdelta.le) hh

end SteklovLean.Realization.Finite


