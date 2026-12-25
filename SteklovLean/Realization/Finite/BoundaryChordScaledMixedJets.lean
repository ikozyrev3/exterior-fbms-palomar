module

public import SteklovLean.Realization.Finite.BoundaryChordSinchAnalytic
public import SteklovLean.Realization.Finite.BridgeScaledLogSpatialJets

@[expose] public section

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The blown-up squared chord factor is real analytic at nonzero directions. -/
theorem scaledChordNativeSquaredFactor_analyticAt (t r : ℝ) (x : ℝ × ℝ)
    (hx : x ≠ 0) :
    AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) => scaledChordNativeSquaredFactor t p.1 p.2) (r,x) := by
  let Z := ℝ × (ℝ × ℝ)
  let z : Z := (r,x)
  have hr : AnalyticAt ℝ (fun p : Z => p.1) z := analyticAt_fst
  have hx₁ : AnalyticAt ℝ (fun p : Z => p.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hx₂ : AnalyticAt ℝ (fun p : Z => p.2.2) z := analyticAt_snd.comp analyticAt_snd
  have hcr : AnalyticAt ℝ (fun p : Z => (p.1 : ℂ)) z := Complex.ofRealCLM.analyticAt _ |>.comp hr
  have hcx : AnalyticAt ℝ (fun p : Z => (p.2.1 : ℂ)) z := Complex.ofRealCLM.analyticAt _ |>.comp hx₁
  have hcy : AnalyticAt ℝ (fun p : Z => (p.2.2 : ℂ)) z := Complex.ofRealCLM.analyticAt _ |>.comp hx₂
  have hcoord : AnalyticAt ℝ (fun p : Z => (p.1 : ℂ)*poleComplexCoordinates p.2/2) z := by
    change AnalyticAt ℝ (fun p : Z => (p.1 : ℂ)*((p.2.1 : ℂ)+(p.2.2 : ℂ)*Complex.I)/2) z
    exact (hcr.mul (hcx.add (hcy.mul analyticAt_const))).div_const
  have hs : AnalyticAt ℝ (fun p : Z => poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)) z := by
    have hh : AnalyticAt ℝ poleSinch ((r : ℂ)*poleComplexCoordinates x/2) :=
      (poleSinch_analyticAt _).restrictScalars
    exact hh.comp (x := z) hcoord
  have hre := (Complex.reCLM.analyticAt _).comp hs
  have him := (Complex.imCLM.analyticAt _).comp hs
  have hnorm : AnalyticAt ℝ (fun p : Z => ‖poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)‖^2) z := by
    have hh := (hre.mul hre).add (him.mul him)
    have he : ((fun p : Z => (poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)).re) *
        (fun p : Z => (poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)).re) +
        (fun p : Z => (poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)).im) *
        (fun p : Z => (poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)).im)) =
        (fun p : Z => ‖poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)‖^2) := by
      funext p
      simp [Complex.sq_norm,Complex.normSq_apply]
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply,he] using hh
  have hcosh := (Real.analyticAt_cosh (x := t+r*x.1)).comp (x := z) (analyticAt_const.add (hr.mul hx₁))
  have hq := (chordRealSinchSecondQuotient_analyticAt (r*x.1)).comp (x := z) (hr.mul hx₁)
  have hsden : x.1^2+x.2^2 ≠ 0 := by
    rw [← physicalRadiusFlatDisplacement_sq]
    exact pow_ne_zero 2 (physicalRadiusFlatDisplacement_pos hx).ne'
  have hden : Real.cosh t^2*(x.1^2+x.2^2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Real.cosh_pos t).ne') hsden
  change AnalyticAt ℝ (fun p : Z => (Real.cosh (t+p.1*p.2.1)/Real.cosh t) *
    ‖poleSinch ((p.1 : ℂ)*poleComplexCoordinates p.2/2)‖^2 +
    p.1^2*p.2.1^4*chordRealSinchSecondQuotient (p.1*p.2.1) /
    (Real.cosh t^2*(p.2.1^2+p.2.2^2))) z
  exact ((hcosh.div_const).mul hnorm).add
    ((((hr.pow 2).mul (hx₁.pow 4)).mul hq).div
      (analyticAt_const.mul ((hx₁.pow 2).add (hx₂.pow 2))) hden)

/-- The centered actual chord logarithm is analytic on the positive factor domain. -/
theorem scaledChordNativeLogCorrection_analyticAt (t r : ℝ) (x : ℝ × ℝ)
    (hx : x ≠ 0) (hp : 0 < scaledChordNativeSquaredFactor t r x) :
    AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) => scaledChordNativeLogCorrection t p.1 p.2) (r,x) := by
  have hf := scaledChordNativeSquaredFactor_analyticAt t r x hx
  have hl := (analyticAt_log hp).comp (x := (r,x)) hf
  have hr : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) => p.1) (r,x) := analyticAt_fst
  have hx₁ : AnalyticAt ℝ (fun p : ℝ × (ℝ × ℝ) => p.2.1) (r,x) := analyticAt_fst.comp analyticAt_snd
  exact (hl.div_const).sub (((analyticAt_const.div_const).mul hr).mul hx₁)

/-- The actual scale derivative, evaluated before any spatial derivatives,
vanishes identically away from the pole. -/
theorem scaledChordNativeLogCorrection_scale_partial_eventually_zero
    (t : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) :
    let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledChordNativeLogCorrection t z.2 z.1
    (fun y : ℝ × ℝ => fderiv ℝ β (y,0) (0,1)) =ᶠ[𝓝 x] 0 := by
  intro β
  let E := ℝ × ℝ
  let Z := E × ℝ
  let T : ℝ →L[ℝ] Z := ContinuousLinearMap.inr ℝ E ℝ
  filter_upwards [eventually_ne_nhds hx] with y hy
  have hp : HasFDerivAt (fun s : ℝ => (y,s)) T 0 := by
    have he : T = (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ) := by ext <;> rfl
    rw [he]
    exact (hasFDerivAt_const (𝕜 := ℝ) y 0).prodMk (hasFDerivAt_id 0)
  have ha : AnalyticAt ℝ β (y,0) := by
    have hh := scaledChordNativeLogCorrection_analyticAt t 0 y hy (by simp [scaledChordNativeSquaredFactor_zero])
    have hmap : AnalyticAt ℝ (fun z : Z => (z.2,z.1)) (y,0) := by
      exact analyticAt_snd.prod analyticAt_fst
    exact hh.comp (x := (y,0)) hmap
  have hd := (ha.differentiableAt.hasFDerivAt.comp 0 hp).fderiv
  have hh := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hd
  have hz := (scaledChordNativeLogCorrection_hasDerivAt_zero t y).deriv
  have hT : T 1 = (0,1) := by rfl
  simp only [ContinuousLinearMap.comp_apply,fderiv_apply_one_eq_deriv] at hh
  rw [hT] at hh
  simpa [β] using hh.symm.trans hz

/-- On the actual physical logarithm every purely spatial jet of the scale
partial derivative vanishes at zero scale. -/
theorem scaledChordNativeLogCorrection_scale_partial_spatial_jets_zero
    (t : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) (n : ℕ) :
    let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledChordNativeLogCorrection t z.2 z.1
    iteratedFDeriv ℝ n (fun y => fderiv ℝ β (y,0) (0,1)) x = 0 := by
  intro β
  have he := scaledChordNativeLogCorrection_scale_partial_eventually_zero t x hx
  change (fun y : ℝ × ℝ => fderiv ℝ β (y,0) (0,1)) =ᶠ[𝓝 x] (0 : (ℝ × ℝ) → ℝ) at he
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n with
  | zero => ext v; rfl
  | succ n =>
    change iteratedFDeriv ℝ (n+1) (fun _ : ℝ × ℝ => (0 : ℝ)) x = 0
    have hh := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ × ℝ) (n := n+1) (by omega) (0 : ℝ)
    simpa using congrFun hh x

/-- Every scale derivative of a purely spatial jet vanishes at zero scale.
The proof exchanges the scale direction with all spatial directions using
symmetry of the genuine analytic joint jet. -/
theorem scaledChordNativeLogCorrection_spatial_jet_scale_partial_zero
    (t : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) (n : ℕ) :
    let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledChordNativeLogCorrection t z.2 z.1
    (fderiv ℝ (iteratedFDeriv ℝ n β) (x,0) (0,1)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) = 0 := by
  intro β
  let E := ℝ × ℝ
  let Z := E × ℝ
  let T : Z := (0,1)
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let q : Z → ℝ := fun z => fderiv ℝ β z T
  let P : (Z →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ T
  have ha : AnalyticAt ℝ β (x,0) := by
    have hh := scaledChordNativeLogCorrection_analyticAt t 0 x hx (by simp [scaledChordNativeSquaredFactor_zero])
    have hmap : AnalyticAt ℝ (fun z : Z => (z.2,z.1)) (x,0) := by
      exact analyticAt_snd.prod analyticAt_fst
    exact hh.comp (x := (x,0)) hmap
  have hβ : ContDiffAt ℝ ∞ β (x,0) := ha.contDiffAt
  have hq : ContDiffAt ℝ ∞ q (x,0) := by
    exact (hβ.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hslice := BridgeScale.scaledLog_spatialSlice_iteratedFDeriv q x 0 n hq
  have hzero := scaledChordNativeLogCorrection_scale_partial_spatial_jets_zero t x hx n
  change iteratedFDeriv ℝ n (fun y : E => q (y,0)) x = 0 at hzero
  rw [hzero] at hslice
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ β) (x,0) := hβ.fderiv_right (by simp)
  have hcomp := P.iteratedFDeriv_comp_left hfd (i := n) (by simp)
  have heval (v : Fin n → E) :
      iteratedFDeriv ℝ n (fderiv ℝ β) (x,0) (fun i => L (v i)) T = 0 := by
    have hz := congrArg (fun A : E [×n]→L[ℝ] ℝ => A v) hslice
    have hqeq : q = P ∘ fderiv ℝ β := rfl
    rw [hqeq,hcomp] at hz
    have hz' := hz.symm
    change iteratedFDeriv ℝ n (fderiv ℝ β) (x,0) (fun i => L (v i)) T = 0 at hz'
    exact hz'
  apply ContinuousMultilinearMap.ext
  intro v
  change (fderiv ℝ (iteratedFDeriv ℝ n β) (x,0) T) (fun i => L (v i)) = 0
  let m : Fin (n+1) → Z := Fin.cons T (fun i => L (v i))
  have hl : iteratedFDeriv ℝ (n+1) β (x,0) m =
      (fderiv ℝ (iteratedFDeriv ℝ n β) (x,0) T) (fun i => L (v i)) := by
    simpa [m] using (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := β) (x := (x,0)) m)
  have hr (w : Fin n → E) : iteratedFDeriv ℝ (n+1) β (x,0)
      (Fin.snoc (fun i => L (w i)) T) = 0 := by
    rw [iteratedFDeriv_succ_apply_right]
    simpa using heval w
  have hrev : m ∘ Fin.revPerm = Fin.snoc (fun i => L (v (Fin.rev i))) T := by
    simpa [m,Fin.revPerm_apply,Function.comp_def] using
      (Fin.cons_comp_rev T (fun i => L (v i)))
  have hsym := (ha.contDiffAt : ContDiffAt ℝ ω β (x,0)).iteratedFDeriv_comp_perm m Fin.revPerm
  rw [hrev,hr] at hsym
  exact hl.symm.trans hsym.symm


end SteklovLean.Realization.Finite
