module

public import SteklovLean.Realization.Finite.BridgeScaledLogAnalytic
public import SteklovLean.Realization.Finite.BridgeScaledLogSpatialJets

@[expose] public section

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The actual scale derivative, evaluated before any spatial derivatives,
vanishes identically away from the pole. -/
theorem scaledPhysicalLogParameter_scale_partial_eventually_zero
    (t : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) :
    let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledPhysicalLogParameter (Real.tanh t) z.2 z.1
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
    have hh := scaledPhysicalLogParameter_analyticAt (Real.tanh t,0,y) hy
      (by simpa [scaledRadiusProjectionParameter_zero] using hy)
    have hmap : AnalyticAt ℝ (fun z : Z => (Real.tanh t,z.2,z.1)) (y,0) := by
      exact analyticAt_const.prod (analyticAt_snd.prod analyticAt_fst)
    exact hh.comp (x := (y,0)) hmap
  have hd := (ha.differentiableAt.hasFDerivAt.comp 0 hp).fderiv
  have hh := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hd
  have hz := scaledPhysicalLogParameter_scale_deriv_zero t y hy
  have hT : T 1 = (0,1) := by rfl
  simp only [ContinuousLinearMap.comp_apply,fderiv_apply_one_eq_deriv] at hh
  rw [hT] at hh
  simpa [β] using hh.symm.trans hz

/-- On the actual physical logarithm every purely spatial jet of the scale
partial derivative vanishes at zero scale. -/
theorem scaledPhysicalLogParameter_scale_partial_spatial_jets_zero
    (t : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) (n : ℕ) :
    let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledPhysicalLogParameter (Real.tanh t) z.2 z.1
    iteratedFDeriv ℝ n (fun y => fderiv ℝ β (y,0) (0,1)) x = 0 := by
  intro β
  have he := scaledPhysicalLogParameter_scale_partial_eventually_zero t x hx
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
theorem scaledPhysicalLogParameter_spatial_jet_scale_partial_zero
    (t : ℝ) (x : ℝ × ℝ) (hx : x ≠ 0) (n : ℕ) :
    let β : (ℝ × ℝ) × ℝ → ℝ := fun z => scaledPhysicalLogParameter (Real.tanh t) z.2 z.1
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
    have hh := scaledPhysicalLogParameter_analyticAt (Real.tanh t,0,x) hx
      (by simpa [scaledRadiusProjectionParameter_zero] using hx)
    have hmap : AnalyticAt ℝ (fun z : Z => (Real.tanh t,z.2,z.1)) (x,0) := by
      exact analyticAt_const.prod (analyticAt_snd.prod analyticAt_fst)
    exact hh.comp (x := (x,0)) hmap
  have hβ : ContDiffAt ℝ ∞ β (x,0) := ha.contDiffAt
  have hq : ContDiffAt ℝ ∞ q (x,0) := by
    exact (hβ.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hslice := scaledLog_spatialSlice_iteratedFDeriv q x 0 n hq
  have hzero := scaledPhysicalLogParameter_scale_partial_spatial_jets_zero t x hx n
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

end SteklovLean.Realization.Finite.BridgeScale


