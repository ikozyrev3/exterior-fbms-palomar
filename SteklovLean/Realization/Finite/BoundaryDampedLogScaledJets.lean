module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import SteklovLean.Realization.Finite.BoundarySquareAngularDerivative
public import SteklovLean.Realization.Finite.BoundarySquareHessian

@[expose] public section

noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Analytic removal of the zero of exp(z)-1, including at z=0. -/
def complexExpDivided : ℂ → ℂ := dslope Complex.exp 0

theorem complexExpDivided_analyticAt (z : ℂ) : AnalyticAt ℂ complexExpDivided z := by
  by_cases hz : z = 0
  · subst z
    obtain ⟨p,hp⟩ := (analyticAt_cexp : AnalyticAt ℂ Complex.exp 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have he : (fun w : ℂ => (Complex.exp w-Complex.exp 0)/w) =ᶠ[𝓝 z] complexExpDivided := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      simp only [complexExpDivided,dslope_of_ne Complex.exp hw,slope_def_field,sub_zero]
    exact (((analyticAt_cexp : AnalyticAt ℂ Complex.exp z).sub analyticAt_const).div analyticAt_id hz).congr he

theorem complexExpDivided_zero : complexExpDivided 0 = 1 := by
  rw [complexExpDivided,dslope_same,Complex.deriv_exp,Complex.exp_zero]

/-- Linear complex coordinate adapted to the positive native half-plane. -/
def dampedLinearCoordinate (x : ℝ × ℝ) : ℂ := (x.1 : ℂ)-(x.2 : ℂ)*Complex.I

/-- Scaled actual Fourier phase, with a smooth value at zero scale. -/
def dampedScaledPhase (r : ℝ) (x : ℝ × ℝ) : ℂ :=
  dampedLinearCoordinate x*complexExpDivided (-(r : ℂ)*dampedLinearCoordinate x)

theorem dampedScaledPhase_zero (x : ℝ × ℝ) : dampedScaledPhase 0 x = dampedLinearCoordinate x := by
  simp [dampedScaledPhase,complexExpDivided_zero]

theorem dampedScaledPhase_contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => dampedScaledPhase p.1 p.2) := by
  have hE : ContDiff ℝ ∞ complexExpDivided := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact ((complexExpDivided_analyticAt z).contDiffAt (n := ∞)).restrict_scalars ℝ
  have hL : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => dampedLinearCoordinate p.2) := by
    have hx : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.2.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hy : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.2.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
    change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.2.1 : ℂ)-(p.2.2 : ℂ)*Complex.I)
    fun_prop
  have hr : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  unfold dampedScaledPhase
  fun_prop

/-- Exact factorization of the genuine phase, including at zero scale. -/
theorem dampedScaledPhase_exact (r : ℝ) (x : ℝ × ℝ) :
    dampedComplexPhase (r • x) = (r : ℂ)*dampedScaledPhase r x := by
  let z : ℂ := -(r : ℂ)*dampedLinearCoordinate x
  have hh := sub_smul_dslope Complex.exp 0 z
  have he : (1:ℂ)-Complex.exp z = -z*complexExpDivided z := by
    dsimp [complexExpDivided]
    simp only [sub_zero,smul_eq_mul,Complex.exp_zero] at hh
    calc
      _ = -(Complex.exp z-1) := by ring
      _ = -(z*dslope Complex.exp 0 z) := by rw [hh]
      _ = _ := by ring
  have hz : z = (((-r*x.1 : ℝ):ℂ)+(r*x.2 : ℝ)*Complex.I) := by
    dsimp [z,dampedLinearCoordinate]
    push_cast
    ring
  have hez : Complex.exp z = (Real.exp (-(r*x.1)):ℂ)*Complex.exp ((r*x.2:ℝ)*Complex.I) := by
    rw [hz,Complex.exp_add,← Complex.ofReal_exp]
    simp only [neg_mul]
  dsimp [dampedComplexPhase,dampedScaledPhase]
  change (1:ℂ)-(Real.exp (-(r*x.1)):ℂ)*Complex.exp ((r*x.2:ℝ)*Complex.I) = _
  rw [← hez,he]
  dsimp [z]
  ring

/-- The limiting phase is on the correct logarithm branch even at the edge,
provided the direction is nonzero. -/
theorem dampedLinearCoordinate_mem_slitPlane (x : ℝ × ℝ) (hx : x ≠ 0) (hside : 0 ≤ x.1) :
    dampedLinearCoordinate x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : 0 < x.1
  · left
    simpa [dampedLinearCoordinate] using h
  · right
    have hx1 : x.1 = 0 := by linarith
    have hx2 : x.2 ≠ 0 := by
      intro h2
      apply hx
      exact Prod.ext hx1 h2
    simpa [dampedLinearCoordinate] using hx2

/-- One scale interval preserves the principal logarithm branch for every
nonzero direction in the closed native half-annulus. -/
theorem dampedScaledPhase_uniform_slitPlane :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 ≤ x.1 → dampedScaledPhase r x ∈ Complex.slitPlane := by
  let X : Set (ℝ × ℝ) := {x | (1/2:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 ∧ 0 ≤ x.1}
  let K : Set (ℝ × (ℝ × ℝ)) := Icc (-1) 1 ×ˢ X
  let G : ℝ × (ℝ × ℝ) → ℂ := fun p => dampedScaledPhase p.1 p.2
  let T : Set ℂ := dampedLinearCoordinate '' X
  have hX : IsCompact X := by
    have he : X = ({x | (1/2:ℝ) ≤ ‖x‖} ∩ {x | 0 ≤ x.1}) ∩ closedBall 0 2 := by
      ext x
      simp [X,Metric.mem_closedBall,dist_zero_right,and_assoc,and_left_comm,and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_left
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const continuous_fst))
  have hK : IsCompact K := isCompact_Icc.prod hX
  have hL : Continuous dampedLinearCoordinate := by
    have hx : Continuous (fun x : ℝ × ℝ => (x.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
    have hy : Continuous (fun x : ℝ × ℝ => (x.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
    exact hx.sub (hy.mul continuous_const)
  have hT : IsCompact T := hX.image hL
  have hTslit : T ⊆ Complex.slitPlane := by
    rintro z ⟨x,hx,rfl⟩
    exact dampedLinearCoordinate_mem_slitPlane x
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)) hx.2.2
  obtain ⟨ε,hε,hεsub⟩ := hT.exists_cthickening_subset_open Complex.isOpen_slitPlane hTslit
  obtain ⟨η,hη,huniform⟩ := (Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous dampedScaledPhase_contDiff.continuous.continuousOn)) ε hε
  let δ := min (η/2) (1/2)
  refine ⟨δ,lt_min (half_pos hη) (by norm_num),?_⟩
  intro r hr x hxl hxu hside
  have hrη : |r| < η := by have hh := hr.trans (min_le_left (η/2) (1/2)); linarith
  have hr1 : |r| ≤ 1 := by have hh := hr.trans (min_le_right (η/2) (1/2)); linarith
  have hx : x ∈ X := ⟨hxl,hxu,hside⟩
  have hrK : (r,x) ∈ K := ⟨abs_le.mp hr1,hx⟩
  have h0K : ((0:ℝ),x) ∈ K := ⟨by norm_num,hx⟩
  have hdist : dist ((r,x) : ℝ × (ℝ × ℝ)) (0,x) < η := by
    simpa [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs] using hrη
  have hh := huniform (r,x) hrK (0,x) h0K hdist
  have hdist' : dist (dampedScaledPhase r x) (dampedLinearCoordinate x) ≤ ε := by
    simpa [G,dampedScaledPhase_zero] using hh.le
  exact hεsub (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨x,hx,rfl⟩ hdist')

/-- The actual logarithmic Fourier phase splits into the explicit log scale
and a jointly smooth normalized phase on the closed half-annulus. -/
theorem dampedComplexLogPhase_scaled_exact :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 ≤ x.1 →
      Complex.log (dampedComplexPhase (r • x)) =
        (Real.log r : ℂ)+Complex.log (dampedScaledPhase r x) ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => Complex.log (dampedScaledPhase p.1 p.2)) (r,x) := by
  obtain ⟨δ,hδ,hslit⟩ := dampedScaledPhase_uniform_slitPlane
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ x hxl hxu hs
  have hp := hslit r (by simpa [abs_of_pos hr] using hrδ) x hxl hxu hs
  refine ⟨?_,?_⟩
  · rw [dampedScaledPhase_exact,Complex.log_ofReal_mul hr (Complex.slitPlane_ne_zero hp)]
  · exact ((Complex.contDiffAt_log hp : ContDiffAt ℂ ∞ Complex.log _).restrict_scalars ℝ).comp
      (r,x) dampedScaledPhase_contDiff.contDiffAt


/-- Exact scaled first derivative of the original damped inverse-square
Fourier series. The only unbounded scale dependence is log r. -/
theorem boundaryDampedSquareSeries_scaled_gradient_exact :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ x : ℝ × ℝ,
      (1/2:ℝ) ≤ ‖x‖ → ‖x‖ ≤ 2 → 0 < x.1 →
      HasFDerivAt (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)
        ((Real.log r+(Complex.log (dampedScaledPhase r x)).re) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Complex.log (dampedScaledPhase r x)).im • ContinuousLinearMap.snd ℝ ℝ ℝ) (r • x) := by
  obtain ⟨δ,hδ,hexact⟩ := dampedComplexLogPhase_scaled_exact
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ x hxl hxu hx
  have hlog := (hexact r hr hrδ x hxl hxu hx.le).1
  have hreal := congrArg Complex.re hlog
  have himag := congrArg Complex.im hlog
  have hrad : dampedLogKernel (r*x.1) (r*x.2) =
      Real.log r+(Complex.log (dampedScaledPhase r x)).re := by
    simpa [dampedLogKernel,dampedComplexPhase,Complex.log_re] using hreal
  have hang : Complex.arg (1-(Real.exp (-(r*x.1)):ℂ)*Complex.exp (((r*x.2:ℝ):ℂ)*Complex.I)) =
      (Complex.log (dampedScaledPhase r x)).im := by
    simpa [dampedComplexPhase,Complex.log_im] using himag
  have hder := boundaryDampedSquareSeries_joint_hasFDerivAt (h := r*x.1) (φ := r*x.2) (mul_pos hr hx)
  rw [hrad,hang] at hder
  have he : (r • x : ℝ × ℝ) = (r*x.1,r*x.2) := by ext <;> rfl
  rw [he]
  exact hder


end SteklovLean.Realization.Finite
