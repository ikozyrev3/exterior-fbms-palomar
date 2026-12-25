module

public import SteklovLean.Realization.Finite.LogGapSingularFactor
public import SteklovLean.Realization.Finite.UniformGeometryArticlePoleJets
public import SteklovLean.Realization.Finite.UniformGeometryLogPoleJets

@[expose] public section

/-! Scaled jets of a logarithm multiplied by a quadratically vanishing factor. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology
namespace SteklovLean.Realization.Finite

local notation "P" => EuclideanSpace ℝ (Fin 2)

theorem smooth_jet_bound_unit_ball (f : P → ℝ)
    (hf : ∀ z : P, ‖z‖ ≤ 1 → ContDiffAt ℝ ∞ f z)
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z : P, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
  have hcont : ContinuousOn (fun z : P => ‖iteratedFDeriv ℝ n f z‖)
      (Metric.closedBall 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (((hf z hz').continuousAt_iteratedFDeriv
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : P) 1).bddAbove_image hcont
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.closedBall (0 : P) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact (hB (mem_image_of_mem _ hz')).trans (by linarith [le_max_left B 0])

/-- A smooth factor with zero first jet has the expected order-two bounds
on every fixed derivative in the punctured unit ball. -/
theorem exists_smooth_quadratic_factor_jet_bound (f : P → ℝ)
    (hf : ∀ z : P, ‖z‖ ≤ 1 → ContDiffAt ℝ ∞ f z)
    (h0 : f 0 = 0) (hd0 : fderiv ℝ f 0 = 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : P, 0 < ‖z‖ → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n f z‖ ≤ C * ‖z‖^2 / ‖z‖^n := by
  obtain ⟨B, hB, hb⟩ := smooth_jet_bound_unit_ball f hf 2
  let T : Set P := Metric.closedBall 0 1
  have hdiff (z : P) (hz : z ∈ T) : DifferentiableAt ℝ f z := by
    have hz' : ‖z‖ ≤ 1 := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hz
    exact (hf z hz').differentiableAt (by simp)
  have hd (z : P) (hz : z ∈ T) : DifferentiableAt ℝ (fderiv ℝ f) z := by
    have hz' : ‖z‖ ≤ 1 := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hz
    exact ((hf z hz').fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hess (z : P) (hz : z ∈ T) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B := by
    have hz' : ‖z‖ ≤ 1 := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hz
    calc
      _ = ‖iteratedFDeriv ℝ 2 f z‖ := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      _ ≤ B := hb z hz'
  have hlip (z : P) (hz : z ∈ T) (w : P) (hw : w ∈ T) :
      ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ B * ‖z-w‖ :=
    (convex_closedBall (0 : P) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hd y hy) hess hw hz
  have hT0 : (0 : P) ∈ T := by simp [T]
  by_cases hn0 : n = 0
  · subst n
    refine ⟨B, hB, ?_⟩
    intro z hz hz1
    have hzT : z ∈ T := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hz1
    have hh := convex_taylor_remainder_bound (convex_closedBall (0 : P) 1) f
      (fun y hy => hdiff y hy) hB.le hlip hT0 hzT
    simpa [h0, hd0, norm_iteratedFDeriv_zero] using hh
  by_cases hn1 : n = 1
  · subst n
    refine ⟨B, hB, ?_⟩
    intro z hz hz1
    have hzT : z ∈ T := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hz1
    have hh := hlip z hzT 0 hT0
    rw [hd0, sub_zero, sub_zero] at hh
    rw [norm_iteratedFDeriv_one]
    apply hh.trans_eq
    field_simp
  · obtain ⟨C, hC, hc⟩ := smooth_jet_bound_unit_ball f hf n
    refine ⟨C, hC, ?_⟩
    intro z hz hz1
    have hpow : ‖z‖ ^ n ≤ ‖z‖ ^ 2 :=
      pow_le_pow_of_le_one hz.le hz1 (by omega)
    apply (hc z hz1).trans
    apply (le_div_iff₀ (pow_pos hz _)).2
    exact mul_le_mul_of_nonneg_left hpow hC.le

/-- The exact logarithmic product gains two powers of distance in every
fixed Frechet jet, with a logarithmic loss. -/
theorem exists_quadratic_factor_log_jet_bound (f : P → ℝ)
    (hf : ∀ z : P, ‖z‖ ≤ 1 → ContDiffAt ℝ ∞ f z)
    (h0 : f 0 = 0) (hd0 : fderiv ℝ f 0 = 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : P, 0 < ‖z‖ → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (fun y => f y * flatLogNormPole y) z‖ ≤
        C * (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n := by
  let B : ℕ → ℝ := fun i => Classical.choose
    (exists_smooth_quadratic_factor_jet_bound f hf h0 hd0 i)
  have hB (i : ℕ) : 0 < B i ∧ ∀ z : P, 0 < ‖z‖ → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i f z‖ ≤ B i * ‖z‖^2 / ‖z‖^i :=
    Classical.choose_spec (exists_smooth_quadratic_factor_jet_bound f hf h0 hd0 i)
  let L : ℕ → ℝ := fun i => if hi : i = 0 then 1 else
    Classical.choose (exists_flatLogNormPole_jet_bound i (Nat.pos_of_ne_zero hi))
  have hL (i : ℕ) : 0 < L i ∧ ∀ z : P, 0 < ‖z‖ →
      ‖iteratedFDeriv ℝ i flatLogNormPole z‖ ≤ (L i * (1 + |Real.log ‖z‖|)) / ‖z‖^i := by
    by_cases hi : i = 0
    · subst i
      refine ⟨by simp [L], ?_⟩
      intro z hz
      simp only [norm_iteratedFDeriv_zero, flatLogNormPole, Real.norm_eq_abs,
        L, dite_true, pow_zero, div_one, one_mul]
      linarith
    · have hh := Classical.choose_spec (exists_flatLogNormPole_jet_bound i (Nat.pos_of_ne_zero hi))
      have hLi : 0 < L i := by simpa [L, hi] using hh.1
      refine ⟨hLi, ?_⟩
      intro z hz
      have hb := hh.2 z (norm_pos_iff.mp hz)
      have hb' : ‖iteratedFDeriv ℝ i flatLogNormPole z‖ ≤ L i / ‖z‖^i := by
        simpa [L, hi] using hb
      apply hb'.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [abs_nonneg (Real.log ‖z‖)]
  let C := 1 + ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i * L (n-i)
  have hnon (i : ℕ) : 0 ≤ (n.choose i : ℝ) * B i * L (n-i) :=
    mul_nonneg (mul_nonneg (by positivity) (hB i).1.le) (hL _).1.le
  have hC : 0 < C := by
    dsimp [C]
    have := Finset.sum_nonneg (s := Finset.range (n+1)) (fun i _ => hnon i)
    linarith
  refine ⟨C, hC, ?_⟩
  intro z hz hz1
  have hfz : ContDiffAt ℝ ∞ f z := hf z hz1
  have hgz := flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hz) ∞
  have hp := iteratedFDeriv_mul_norm_bound_at f flatLogNormPole z n hfz hgz
  let D := (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n-i) flatLogNormPole z‖ := hp
    _ ≤ ∑ i ∈ Finset.range (n+1), ((n.choose i : ℝ) * B i * L (n-i)) * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := by simp only [Finset.mem_range] at hi; omega
      have hh := mul_le_mul ((hB i).2 z hz hz1) ((hL (n-i)).2 z hz)
        (norm_nonneg _) (div_nonneg (mul_nonneg (hB i).1.le (sq_nonneg _)) (by positivity))
      calc
        _ ≤ (n.choose i : ℝ) * ((B i * ‖z‖^2 / ‖z‖^i) *
              ((L (n-i) * (1 + |Real.log ‖z‖|)) / ‖z‖^(n-i))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by
          dsimp [D]
          rw [show ‖z‖^n = ‖z‖^i * ‖z‖^(n-i) by rw [← pow_add]; congr 1; omega]
          ring
    _ = (C-1) * D := by simp [C, Finset.sum_mul]
    _ ≤ _ := by
      have hh : C * (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n = C * D := by
        dsimp [D]
        ring
      rw [hh]
      exact mul_le_mul_of_nonneg_right (by linarith) hD

/-- The vanishing multiplier of the flat logarithm, in the Euclidean
plane identified with the complex relative displacement. -/
def poleCoshCosFactor (z : P) : ℝ :=
  Real.cosh (Complex.orthonormalBasisOneI.repr.symm z).re -
    Real.cos (Complex.orthonormalBasisOneI.repr.symm z).im

theorem poleCoshCosFactor_contDiff : ContDiff ℝ ∞ poleCoshCosFactor := by
  have hr : ContDiff ℝ ∞ (fun z : P =>
      (Complex.orthonormalBasisOneI.repr.symm z).re) :=
    Complex.reCLM.contDiff.comp Complex.orthonormalBasisOneI.repr.symm.contDiff
  have hi : ContDiff ℝ ∞ (fun z : P =>
      (Complex.orthonormalBasisOneI.repr.symm z).im) :=
    Complex.imCLM.contDiff.comp Complex.orthonormalBasisOneI.repr.symm.contDiff
  exact (Real.contDiff_cosh.comp hr).sub (Real.contDiff_cos.comp hi)

theorem poleCoshCosFactor_zero : poleCoshCosFactor 0 = 0 := by
  simp [poleCoshCosFactor]

theorem poleCoshCosFactor_fderiv_zero : fderiv ℝ poleCoshCosFactor 0 = 0 := by
  have hmin : IsLocalMin poleCoshCosFactor 0 := by
    apply Filter.Eventually.of_forall
    intro z
    rw [poleCoshCosFactor_zero]
    change 0 ≤ Real.cosh (Complex.orthonormalBasisOneI.repr.symm z).re -
      Real.cos (Complex.orthonormalBasisOneI.repr.symm z).im
    linarith [Real.one_le_cosh (Complex.orthonormalBasisOneI.repr.symm z).re,
      Real.cos_le_one (Complex.orthonormalBasisOneI.repr.symm z).im]
  exact hmin.fderiv_eq_zero


/-- Coordinates of a point of the Euclidean pole plane in the original
relative radial and angular lifts. -/
def polePlaneCoordinates (z : P) : ℝ × ℝ :=
  ((Complex.orthonormalBasisOneI.repr.symm z).re,
   (Complex.orthonormalBasisOneI.repr.symm z).im)

theorem polePlaneCoordinates_norm (z : P) :
    Real.sqrt ((polePlaneCoordinates z).1^2 + (polePlaneCoordinates z).2^2) = ‖z‖ := by
  change Real.sqrt ((Complex.orthonormalBasisOneI.repr.symm z).re^2 +
    (Complex.orthonormalBasisOneI.repr.symm z).im^2) = ‖z‖
  rw [show (Complex.orthonormalBasisOneI.repr.symm z).re ^ 2 +
      (Complex.orthonormalBasisOneI.repr.symm z).im ^ 2 =
      Complex.normSq (Complex.orthonormalBasisOneI.repr.symm z) by rw [Complex.normSq_apply]; ring,
    ← Complex.norm_def, LinearIsometryEquiv.norm_map]

theorem poleCoshCosFactor_coordinates (z : P) :
    poleCoshCosFactor z =
      Real.cosh (polePlaneCoordinates z).1 - Real.cos (polePlaneCoordinates z).2 := rfl

/-- The singular term in the original lifted nonreflected error, with
its actual flat logarithmic target, has the Euclidean log jet bound on
the punctured unit disk. The smooth and linear terms are kept separate. -/
theorem polePlane_flatTarget_decomposition (z : P) (hz : 0 < ‖z‖) (hz1 : ‖z‖ < Real.pi) :
    interiorFlatLogTarget (polePlaneCoordinates z).1 0 (polePlaneCoordinates z).2 0 =
      flatLogNormPole z + (polePlaneCoordinates z).1 / 2 +
        smoothLogarithmicPoleCorrection (polePlaneCoordinates z) := by
  let w := Complex.orthonormalBasisOneI.repr.symm z
  have hw : ‖w‖ = ‖z‖ := LinearIsometryEquiv.norm_map _ _
  have hne : Complex.exp (((polePlaneCoordinates z).1 : ℂ) +
      ((polePlaneCoordinates z).2 : ℂ)*Complex.I) ≠ Complex.exp (0 : ℂ) := by
    have he : (((polePlaneCoordinates z).1 : ℂ) +
        ((polePlaneCoordinates z).2 : ℂ)*Complex.I) = w := Complex.re_add_im w
    rw [he, Complex.exp_zero]
    intro heq
    have hn : w.im = 0 := by
      have hi : |w.im| < Real.pi := (Complex.abs_im_le_norm w).trans_lt (hw.trans_lt hz1)
      have hre := congrArg Complex.im heq
      simp only [Complex.exp_im, Complex.one_im] at hre
      have hs : Real.sin w.im = 0 := (mul_eq_zero.mp hre).resolve_left (Real.exp_ne_zero _)
      exact (Real.sin_eq_zero_iff_of_lt_of_lt
        (abs_lt.mp hi).1
        (abs_lt.mp hi).2).mp hs
    have hr : w.re = 0 := by
      have hh := congrArg norm heq
      simpa [Complex.norm_exp, Real.exp_eq_one_iff] using hh
    have hw0 : w = 0 := Complex.ext (by simpa using hr) (by simpa using hn)
    rw [hw0, norm_zero] at hw
    linarith
  have hθ : |(polePlaneCoordinates z).2| ≤ Real.pi := by
    exact ((Complex.abs_im_le_norm w).trans_lt (hw.trans_lt hz1)).le
  have hne' : Complex.exp ((((polePlaneCoordinates z).1 - 0 : ℝ) : ℂ) +
      ((polePlaneCoordinates z).2 : ℂ)*Complex.I) ≠ Complex.exp (0 : ℂ) := by
    simpa using hne
  have hh := (flatLogTarget_centered_quadratic (t := (polePlaneCoordinates z).1)
    (s := 0) hθ (by simpa using hne')).1
  have hs := polePlaneCoordinates_norm z
  simpa only [sub_zero, hs, flatLogNormPole] using hh

/-- Exact decomposition of the literal cosh-minus-cos logarithmic term
on the unit pole disk. -/
theorem poleCoshCosFactor_flatTarget_decomposition (z : P)
    (hz : 0 < ‖z‖) (hz1 : ‖z‖ < Real.pi) :
    poleCoshCosFactor z *
        interiorFlatLogTarget (polePlaneCoordinates z).1 0 (polePlaneCoordinates z).2 0 =
      poleCoshCosFactor z * flatLogNormPole z +
        poleCoshCosFactor z * ((polePlaneCoordinates z).1 / 2 +
          smoothLogarithmicPoleCorrection (polePlaneCoordinates z)) := by
  rw [polePlane_flatTarget_decomposition z hz hz1]
  ring

/-- The real coordinate map on the Euclidean relative pole plane. -/
def polePlaneCoordinatesCLM : P →L[ℝ] (ℝ × ℝ) :=
  (Complex.reCLM.prod Complex.imCLM).comp
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap

theorem polePlaneCoordinates_eq_clm (z : P) :
    polePlaneCoordinates z = polePlaneCoordinatesCLM z := rfl

/-- The smooth part of the literal multiplier times flat target. -/
def poleCoshCosSmoothTarget (z : P) : ℝ :=
  poleCoshCosFactor z * ((polePlaneCoordinates z).1 / 2 +
    smoothLogarithmicPoleCorrection (polePlaneCoordinates z))

theorem poleCoshCosSmoothTarget_contDiffAt (z : P) (hz : ‖z‖ < Real.pi) :
    ContDiffAt ℝ ∞ poleCoshCosSmoothTarget z := by
  have ha : |(polePlaneCoordinates z).2| ≤ Real.pi :=
    ((Complex.abs_im_le_norm _).trans_eq
      (LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm z)).trans hz.le
  have hc := (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip
    (polePlaneCoordinates z) ha).of_le (show (∞ : WithTop ℕ∞) ≤ ⊤ by simp)
  have hc' : ContDiffAt ℝ ∞ (fun y : P =>
      smoothLogarithmicPoleCorrection (polePlaneCoordinates y)) z := by
    have hh : ContDiffAt ℝ ∞ smoothLogarithmicPoleCorrection
        (polePlaneCoordinatesCLM z) := hc
    simpa only [Function.comp_def, ← polePlaneCoordinates_eq_clm] using
      hh.comp z polePlaneCoordinatesCLM.contDiff.contDiffAt
  have hl : ContDiffAt ℝ ∞ (fun y : P => (polePlaneCoordinates y).1 / 2) z := by
    exact ((contDiff_fst.comp polePlaneCoordinatesCLM.contDiff).div_const 2).contDiffAt
  exact poleCoshCosFactor_contDiff.contDiffAt.mul (hl.add hc')

theorem poleCoshCosSmoothTarget_zero : poleCoshCosSmoothTarget 0 = 0 := by
  simp [poleCoshCosSmoothTarget, poleCoshCosFactor_zero]

theorem poleCoshCosSmoothTarget_fderiv_zero :
    fderiv ℝ poleCoshCosSmoothTarget 0 = 0 := by
  have hh : DifferentiableAt ℝ (fun z : P => (polePlaneCoordinates z).1 / 2 +
      smoothLogarithmicPoleCorrection (polePlaneCoordinates z)) 0 := by
    have hc : DifferentiableAt ℝ smoothLogarithmicPoleCorrection
        (polePlaneCoordinates (0 : P)) :=
      (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip _ (by
        simp [polePlaneCoordinates, Real.pi_pos.le])).differentiableAt (by simp)
    have hc' : DifferentiableAt ℝ
        (fun z : P => smoothLogarithmicPoleCorrection (polePlaneCoordinates z)) 0 :=
      hc.comp 0 polePlaneCoordinatesCLM.differentiableAt
    have hl0 : DifferentiableAt ℝ (fun z : P => (polePlaneCoordinates z).1) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp polePlaneCoordinatesCLM).differentiableAt
    have hl : DifferentiableAt ℝ (fun z : P => (polePlaneCoordinates z).1 / 2) 0 :=
      by
        simpa only [div_eq_mul_inv] using hl0.mul_const (2 : ℝ)⁻¹
    exact hl.add hc'
  change fderiv ℝ (poleCoshCosFactor * _) 0 = _
  rw [fderiv_mul (poleCoshCosFactor_contDiff.differentiable (by simp)).differentiableAt hh,
    poleCoshCosFactor_zero, poleCoshCosFactor_fderiv_zero]
  simp

/-- The exact cosh-minus-cos times flat target has the same all-order
quadratic-log rate in the original relative pole coordinates. -/
theorem exists_poleCoshCosFactor_flatTarget_jet_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : P, 0 < ‖z‖ → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (fun y => poleCoshCosFactor y *
        interiorFlatLogTarget (polePlaneCoordinates y).1 0 (polePlaneCoordinates y).2 0) z‖ ≤
        C * (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n := by
  have hs (z : P) (hz : ‖z‖ ≤ 1) : ContDiffAt ℝ ∞ poleCoshCosSmoothTarget z :=
    poleCoshCosSmoothTarget_contDiffAt z (hz.trans_lt (by linarith [Real.pi_gt_three]))
  obtain ⟨A, hA, ha⟩ := exists_quadratic_factor_log_jet_bound poleCoshCosFactor
    (fun _ _ => poleCoshCosFactor_contDiff.contDiffAt)
    poleCoshCosFactor_zero poleCoshCosFactor_fderiv_zero n
  obtain ⟨B, hB, hb⟩ := exists_smooth_quadratic_factor_jet_bound poleCoshCosSmoothTarget
    hs poleCoshCosSmoothTarget_zero poleCoshCosSmoothTarget_fderiv_zero n
  refine ⟨A+B, by positivity, ?_⟩
  intro z hz hz1
  have he : (fun y : P => poleCoshCosFactor y *
      interiorFlatLogTarget (polePlaneCoordinates y).1 0 (polePlaneCoordinates y).2 0) =ᶠ[nhds z]
      (fun y => poleCoshCosFactor y * flatLogNormPole y + poleCoshCosSmoothTarget y) := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds
      (norm_pos_iff.mp hz), (isOpen_lt continuous_norm continuous_const).mem_nhds
      (hz1.trans_lt (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi))] with y hy hy'
    exact poleCoshCosFactor_flatTarget_decomposition y (norm_pos_iff.mpr hy) hy'
  have hf : ContDiffAt ℝ ∞ (fun y : P => poleCoshCosFactor y * flatLogNormPole y) z :=
    poleCoshCosFactor_contDiff.contDiffAt.mul
      (flatLogNormPole_contDiffAt_of_ne_zero (norm_pos_iff.mp hz) ∞)
  have hAdd := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := n) (x := z)
    (hf.of_le (by simp)) ((hs z hz1).of_le (by simp))
  change iteratedFDeriv ℝ n ((fun y => poleCoshCosFactor y * flatLogNormPole y) +
    poleCoshCosSmoothTarget) z = _ at hAdd
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  change ‖iteratedFDeriv ℝ n ((fun y => poleCoshCosFactor y * flatLogNormPole y) +
    poleCoshCosSmoothTarget) z‖ ≤ _
  rw [hAdd]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun y => poleCoshCosFactor y * flatLogNormPole y) z‖ +
      ‖iteratedFDeriv ℝ n poleCoshCosSmoothTarget z‖ := norm_add_le _ _
    _ ≤ A * (1 + |Real.log ‖z‖|) * ‖z‖^2 / ‖z‖^n + B * ‖z‖^2 / ‖z‖^n :=
      add_le_add (ha z hz hz1) (hb z hz hz1)
    _ ≤ _ := by
      have hd : 0 ≤ ‖z‖^2 / ‖z‖^n := by positivity
      have hh : 0 ≤ |Real.log ‖z‖| := abs_nonneg _
      calc
        _ = (A * (1 + |Real.log ‖z‖|) + B) * (‖z‖^2 / ‖z‖^n) := by ring
        _ ≤ ((A+B) * (1 + |Real.log ‖z‖|)) * (‖z‖^2 / ‖z‖^n) := by
          apply mul_le_mul_of_nonneg_right _ hd
          nlinarith
        _ = _ := by ring

end SteklovLean.Realization.Finite


