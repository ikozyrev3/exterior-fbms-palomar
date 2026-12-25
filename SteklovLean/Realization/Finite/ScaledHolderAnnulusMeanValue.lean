module

public import SteklovLean.Realization.Finite.ScaledHolderAnnulus
public import SteklovLean.Realization.Finite.ScaledHolderPaths

@[expose] public section

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The point on x's ray at y's radius. -/
def radialPoint (x y : E) : E := (‖y‖/‖x‖) • x

theorem radialPoint_norm {x y : E} (hx : x ≠ 0) : ‖radialPoint x y‖ = ‖y‖ := by
  rw [radialPoint,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg (norm_nonneg _) (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Radial motion is no longer than the original endpoint chord. -/
theorem radialPoint_dist_le {x y : E} (hx : x ≠ 0) : dist x (radialPoint x y) ≤ dist x y := by
  have hn := norm_ne_zero_iff.mpr hx
  have he : x-radialPoint x y = ((‖x‖-‖y‖)/‖x‖) • x := by
    rw [radialPoint,sub_div,div_self hn,sub_smul,one_smul]
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (norm_nonneg x),
    div_mul_cancel₀ _ hn,dist_eq_norm]
  exact abs_norm_sub_norm_le x y

/-- The WHOLE actual radial segment lies in the closed annulus, even when
its endpoints are on either circular boundary. -/
theorem radialPoint_segment_mapsTo {ρ R : ℝ} (hρ : 0 < ρ) {x y : E}
    (hx : x ∈ closedAnnulus ρ R) (hy : y ∈ closedAnnulus ρ R) :
    MapsTo (AffineMap.lineMap x (radialPoint x y)) (Icc (0 : ℝ) 1) (closedAnnulus ρ R) := by
  have hn : 0 < ‖x‖ := hρ.trans_le hx.1
  intro t ht
  have hc : 0 ≤ (1-t)+t*(‖y‖/‖x‖) := add_nonneg (sub_nonneg.mpr ht.2)
    (mul_nonneg ht.1 (div_nonneg (norm_nonneg _) hn.le))
  have he : ‖AffineMap.lineMap x (radialPoint x y) t‖ = (1-t)*‖x‖+t*‖y‖ := by
    rw [AffineMap.lineMap_apply_module,radialPoint,smul_smul,← add_smul,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
  change ρ ≤ ‖AffineMap.lineMap x (radialPoint x y) t‖ ∧
    ‖AffineMap.lineMap x (radialPoint x y) t‖ ≤ R
  rw [he]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hy.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hy.2)]

/-- Actual radial-plus-circular motion gives a uniform original-domain
mean-value bound on EVERY closed complex annulus. No path existence or
increment estimate is a hypothesis; the constant is independent of BOTH radii. -/
theorem closedAnnulus_norm_image_sub_le {ρ R M : ℝ} (hρ : 0 < ρ)
    {f : ℂ → F} (hf : DifferentiableOn ℝ f (closedAnnulus ρ R)) (hM : 0 ≤ M)
    (hb : ∀ x ∈ closedAnnulus ρ R, ‖fderivWithin ℝ f (closedAnnulus ρ R) x‖ ≤ M)
    {x y : ℂ} (hx : x ∈ closedAnnulus ρ R) (hy : y ∈ closedAnnulus ρ R) :
    ‖f x-f y‖ ≤ (M*(1+Real.pi))*dist x y := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hρ.trans_le hx.1).ne'
  let p := radialPoint x y
  have hpN : ‖p‖ = ‖y‖ := radialPoint_norm hx0
  have hrad : ‖f p-f x‖ ≤ M*dist x y := by
    have h := norm_image_sub_le_along_curve (closedAnnulus ρ R) hf
      (γ := AffineMap.lineMap x p)
      (fun t ht => AffineMap.hasDerivWithinAt_lineMap.differentiableWithinAt)
      (radialPoint_segment_mapsTo hρ hx hy) hM hb (L := dist x y) (by
        intro t ht
        rw [AffineMap.hasDerivWithinAt_lineMap.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
        simpa only [← dist_eq_norm,dist_comm p x] using radialPoint_dist_le (y := y) hx0)
    simpa only [AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] using h
  have hsub : Metric.sphere (0 : ℂ) ‖y‖ ⊆ closedAnnulus ρ R := by
    intro z hz
    have hzN : ‖z‖ = ‖y‖ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    change ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R
    rw [hzN]
    exact hy
  have hpS : p ∈ Metric.sphere (0 : ℂ) ‖y‖ := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hpN
  have hyS : y ∈ Metric.sphere (0 : ℂ) ‖y‖ := by simp
  have hcircle := (sphere_hasControlledPaths (hρ.trans_le hy.1)).norm_image_sub_le_on
    hsub hf hM hb hpS hyS
  have hdist : dist p y ≤ 2*dist x y := by
    have htri := dist_triangle p x y
    have hradD := radialPoint_dist_le (y := y) hx0
    rw [dist_comm p x] at htri
    linarith
  have hcircle' : ‖f p-f y‖ ≤ M*Real.pi*dist x y := by
    calc
      _ ≤ (M*(Real.pi/2))*dist p y := hcircle
      _ ≤ (M*(Real.pi/2))*(2*dist x y) := mul_le_mul_of_nonneg_left hdist
        (mul_nonneg hM (half_pos Real.pi_pos).le)
      _ = _ := by ring
  have ht := norm_add_le (f x-f p) (f p-f y)
  rw [sub_add_sub_cancel,norm_sub_rev (f x) (f p)] at ht
  nlinarith

/-- The full actual Holder seminorm on a nonconvex closed annulus follows
from the original derivative bound and proved radial/circle geometry. -/
theorem closedAnnulus_eHolderSeminormOn_le {ρ R M a : ℝ} (hρ : 0 < ρ)
    {f : ℂ → F} (hf : DifferentiableOn ℝ f (closedAnnulus ρ R))
    (hM : 0 ≤ M) (hR : 0 < R) (ha : a ≤ 1)
    (hb : ∀ x ∈ closedAnnulus ρ R, ‖fderivWithin ℝ f (closedAnnulus ρ R) x‖ ≤ M) :
    eHolderSeminormOn (closedAnnulus ρ R) a f ≤
      ENNReal.ofReal (M*(1+Real.pi)*(2*R)^(1-a)) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  apply ENNReal.ofReal_le_ofReal
  have hMC : 0 ≤ M*(1+Real.pi) := mul_nonneg hM (by positivity)
  by_cases he : (x : ℂ) = (y : ℂ)
  · simp only [he,sub_self,norm_zero,zero_div]
    exact mul_nonneg hMC (Real.rpow_nonneg (by positivity) _)
  have hpos := dist_pos.mpr he
  calc
    _ ≤ (M*(1+Real.pi)*dist (x : ℂ) y)/dist (x : ℂ) y^a :=
      div_le_div_of_nonneg_right (closedAnnulus_norm_image_sub_le hρ hf hM hb x.property y.property)
        (Real.rpow_pos_of_pos hpos a).le
    _ = M*(1+Real.pi)*dist (x : ℂ) y^(1-a) := by
      rw [Real.rpow_sub hpos,Real.rpow_one,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le
      (closedAnnulus_dist_le x.property y.property) (sub_nonneg.mpr ha)) hMC

/-- All lower TRUE jets on actual nonconvex annuli are controlled by the
next actual jet, with NO supplied path, Lipschitz or lower-Holder bound. -/
theorem closedAnnulus_lower_jet_holder_bound {ρ R a : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {u : ℂ → F} {k j : ℕ} (hu : ContDiffOn ℝ k u (closedAnnulus ρ R)) (hj : j < k)
    (ha : a ≤ 1)
    (hfinite : eSupNormOn (closedAnnulus ρ R)
      (iteratedFDerivWithin ℝ (j+1) u (closedAnnulus ρ R)) < ⊤) :
    eHolderSeminormOn (closedAnnulus ρ R) a
      (iteratedFDerivWithin ℝ j u (closedAnnulus ρ R)) ≤
      ENNReal.ofReal ((eSupNormOn (closedAnnulus ρ R)
        (iteratedFDerivWithin ℝ (j+1) u (closedAnnulus ρ R))).toReal*
        (1+Real.pi)*(2*R)^(1-a)) := by
  apply closedAnnulus_eHolderSeminormOn_le hρ
    (hu.differentiableOn_iteratedFDerivWithin (mod_cast hj) (closedAnnulus_uniqueDiffOn hρ hR))
    ENNReal.toReal_nonneg (hρ.trans hR) ha
  intro x hx
  rw [norm_fderivWithin_iteratedFDerivWithin]
  have h := ENNReal.toReal_mono hfinite.ne
    (ofReal_norm_le_eSupNormOn _ (iteratedFDerivWithin ℝ (j+1) u (closedAnnulus ρ R)) x hx)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h

/-- Polar form of the ACTUAL circle arc, used to check its original
half-plane inclusion rather than assuming a short arc stays on one side. -/
theorem circleArc_polar (z : ℂ) (θ t : ℝ) : circleArc z θ t =
    (‖z‖ : ℂ)*Complex.exp (((Complex.arg z+t*θ : ℝ) : ℂ)*Complex.I) := by
  calc
    _ = ((‖z‖ : ℂ)*Complex.exp ((Complex.arg z : ℂ)*Complex.I))*
        Complex.exp (((t*θ : ℝ) : ℂ)*Complex.I) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
      rfl
    _ = _ := by
      rw [mul_assoc,← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Endpoint arguments of right-half-plane points select a short arc. -/
theorem rightHalfPlane_arg_sub_le {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    |Complex.arg w-Complex.arg z| ≤ Real.pi := by
  have hzA := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
  have hwA := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hw)
  apply abs_le.mpr
  constructor <;> linarith [hzA.1,hzA.2,hwA.1,hwA.2]

/-- The ENTIRE selected short arc lies in the right half-plane, including
straight-edge endpoints and the antipodal pair on that edge. -/
theorem circleArc_rightHalfPlane {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (circleArc z (Complex.arg w-Complex.arg z) t).re := by
  rw [circleArc_polar]
  have hzA := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
  have hwA := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hw)
  have hangle : Complex.arg z+t*(Complex.arg w-Complex.arg z) ∈
      Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hzA.1),
        mul_nonneg ht.1 (sub_nonneg.mpr hwA.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hzA.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hwA.2)]
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re] using mul_nonneg (norm_nonneg z) (Real.cos_nonneg_of_mem_Icc hangle)

theorem circleArc_end_arg_sub {z w : ℂ} (hn : ‖w‖ = ‖z‖) :
    circleArc z (Complex.arg w-Complex.arg z) 1 = w := by
  rw [circleArc_polar]
  have he : Complex.arg z+1*(Complex.arg w-Complex.arg z) = Complex.arg w := by ring
  rw [he,← hn,Complex.norm_mul_exp_arg_mul_I]

/-- Actual smooth short arcs connect EVERY pair on a right semicircle,
with the same pi/2 turning factor, including both boundary endpoints. -/
theorem rightHalfSphere_hasControlledPaths {R : ℝ} (hR : 0 < R) :
    HasControlledPaths (Metric.sphere (0 : ℂ) R ∩ {z | 0 ≤ z.re}) (Real.pi/2) := by
  refine ⟨(half_pos Real.pi_pos).le,?_⟩
  intro z hz w hw
  have hzN : ‖z‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.1
  have hwN : ‖w‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hw.1
  let θ := Complex.arg w-Complex.arg z
  have h1 := circleArc_end_arg_sub (hwN.trans hzN.symm)
  refine ⟨circleArc z θ,?_,circleArc_start z θ,h1,?_,?_⟩
  · intro t ht
    constructor
    · simpa only [Metric.mem_sphere,dist_zero_right,circleArc_norm] using hzN
    · exact circleArc_rightHalfPlane hz.2 hw.2 ht
  · intro t ht
    exact (circleArc_hasDerivAt z θ t).differentiableAt.differentiableWithinAt
  · intro t ht
    have h := circleArc_speed_le_chord z (rightHalfPlane_arg_sub_le hz.2 hw.2) ht
    simpa only [circleArc_start,h1] using h

/-- Literal closed half-annulus in the complex chart plane. Exact
transport to EuclideanSpace is handled separately, not identified silently. -/
def complexHalfAnnulus (ρ R : ℝ) : Set ℂ := closedAnnulus ρ R ∩ {z | 0 ≤ z.re}

/-- The original radial segment stays on the correct side of the straight edge. -/
theorem complexHalfAnnulus_radial_segment_mapsTo {ρ R : ℝ} (hρ : 0 < ρ) {x y : ℂ}
    (hx : x ∈ complexHalfAnnulus ρ R) (hy : y ∈ complexHalfAnnulus ρ R) :
    MapsTo (AffineMap.lineMap x (radialPoint x y)) (Icc (0 : ℝ) 1) (complexHalfAnnulus ρ R) := by
  intro t ht
  refine ⟨radialPoint_segment_mapsTo hρ hx.1 hy.1 ht,?_⟩
  change 0 ≤ (AffineMap.lineMap x (radialPoint x y) t).re
  have hp : 0 ≤ (radialPoint x y).re := by
    simpa only [radialPoint,Complex.smul_re,smul_eq_mul] using
      mul_nonneg (div_nonneg (norm_nonneg y) (norm_nonneg x)) hx.2
  rw [AffineMap.lineMap_apply_module]
  simpa only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.2) (mul_nonneg ht.1 hp)

/-- Uniform mean-value bound on the ACTUAL closed complex half-annulus;
radial and circular pieces stay on the correct side of the straight edge. -/
theorem complexHalfAnnulus_norm_image_sub_le {ρ R M : ℝ} (hρ : 0 < ρ)
    {f : ℂ → F} (hf : DifferentiableOn ℝ f (complexHalfAnnulus ρ R)) (hM : 0 ≤ M)
    (hb : ∀ x ∈ complexHalfAnnulus ρ R, ‖fderivWithin ℝ f (complexHalfAnnulus ρ R) x‖ ≤ M)
    {x y : ℂ} (hx : x ∈ complexHalfAnnulus ρ R) (hy : y ∈ complexHalfAnnulus ρ R) :
    ‖f x-f y‖ ≤ (M*(1+Real.pi))*dist x y := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hρ.trans_le hx.1.1).ne'
  let p := radialPoint x y
  have hpN : ‖p‖ = ‖y‖ := radialPoint_norm hx0
  have hrad : ‖f p-f x‖ ≤ M*dist x y := by
    have h := norm_image_sub_le_along_curve (complexHalfAnnulus ρ R) hf
      (γ := AffineMap.lineMap x p)
      (fun t ht => AffineMap.hasDerivWithinAt_lineMap.differentiableWithinAt)
      (complexHalfAnnulus_radial_segment_mapsTo hρ hx hy) hM hb (L := dist x y) (by
        intro t ht
        rw [AffineMap.hasDerivWithinAt_lineMap.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
        simpa only [← dist_eq_norm,dist_comm p x] using radialPoint_dist_le (y := y) hx0)
    simpa only [AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] using h
  have hsub : Metric.sphere (0 : ℂ) ‖y‖ ∩ {z | 0 ≤ z.re} ⊆ complexHalfAnnulus ρ R := by
    intro z hz
    have hzN : ‖z‖ = ‖y‖ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.1
    refine ⟨?_,hz.2⟩
    change ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R
    rw [hzN]
    exact hy.1
  have hpMem : p ∈ complexHalfAnnulus ρ R := by
    have h := complexHalfAnnulus_radial_segment_mapsTo hρ hx hy
      (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    simpa only [AffineMap.lineMap_apply_one] using h
  have hpS : p ∈ Metric.sphere (0 : ℂ) ‖y‖ ∩ {z | 0 ≤ z.re} := by
    exact ⟨by simpa only [Metric.mem_sphere,dist_zero_right] using hpN,hpMem.2⟩
  have hyS : y ∈ Metric.sphere (0 : ℂ) ‖y‖ ∩ {z | 0 ≤ z.re} := ⟨by simp,hy.2⟩
  have hcircle := (rightHalfSphere_hasControlledPaths (hρ.trans_le hy.1.1)).norm_image_sub_le_on
    hsub hf hM hb hpS hyS
  have hdist : dist p y ≤ 2*dist x y := by
    have htri := dist_triangle p x y
    have hradD := radialPoint_dist_le (y := y) hx0
    rw [dist_comm p x] at htri
    linarith
  have hcircle' : ‖f p-f y‖ ≤ M*Real.pi*dist x y := by
    calc
      _ ≤ (M*(Real.pi/2))*dist p y := hcircle
      _ ≤ (M*(Real.pi/2))*(2*dist x y) := mul_le_mul_of_nonneg_left hdist
        (mul_nonneg hM (half_pos Real.pi_pos).le)
      _ = _ := by ring
  have ht := norm_add_le (f x-f p) (f p-f y)
  rw [sub_add_sub_cancel,norm_sub_rev (f x) (f p)] at ht
  nlinarith


/-- Full one-sided Holder seminorm on an actual nonconvex half-annulus,
from its original within-derivative and proved source geometry. -/
theorem complexHalfAnnulus_eHolderSeminormOn_le {ρ R M a : ℝ} (hρ : 0 < ρ)
    {f : ℂ → F} (hf : DifferentiableOn ℝ f (complexHalfAnnulus ρ R))
    (hM : 0 ≤ M) (hR : 0 < R) (ha : a ≤ 1)
    (hb : ∀ x ∈ complexHalfAnnulus ρ R, ‖fderivWithin ℝ f (complexHalfAnnulus ρ R) x‖ ≤ M) :
    eHolderSeminormOn (complexHalfAnnulus ρ R) a f ≤
      ENNReal.ofReal (M*(1+Real.pi)*(2*R)^(1-a)) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  apply ENNReal.ofReal_le_ofReal
  have hMC : 0 ≤ M*(1+Real.pi) := mul_nonneg hM (by positivity)
  by_cases he : (x : ℂ) = (y : ℂ)
  · simp only [he,sub_self,norm_zero,zero_div]
    exact mul_nonneg hMC (Real.rpow_nonneg (by positivity) _)
  have hpos := dist_pos.mpr he
  calc
    _ ≤ (M*(1+Real.pi)*dist (x : ℂ) y)/dist (x : ℂ) y^a :=
      div_le_div_of_nonneg_right (complexHalfAnnulus_norm_image_sub_le hρ hf hM hb x.property y.property)
        (Real.rpow_pos_of_pos hpos a).le
    _ = M*(1+Real.pi)*dist (x : ℂ) y^(1-a) := by
      rw [Real.rpow_sub hpos,Real.rpow_one,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le
      (closedAnnulus_dist_le x.property.1 y.property.1) (sub_nonneg.mpr ha)) hMC


end SteklovLean.Realization.Finite.ScaledHolder


