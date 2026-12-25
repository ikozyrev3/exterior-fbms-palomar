module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.AnnulusFilledDisk
public import SteklovLean.Realization.Finite.ArticleFullCoverage
public import SteklovLean.Realization.Finite.ArticleFullFrontier

@[expose] public section

/-! A disk coordinate centered at a full pole, with angular control at its seam. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open HuberOssermanBridge

def planeNumber (v : ℝ × ℝ) : ℂ := ⟨v.1,v.2⟩

theorem planeNumber_norm (v : ℝ × ℝ) :
    ‖planeNumber v‖ = physicalRadiusFlatDisplacement v := by
  simp [Complex.norm_def,Complex.normSq_apply,planeNumber,physicalRadiusFlatDisplacement,pow_two]

theorem planeNumber_sub (u v : ℝ × ℝ) :
    planeNumber (u-v) = planeNumber u - planeNumber v := rfl

variable {T : ℝ}

def poleDisk (p : HalfCylinder T) (x : Filling (M := HalfCylinder T) (J := Unit)) : ℂ :=
  1 - cylinderFilledCoordinate T x / cylinderFilledCoordinate T (ofOriginal p)

theorem poleDisk_continuous (p : HalfCylinder T) :
    letI := cylinderFilledTopology T
    Continuous (poleDisk p) := by
  let _ := cylinderFilledTopology T
  exact continuous_const.sub ((cylinderFilledCoordinate_continuous T).div_const _)

theorem poleDisk_zero (p : HalfCylinder T) (x : Filling (M := HalfCylinder T) (J := Unit)) :
    poleDisk p x = 0 ↔ x = ofOriginal p := by
  have hn : cylinderFilledCoordinate T (ofOriginal p) ≠ 0 :=
    cylinderPunctureCoordCircle_ne_zero _ _
  rw [poleDisk,sub_eq_zero,eq_comm,div_eq_iff hn,one_mul]
  exact ⟨fun e => (cylinderFilledDiskMap_bijective T).injective (Subtype.ext e),
    fun e => congrArg _ e⟩

theorem poleDisk_original (p q : HalfCylinder T) :
    poleDisk p (ofOriginal q) = 1 - Complex.exp (-planeNumber (cylinderPoleCoordinates p q)) := by
  let θ := Real.Angle.toReal p.2
  let δ := Real.Angle.toReal (q.2 - p.2)
  have ep : (θ : Real.Angle) = p.2 := Real.Angle.coe_toReal _
  have eq : ((θ + δ : ℝ) : Real.Angle) = q.2 := by
    rw [Real.Angle.coe_add,ep,show (δ : Real.Angle) = q.2 - p.2 from Real.Angle.coe_toReal _]
    abel
  change 1 - cylinderPunctureCoordCircle q.1 q.2 / cylinderPunctureCoordCircle p.1 p.2 = _
  conv_lhs => rw [← eq,← ep]
  change 1 - cylinderPunctureCoord q.1 (θ+δ) / cylinderPunctureCoord p.1 θ = _
  rw [cylinderPunctureCoord,cylinderPunctureCoord,← Complex.exp_sub]
  congr 2
  change _ = -(⟨q.1.val - p.1.val,δ⟩ : ℂ)
  apply Complex.ext <;> simp; ring

theorem poleDisk_approximation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {T : ℝ} (p q : HalfCylinder T),
    ‖cylinderPoleCoordinates p q‖ < ε →
    let v := planeNumber (physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q))
    ‖poleDisk p (ofOriginal q) - v‖ ≤ ‖v‖ / 2 := by
  obtain ⟨C,hC,H⟩ := physicalRadiusNormalizedCoordinates_uniform_quadratic
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨min δ (1 / (16 + 8*C)),by positivity,?_⟩
  intro T p q hu v
  let u := cylinderPoleCoordinates p q
  let z := planeNumber u
  have hu' : ‖u‖ * (16 + 8*C) < 1 := (lt_div_iff₀ (by positivity : 0 < 16+8*C)).mp
    (lt_min_iff.mp hu).2
  have hz : ‖z‖ ≤ 2*‖u‖ := by
    rw [show z = planeNumber u from rfl,planeNumber_norm]
    exact (physicalRadiusFlatDisplacement_norm_bounds _).2
  have hs : ‖-z‖ ≤ 1 := by
    rw [norm_neg]
    nlinarith [norm_nonneg u]
  have ha : ‖poleDisk p (ofOriginal q) - z‖ ≤ (2*‖u‖)^2 := by
    rw [poleDisk_original,show 1 - Complex.exp (-z) - z = -(Complex.exp (-z) - 1 - -z) by ring,
      norm_neg]
    apply (Complex.norm_exp_sub_one_sub_id_le hs).trans
    rw [norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hb : ‖v-z‖ ≤ 2*(C*‖u‖^2) := by
    have hh := h (y := u) (by rw [show ((0,0) : ℝ × ℝ) = 0 from rfl,dist_zero_right]; exact (lt_min_iff.mp hu).1) p.1
    unfold v z
    rw [← planeNumber_sub,planeNumber_norm]
    exact (physicalRadiusFlatDisplacement_norm_bounds _).2.trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))
  have low : ‖u‖ ≤ ‖z‖ := by
    unfold z
    rw [planeNumber_norm]
    exact (physicalRadiusFlatDisplacement_norm_bounds _).1
  have ht := norm_sub_le (poleDisk p (ofOriginal q) - z) (v-z)
  rw [sub_sub_sub_cancel_right] at ht
  have hv' := norm_sub_norm_le z v
  rw [norm_sub_rev] at hv'
  nlinarith [mul_le_mul_of_nonneg_right hu'.le (norm_nonneg u),norm_nonneg u]

theorem poleDisk_seam_estimate :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c ρ : ℝ}, 0 < c → c < 1 → 0 < ρ → ρ < ε →
    ∀ (p q : HalfCylinder (Real.artanh c)) (φ : Real.Angle),
    q ∈ fullSourceDisk p (400*ρ) (fullRay (4*ρ) φ) (ρ/8) →
    let y := planeNumber (fullRay (4*ρ) φ)
    ‖(annulusRadius c p.1 : ℂ) * poleDisk p (ofOriginal q) - y‖ < ‖y‖ := by
  obtain ⟨δ,hδ,H⟩ := poleDisk_approximation
  refine ⟨δ/400,by positivity,?_⟩
  intro c ρ hc hc1 hr hρ p q φ hq y
  let a := annulusRadius c p.1
  let v := planeNumber (physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q))
  have ha := annulusRadius_pos hc hc1 p.1
  have h := H p q (hq.1.trans (by linarith))
  have hp : ‖(a : ℂ) * poleDisk p (ofOriginal q) - a * v‖ ≤ ‖(a : ℂ) * v‖/2 := by
    rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h ha.le
  have he : (a : ℂ) * v = planeNumber (physicalProjectedCoordinates p q) := by
    apply Complex.ext <;> simp [physicalProjectedCoordinates,planeNumber,v,a]
  have hd : ‖(a : ℂ) * v - y‖ ≤ ρ/4 := by
    have m := hq.2
    rw [Metric.mem_closedBall,dist_eq_norm] at m
    unfold y
    rw [he,← planeNumber_sub,planeNumber_norm]
    apply (physicalRadiusFlatDisplacement_norm_bounds _).2.trans
    linarith
  have hy : ‖y‖ = 4*ρ := by
    unfold y
    rw [planeNumber_norm]
    exact (fullCircle_range hr ▸ mem_range_self (f := fullRay (4*ρ)) φ :
      fullRay (4*ρ) φ ∈ fullCircle ρ)
  apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ ((a : ℂ)*v) _)
  linarith [norm_sub_norm_le ((a : ℂ)*v) y]

end SteklovLean.Realization.Finite.BridgeScale
