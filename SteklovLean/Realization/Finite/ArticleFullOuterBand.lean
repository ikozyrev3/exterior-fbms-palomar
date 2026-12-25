module

public import SteklovLean.Realization.Finite.ArticleFullLocalization
public import SteklovLean.Realization.Finite.ArticleFullShellDifference

@[expose] public section

/-! A one-sided band beyond the full matching circle. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c τ d ρ : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

def fullOuterBand (ρ : ℝ) := {x : ℝ × ℝ |
  physicalRadiusFlatDisplacement x ∈ Ico (4*ρ) (33*ρ/8)}

def fullOuterDisk (p : HalfCylinder (Real.artanh c)) (ρ : ℝ) :=
  ⋃ y ∈ fullOuterBand ρ, fullSourceDisk p (400*ρ) y (ρ/8)

theorem fullOuterDisk_bounds :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ}, 0 < c → c < 1 → 1/4 ≤ neckScale c →
      0 < ρ → ρ ≤ δ → ∀ p q : HalfCylinder (Real.artanh c), q ∈ fullOuterDisk p ρ →
        ρ < centreDistance p q ∧ centreDistance p q < 15*ρ := by
  obtain ⟨δ,hδ,H⟩ := physicalProjectedCoordinates_uniform_bilipschitz
  obtain ⟨η,hη,E⟩ := short_chord_projection
  refine ⟨min (min (δ/400) (1/800)) (η/30),by positivity,?_⟩
  intro c ρ hc hc1 hn hp hs p q hq
  obtain ⟨y,hy,hu,hd⟩ := mem_iUnion₂.mp hq
  obtain ⟨hs',hs''⟩ := le_min_iff.mp hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs'
  change ‖cylinderPoleCoordinates p q‖ < 400*ρ at hu
  rw [mem_closedBall,dist_eq_norm] at hd
  have hb := abs_le.mp (physicalRadiusFlatDisplacement_sub_le (physicalProjectedCoordinates p q) y)
  have hh : 4*ρ ≤ physicalRadiusFlatDisplacement y := hy.1
  have hv : physicalRadiusFlatDisplacement y < 33*ρ/8 := hy.2
  have hl := (H hc hc1 p q p (by linarith) (by simp [cylinderPoleCoordinates_self,hδ.le])).1
  have hz : physicalProjectedCoordinates p p = 0 := by
    rw [← fullPlane_base hc hc1,sub_self,map_zero]
  rw [hz,sub_zero,cylinderPoleCoordinates_self,show ((0,0) : ℝ × ℝ) = 0 from rfl,sub_zero] at hl
  have hshort : centreDistance p q ≤ η := by
    have h := centreDistance_flat_upper (neckScale_pos hc hc1) p q (by linarith)
    linarith [(physicalRadiusFlatDisplacement_norm_bounds (physicalProjectedCoordinates p q)).1]
  have he := E hc hc1 hn p q hshort
  have er : annulusPhysicalPoleRadiusBetween p q =
      physicalRadiusFlatDisplacement (physicalProjectedCoordinates p q) :=
    projected_radius_coordinates hc hc1 p q
  rw [er] at he
  constructor <;> linarith [fullBase_le_chord hc hc1 p q]

theorem fullOuterBand_inverse :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1),
    1/4 ≤ neckScale c → 0 < ρ → ρ ≤ δ → ∀ (p : HalfCylinder (Real.artanh c))
    (f : HalfCylinder (Real.artanh c) → ℝ),
    let S := fullShell p ρ
    400*ρ < (p.1 : ℝ)-Real.artanh c →
    (∀ q ∈ S, 3+2*|f q| < ‖annulusCylinderPosition c q‖) →
    (∀ q ∈ S, |f q| ≤ 1/6400) →
    (∀ q ∈ S, ∀ z ∈ S, |f q - f z| * ‖cylinderPoleCoordinates p z‖ ≤
      annulusRadius c p.1 / 16 * ‖cylinderPoleCoordinates p q - cylinderPoleCoordinates p z‖) →
    ∃ g : ℝ × ℝ → HalfCylinder (Real.artanh c),
      ContinuousOn g (fullOuterBand ρ) ∧
      (∀ x ∈ fullOuterBand ρ, ρ < centreDistance p (g x) ∧ centreDistance p (g x) < 15*ρ ∧
        fullSheetPlane hc hc1 p f (g x) = x) ∧
      ∀ q ∈ S, fullSheetPlane hc hc1 p f q ∈ fullOuterBand ρ →
        g (fullSheetPlane hc hc1 p f q) = q := by
  obtain ⟨δ,hδ,H⟩ := fullOuterDisk_bounds
  obtain ⟨η,hη,E⟩ := fullSheetPlane_preimage
  obtain ⟨ε,hε,L⟩ := fullSheetPlane_separation
  refine ⟨min δ (min (η/400) (ε/400)),by positivity,?_⟩
  intro c ρ hc hc1 hn hp hs p f S hm hflat hf hd
  have hr : 1/4 ≤ annulusRadius c p.1 :=
    hn.trans (le_mul_of_one_le_right (neckScale_pos hc hc1).le (Real.one_le_cosh _))
  have small (q) (hq : q ∈ S) : ‖cylinderPoleCoordinates p q‖ ≤ ε := by
    have h := (fullShell_coordinates hn hp p q hq).2.2
    linarith [(physicalRadiusFlatDisplacement_norm_bounds (cylinderPoleCoordinates p q)).1,
      hs.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have sep (q) (hq : q ∈ S) (z) (hz : z ∈ S) :=
    L hc hc1 p q z f (small q hq) (small z hz) (hflat q hq) (hflat z hz)
      ((hf q hq).trans (by linarith)) (hd q hq z hz)
  have cov (x) (hx : x ∈ fullOuterBand ρ) :
      ∃ q ∈ fullOuterDisk p ρ, fullSheetPlane hc hc1 p f q = x := by
    have sub (q) (hq : q ∈ fullSourceDisk p (400*ρ) x (ρ/8)) : q ∈ S := by
      have h := H hc hc1 hn hp (hs.trans (min_le_left _ _)) p q (mem_iUnion₂.mpr ⟨x,hx,hq⟩)
      exact ⟨by linarith [h.1],h.2.le⟩
    have hw : ‖x‖ + ρ/8 < annulusRadius c p.1 * (400*ρ/4) := by
      linarith [mul_le_mul_of_nonneg_right hr hp.le,(physicalRadiusFlatDisplacement_norm_bounds x).1,hx.2]
    have hη' : 400*ρ ≤ η := by linarith [hs.trans ((min_le_right _ _).trans (min_le_left _ _))]
    obtain ⟨q,⟨hq,eq⟩,_⟩ := E hc hc1 p (400*ρ) x (ρ/8) f (by positivity) hη' hm
      (by positivity) hw (fun q h => hflat q (sub q h)) (fun q h => (hf q (sub q h)).trans
        (le_min (by linarith) (by rw [le_div_iff₀ (by positivity)]; linarith)))
      (fun q h z hz => hd q (sub q h) z (sub z hz))
    exact ⟨q,mem_iUnion₂.mpr ⟨x,hx,hq⟩,eq⟩
  let _ : Nonempty (HalfCylinder (Real.artanh c)) := ⟨p⟩
  choose! g hg eg using cov
  have bd (x) (hx : x ∈ fullOuterBand ρ) :=
    H hc hc1 hn hp (hs.trans (min_le_left _ _)) p _ (hg x hx)
  have gs (x) (hx : x ∈ fullOuterBand ρ) : g x ∈ S := ⟨by linarith [(bd x hx).1],(bd x hx).2.le⟩
  have pos := annulusRadius_pos hc hc1 p.1
  have lip : LipschitzOnWith ⟨4 / annulusRadius c p.1,by positivity⟩ g (fullOuterBand ρ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply (fullSource_dist p (g x) (g y)).trans
    have h := sep _ (gs x hx) _ (gs y hy)
    rw [eg x hx,eg y hy] at h
    change _ ≤ 4 / annulusRadius c p.1 * dist x y
    rw [dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith
  refine ⟨g,lip.continuousOn,fun x hx => ⟨(bd x hx).1,(bd x hx).2,eg x hx⟩,?_⟩
  intro q hq hy
  have h := sep _ (gs _ hy) q hq
  rw [eg _ hy,sub_self,norm_zero] at h
  apply dist_le_zero.mp
  exact (fullSource_dist p _ _).trans (nonpos_of_mul_nonpos_right h (by positivity))

end SteklovLean.Realization.Finite.BridgeScale
