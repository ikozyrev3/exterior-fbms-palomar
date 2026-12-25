module

public import SteklovLean.Realization.Finite.ArticleFullSheetRegular
public import SteklovLean.Realization.Finite.ArticleSheetScale

@[expose] public section

/-!
# The section of a sheet over a ring outside the matching circle of a full centre

`short_chord_radius` compares the chord with the horizontal radius with a constant close to one.
`full_section` inverts the horizontal projection of a sheet over the closed ring `4ρ ≤ |y| ≤ 9/2 ρ`.
-/

noncomputable section
open Set Filter Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

/-- A short chord of the catenoid is almost horizontal. -/
theorem short_chord_radius {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c)
    (p q : HalfCylinder (Real.artanh c)) (h : centreDistance p q ≤ 1/8192) :
    centreDistance p q ≤ 101/100*fullHorizontalRadius p (annulusCylinderPosition c q) := by
  let D := centreDistance p q
  have hD : 0 ≤ D := dist_nonneg
  have eD : ‖annulusCylinderPosition c q-annulusCylinderPosition c p‖ = D := by
    rw [← dist_eq_norm,dist_comm]
    rfl
  have h1 := fullHorizontal_pythagoras hc hc1 p (annulusCylinderPosition c q)
  have h2 := chord_normal_quadratic hc hc1 hn p q (h.trans (by norm_num))
  change |_| ≤ 512*D^2 at h2
  change D ≤ 1/8192 at h
  have h3 : 512*D^2 ≤ D/16 := by nlinarith
  have h4 := sq_le_sq' (by linarith [(abs_le.mp (h2.trans h3)).1]) (abs_le.mp (h2.trans h3)).2
  rw [eD] at h1
  have hr : 0 ≤ fullHorizontalRadius p (annulusCylinderPosition c q) := norm_nonneg _
  apply (sq_le_sq₀ hD (by positivity)).mp
  nlinarith [sq_nonneg D]

/-- The closed ring `4ρ ≤ |y| ≤ 9/2 ρ`. -/
def fullSeamRing (ρ : ℝ) : Set (ℝ × ℝ) := {x | 4*ρ ≤ physicalRadiusFlatDisplacement x ∧ physicalRadiusFlatDisplacement x ≤ 9/2*ρ}

theorem fullSeam_disk :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ}, 0 < c → c < 1 → 1/4 ≤ neckScale c → 0 < ρ → ρ ≤ δ →
      ∀ p q : HalfCylinder (Real.artanh c), ∀ y ∈ fullSeamRing ρ, q ∈ fullSourceDisk p (400*ρ) y (ρ/8) →
        3*ρ < centreDistance p q ∧ centreDistance p q < 5*ρ := by
  obtain ⟨δ,hδ,H⟩ := physicalProjectedCoordinates_uniform_bilipschitz
  refine ⟨min (δ/400) (1/1000000),by positivity,?_⟩
  intro c ρ hc hc1 hn hp hs p q y hy hq
  obtain ⟨hu,hd⟩ := hq
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  change ‖cylinderPoleCoordinates p q‖ < 400*ρ at hu
  rw [mem_closedBall,dist_eq_norm] at hd
  have hb := abs_le.mp (physicalRadiusFlatDisplacement_sub_le (physicalProjectedCoordinates p q) y)
  have hh : 4*ρ ≤ physicalRadiusFlatDisplacement y := hy.1
  have hv : physicalRadiusFlatDisplacement y ≤ 9/2*ρ := hy.2
  have hl := (H hc hc1 p q p (by linarith) (by simp [cylinderPoleCoordinates_self,hδ.le])).1
  have hz : physicalProjectedCoordinates p p = 0 := by
    rw [← fullPlane_base hc hc1,sub_self,map_zero]
  rw [hz,sub_zero,cylinderPoleCoordinates_self,show ((0,0) : ℝ × ℝ) = 0 from rfl,sub_zero] at hl
  have hshort : centreDistance p q ≤ 1/8192 := by
    have h := centreDistance_flat_upper (neckScale_pos hc hc1) p q (by linarith)
    linarith [(physicalRadiusFlatDisplacement_norm_bounds (physicalProjectedCoordinates p q)).1]
  have he := short_chord_radius hc hc1 hn p q hshort
  rw [← fullBase_radius hc hc1] at he
  constructor <;> linarith [fullBase_le_chord hc hc1 p q]

/-- **The section over the closed ring.** It is Lipschitz in the coordinates at the centre and is unique on the shell. -/
theorem full_section :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1),
    1/4 ≤ neckScale c → 0 < ρ → ρ ≤ δ → ∀ (p : HalfCylinder (Real.artanh c))
    (f : HalfCylinder (Real.artanh c) → ℝ), fullSheetBounds p ρ f →
    ∃ g : ℝ × ℝ → HalfCylinder (Real.artanh c),
      (∀ x ∈ fullSeamRing ρ, 3*ρ < centreDistance p (g x) ∧ centreDistance p (g x) < 5*ρ ∧
        fullSheetPlane hc hc1 p f (g x) = x ∧ ‖cylinderPoleCoordinates p (g x)‖ ≤ 400*ρ) ∧
      (∀ x ∈ fullSeamRing ρ, ∀ y ∈ fullSeamRing ρ, annulusRadius c p.1*
        ‖cylinderPoleCoordinates p (g x)-cylinderPoleCoordinates p (g y)‖ ≤ 4*dist x y) ∧
      ∀ q ∈ fullShell p ρ, fullSheetPlane hc hc1 p f q ∈ fullSeamRing ρ →
        q = g (fullSheetPlane hc hc1 p f q) := by
  obtain ⟨δ,hδ,H⟩ := fullSeam_disk
  obtain ⟨η,hη,E⟩ := fullSheetPlane_preimage
  obtain ⟨ε,hε,L⟩ := fullSheetPlane_separation
  refine ⟨min δ (min (η/400) (ε/400)),by positivity,?_⟩
  intro c ρ hc hc1 hn hp hs p f ⟨hm,hflat,hf,hd⟩
  let S := fullShell p ρ
  have hr : 1/4 ≤ annulusRadius c p.1 :=
    hn.trans (le_mul_of_one_le_right (neckScale_pos hc hc1).le (Real.one_le_cosh _))
  have small (q) (hq : q ∈ S) : ‖cylinderPoleCoordinates p q‖ ≤ ε := by
    have h := (fullShell_coordinates hn hp p q hq).2.2
    linarith [(physicalRadiusFlatDisplacement_norm_bounds (cylinderPoleCoordinates p q)).1,
      hs.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have sep (q) (hq : q ∈ S) (z) (hz : z ∈ S) :=
    L hc hc1 p q z f (small q hq) (small z hz) (hflat q hq) (hflat z hz)
      ((hf q hq).trans (by linarith)) (hd q hq z hz)
  have cov (x) (hx : x ∈ fullSeamRing ρ) :
      ∃ q ∈ fullSourceDisk p (400*ρ) x (ρ/8), fullSheetPlane hc hc1 p f q = x := by
    have sub (q) (hq : q ∈ fullSourceDisk p (400*ρ) x (ρ/8)) : q ∈ S := by
      have h := H hc hc1 hn hp (hs.trans (min_le_left _ _)) p q x hx hq
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have hw : ‖x‖ + ρ/8 < annulusRadius c p.1 * (400*ρ/4) := by
      linarith [mul_le_mul_of_nonneg_right hr hp.le,(physicalRadiusFlatDisplacement_norm_bounds x).1,hx.2]
    have hη' : 400*ρ ≤ η := by linarith [hs.trans ((min_le_right _ _).trans (min_le_left _ _))]
    obtain ⟨q,⟨hq,eq⟩,_⟩ := E hc hc1 p (400*ρ) x (ρ/8) f (by positivity) hη' hm
      (by positivity) hw (fun q h => hflat q (sub q h)) (fun q h => (hf q (sub q h)).trans
        (le_min (by linarith) (by rw [le_div_iff₀ (by positivity)]; linarith)))
      (fun q h z hz => hd q (sub q h) z (sub z hz))
    exact ⟨q,hq,eq⟩
  let _ : Nonempty (HalfCylinder (Real.artanh c)) := ⟨p⟩
  choose! g hg eg using cov
  have bd (x) (hx : x ∈ fullSeamRing ρ) := H hc hc1 hn hp (hs.trans (min_le_left _ _)) p _ x hx (hg x hx)
  have gs (x) (hx : x ∈ fullSeamRing ρ) : g x ∈ S := ⟨by linarith [(bd x hx).1],by linarith [(bd x hx).2]⟩
  have pos := annulusRadius_pos hc hc1 p.1
  refine ⟨g,fun x hx => ⟨(bd x hx).1,(bd x hx).2,eg x hx,(hg x hx).1.le⟩,fun x hx y hy => ?_,fun q hq hy => ?_⟩
  · have h := sep _ (gs x hx) _ (gs y hy)
    rw [eg x hx,eg y hy] at h
    rw [dist_eq_norm x y]
    linarith
  · have h := sep q hq _ (gs _ hy)
    rw [eg _ hy,sub_self,norm_zero] at h
    apply dist_le_zero.mp
    exact (fullSource_dist p _ _).trans (nonpos_of_mul_nonpos_right h (by positivity))

end SteklovLean.Realization.Finite.BridgeScale
