module

public import SteklovLean.Realization.Embedding.SheetNear
public import SteklovLean.Realization.Finite.DoublingScaleSeparation

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.FieldChord
end SteklovLean.Realization.Finite.FieldChord

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition for two close points of one outer sheet of the actual constructions. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.InitialError
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev Plane := ℝ × ℝ

/-- The conclusion for two points `p, q` of the sheet of `u`: they have coordinates `x, y` at distance at
most `r`, and the two points satisfy the tube condition with the normals of the sheet. -/
def pairTube (c m r κ : ℝ) (u : HalfCylinder (Real.artanh c) → ℝ) (f : Plane → ℝ)
    (p q : HalfCylinder (Real.artanh c)) : Prop :=
  ∃ x y : Plane, Real.artanh c ≤ x.1 ∧ Real.artanh c ≤ y.1 ∧
    cylinderPoint (Real.artanh c) x = p ∧ cylinderPoint (Real.artanh c) y = q ∧ dist x y ≤ r ∧
    outerSheet c u p = auxSheet c f x ∧ outerSheet c u q = auxSheet c f y ∧
    m*dist x y ≤ ‖outerSheet c u p-outerSheet c u q‖ ∧
    tubeCondition κ (outerSheet c u p) (outerSheet c u q)
      (unitCross (fderiv ℝ (auxSheet c f) x)) (unitCross (fderiv ℝ (auxSheet c f) y))

/-- A lift with the angle in `[-π,π]`. -/
theorem cylinder_lift {T : ℝ} (p : HalfCylinder T) :
    ∃ x : Plane, T ≤ x.1 ∧ |x.2| ≤ Real.pi ∧ cylinderPoint T x = p := by
  refine ⟨((p.1 : ℝ),Real.Angle.toReal p.2),p.1.2,Real.Angle.abs_toReal_le_pi _,?_⟩
  rw [cylinderPoint_eq p.1.2]
  exact Prod.ext rfl (Real.Angle.coe_toReal p.2)

/-- `sheet_pair` for points of the half cylinder. `V` is the set where the points lie. -/
theorem pair_of_patches : ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 →
    ∀ {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} {S : Set Plane}
      {V : Set (HalfCylinder (Real.artanh c))} {δ m κ r e : ℝ}, 0 ≤ m → 0 ≤ κ →
    r < δ → 0 < r → C*e ≤ r → C*e ≤ 1 →
    (∀ {t₁ θ₁ : ℝ}, Real.artanh c ≤ t₁ → |θ₁| ≤ Real.pi → ∀ T : Set Plane, Convex ℝ T →
        T ⊆ ball (t₁,θ₁) δ → T ⊆ S → patchTube c (m*annulusRadius c t₁) (κ/annulusRadius c t₁) f T) →
    (∀ z ∈ S, Real.artanh c ≤ z.1 ∧ ContDiffAt ℝ 6 f z ∧ |f z| ≤ e*annulusRadius c z.1 ∧
      u (cylinderPoint (Real.artanh c) z) = f z) →
    (∀ x : Plane, Real.artanh c ≤ x.1 → cylinderPoint (Real.artanh c) x ∈ V →
      upperHalf (Real.artanh c) ∩ closedBall x r ⊆ S) →
    ∀ p ∈ V, ∀ q ∈ V, ‖outerSheet c u p-outerSheet c u q‖ ≤ e*annulusRadius c p.1 →
      pairTube c (m/2) r (2*κ) u f p q := by
  obtain ⟨C,hC,key⟩ := sheet_pair
  obtain ⟨η,hη,imm⟩ := sheet_immersed
  refine ⟨C+1/η,by have := one_div_pos.mpr hη; linarith,?_⟩
  intro c hc hc1 u f S V δ m κ r e hm hκ hrδ hr he he1 patch field cov p hp q hq near
  have c0 : 0 < c := by linarith
  have c1 : c < 1 := by linarith
  obtain ⟨x,hx,hθ,rfl⟩ := cylinder_lift p
  obtain ⟨y,hy,_,rfl⟩ := cylinder_lift q
  have subx := cov x hx hp
  have xS : x ∈ S := subx ⟨hx,mem_closedBall_self hr.le⟩
  have yS : y ∈ S := cov y hy hq ⟨hy,mem_closedBall_self hr.le⟩
  have R0 : 0 < annulusRadius c x.1 := annulusRadius_pos c0 c1 _
  have low : 1/2 ≤ annulusRadius c x.1 := hc.trans (annulusRadius_ge_boundary_radius c0 c1 hx)
  have e0 : 0 ≤ e := by
    by_contra h
    have h' : e*annulusRadius c x.1 < 0 := mul_neg_of_neg_of_pos (by linarith) R0
    linarith [(field x xS).2.2.1,abs_nonneg (f x)]
  have k₁ : 0 ≤ 1/η*e := by positivity
  have k₂ : 0 ≤ C*e := by positivity
  have eη : e ≤ η := by
    have h : 1/η*e ≤ 1 := by linarith
    rwa [one_div,inv_mul_le_iff₀ hη,mul_one] at h
  have val (z) (hz : z ∈ S) : outerSheet c u (cylinderPoint (Real.artanh c) z) = auxSheet c f z :=
    outerSheet_lift u f (field z hz).1 (field z hz).2.2.2
  have hxe : (cylinderPoint (Real.artanh c) x).1 = (⟨x.1,hx⟩ : Ici (Real.artanh c)) := by
    rw [cylinderPoint_eq hx]
  rw [val x xS,val y yS,hxe] at near
  obtain ⟨θ,h₁,h₂,h₃,h₄,h₅⟩ := key hc hc1 hrδ hr (by linarith) (by linarith) patch
    (fun z hz => by
      obtain ⟨a₁,a₂,a₃,_⟩ := field z hz
      exact ((imm hc hc1 a₁ (a₃.trans (mul_le_mul_of_nonneg_right eη
        (annulusRadius_pos c0 c1 _).le)) a₂).1).differentiableAt (by simp))
    (fun z hz z' hz' e₁ e₂ => by
      rw [← (field z hz).2.2.2,← (field z' hz').2.2.2,cylinderPoint_eq (field z hz).1,
        cylinderPoint_eq (field z' hz').1]
      exact congrArg u (Prod.ext (Subtype.ext e₁) e₂))
    hx hy hθ subx yS (field x xS).2.2.1 (field y yS).2.2.1 near
  have ey : cylinderPoint (Real.artanh c) (y.1,θ) = cylinderPoint (Real.artanh c) y := by
    rw [cylinderPoint_eq hy,cylinderPoint_eq (y := (y.1,θ)) hy]
    exact Prod.ext rfl h₁
  refine ⟨x,(y.1,θ),hx,hy,rfl,ey,h₂,val x xS,(val y yS).trans h₃.symm,?_,?_⟩
  · rw [val x xS,val y yS]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg) h₄
    have := mul_le_mul_of_nonneg_left low hm
    linarith
  · rw [val x xS,val y yS]
    refine h₅.mono ?_
    rw [div_le_iff₀ R0]
    have := mul_le_mul_of_nonneg_left low hκ
    linarith

/-- The distance in space bounds the chord distance from below, where `λ` is bounded. -/
theorem separation_lower {c ρ Λ : ℝ} (hc : 1/2 ≤ c) (hc1 : c ≤ 4/5) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hΛ : 1 ≤ Λ)
    (p q : HalfCylinder (Real.artanh c)) (top : (q.1 : ℝ) ≤ p.1+1/4 → annulusRadius c q.1 ≤ Λ)
    (h : ρ ≤ centreDistance p q) : ρ/(7*Λ) ≤ cylinderPoleChordSeparation p q := by
  rcases le_or_gt (cylinderPoleChordSeparation p q) (1/4) with hs | hs
  · have s0 : 0 ≤ cylinderPoleChordSeparation p q := add_nonneg (abs_nonneg _) (norm_nonneg _)
    have h₁ := pole_chord_upper (by linarith) (by linarith) hc p q hs
    have h₂ : |(q.1 : ℝ)-p.1| ≤ 1/4 := (le_add_of_nonneg_right (norm_nonneg _)).trans hs
    have h₃ := mul_le_mul_of_nonneg_right (top (by linarith [(abs_le.mp h₂).2])) s0
    rw [div_le_iff₀ (by positivity)]
    linarith
  · refine le_trans ?_ hs.le
    rw [div_le_iff₀ (by positivity)]
    linarith

end SteklovLean.Realization.Embedding
