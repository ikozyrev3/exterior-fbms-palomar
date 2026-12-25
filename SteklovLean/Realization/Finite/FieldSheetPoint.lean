module

public import SteklovLean.Realization.Finite.FieldSource
public import SteklovLean.Realization.Finite.SheetPatch

@[expose] public section

/-!
# From a sheet estimate to the norm of the source on a surface

`field_sheet_source` transfers `sheetEstimate` on the closed half-ball `{t ≥ artanh c} ∩ {|y-x| ≤ r}` to the
scaled norm `sourceBoundAt` at the image point, for every surface that contains the sheet near this point
and every scale function comparable to `l r` and Lipschitz with a fixed constant.
-/

noncomputable section
open Set Filter Metric Topology
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The outer sheet of a native height is the auxiliary graph of its lift to the plane. -/
theorem outerSheet_lift {c : ℝ} (u : HalfCylinder (Real.artanh c) → ℝ) (f : Plane → ℝ) {x : Plane}
    (hx : x ∈ upperHalf (Real.artanh c)) (h : u (cylinderPoint (Real.artanh c) x) = f x) :
    outerSheet c u (cylinderPoint (Real.artanh c) x) = auxSheet c f x := by
  rw [cylinderPoint_eq hx] at h ⊢
  change endpoint (_,_) = endpoint (_,_)
  rw [h]
  have e₁ := annulusCylinderPosition_coe c ⟨x.1,hx⟩ x.2
  have e₂ := articleAnnulusCylinderNormal_coe (c := c) ⟨x.1,hx⟩ x.2
  unfold normalPhase
  rw [← e₁,← e₂]
  rfl

/-- The interior of a half-ball: open, convex, dense in it, of diameter at most `2r`. -/
theorem half_ball {T r : ℝ} {x : Plane} (hr : 0 < r) (hx : x ∈ upperHalf T) :
    let S := interior (upperHalf T ∩ closedBall x r)
    IsOpen S ∧ Convex ℝ S ∧ upperHalf T ∩ closedBall x r ⊆ closure S ∧ S ⊆ ball x (2*r) ∧
      (∀ y ∈ S, ∀ z ∈ S, dist y z ≤ 2*r) ∧ x ∈ upperHalf T ∩ closedBall x r := by
  intro S
  have hTv : Convex ℝ (upperHalf T ∩ closedBall x r) := (upperHalf_convex T).inter (convex_closedBall x r)
  have ne : S.Nonempty := by
    refine ⟨(x.1+r/2,x.2),mem_interior.mpr ⟨{y | T < y.1} ∩ ball x r,fun y h =>
      ⟨(show T < y.1 from h.1).le,ball_subset_closedBall h.2⟩,
      (isOpen_lt continuous_const continuous_fst).inter isOpen_ball,?_,?_⟩⟩
    · change T < x.1+r/2
      have : T ≤ x.1 := hx
      linarith
    · rw [mem_ball,Prod.dist_eq]
      refine max_lt ?_ (by simpa using hr)
      change dist (x.1+r/2) x.1 < r
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith)]
      linarith
  refine ⟨isOpen_interior,hTv.interior,?_,fun y hy => ?_,fun y hy z hz => ?_,hx,mem_closedBall_self hr.le⟩
  · rw [hTv.closure_interior_eq_closure_of_nonempty_interior ne]
    exact subset_closure
  · have h := mem_closedBall.mp (interior_subset hy).2
    exact mem_ball.mpr (by linarith)
  · have h₁ := mem_closedBall.mp (interior_subset hy).2
    have h₂ := mem_closedBall.mp (interior_subset hz).2
    linarith [dist_triangle_right y z x]

/-- **The surface at a point of an outer sheet**, from the estimate of its field. -/
theorem field_sheet_source {α c r l K B K₁ κ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} {x : Plane}
    (est : sheetEstimate α c r l K B f (upperHalf (Real.artanh c) ∩ closedBall x r))
    {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ}
    (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    {cut : Set (HalfCylinder (Real.artanh c))} (emb : IsEmbedding (cut.domRestrict (outerSheet c u)))
    (sub : outerSheet c u '' cut ⊆ M) (ha : 0 < α) (ha1 : α < 1) (hB : 0 ≤ B) (hr : 0 < r) (hl : 0 < l)
    (hK : 1 ≤ K) (hx : x ∈ upperHalf (Real.artanh c))
    (reg : ∀ y ∈ upperHalf (Real.artanh c) ∩ closedBall x r, ContDiffAt ℝ 2 f y ∧
      (∀ᶠ z in 𝓝[upperHalf (Real.artanh c)] y, u (cylinderPoint (Real.artanh c) z) = f z) ∧
      cut ∈ 𝓝 (cylinderPoint (Real.artanh c) y) ∧
      outerSheet c u '' cut ∈ 𝓝[M] (outerSheet c u (cylinderPoint (Real.artanh c) y)))
    (hK₁ : 1 ≤ K₁) (hκ : κ*(4*K^2*K₁) < 1) (hκ0 : 0 ≤ κ)
    (hR : 0 < R (outerSheet c u (cylinderPoint (Real.artanh c) x)))
    (hRr : R (outerSheet c u (cylinderPoint (Real.artanh c) x)) ≤ K₁*(l*r))
    (lip : ∀ y ∈ upperHalf (Real.artanh c) ∩ closedBall x r,
      |R (outerSheet c u (cylinderPoint (Real.artanh c) x))-R (outerSheet c u (cylinderPoint (Real.artanh c) y))| ≤
        K₁*(‖outerSheet c u (cylinderPoint (Real.artanh c) x)-
          outerSheet c u (cylinderPoint (Real.artanh c) y)‖+l*dist x y)) :
    sourceBoundAt M (R (outerSheet c u (cylinderPoint (Real.artanh c) x))) α κ
      (4*K^2*K₁*(3*(4*K*K₁)^2*B))
      (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X)
      (outerSheet c u (cylinderPoint (Real.artanh c) x)) := by
  let D := upperHalf (Real.artanh c)
  let T := D ∩ closedBall x r
  let Φ := auxSheet c f
  obtain ⟨g₁,g₂,g₃,g₄⟩ := est
  have eq (y : Plane) (hy : y ∈ T) : ∀ᶠ z in 𝓝[D] y, Φ z = outerSheet c u (cylinderPoint (Real.artanh c) z) := by
    filter_upwards [(reg y hy).2.1,self_mem_nhdsWithin] with z h₁ h₂
    exact (outerSheet_lift u f h₂ h₁).symm
  have eq₀ (y : Plane) (hy : y ∈ T) : Φ y = outerSheet c u (cylinderPoint (Real.artanh c) y) :=
    (eq y hy).self_of_nhdsWithin hy.1
  have hxT : x ∈ T := ⟨hx,mem_closedBall_self hr.le⟩
  have ex := (eq₀ x hxT).symm
  rw [ex] at hR hRr ⊢
  have K0 : 0 < K := by linarith
  have K10 : 0 < K₁ := by linarith
  have big : 1 ≤ K*K₁ := one_le_mul_of_one_le_of_one_le hK hK₁
  refine chart_source_bound (Φ := Φ) (n := fun y => referenceNormal c f y.1 y.2) (D := D)
    (r := r) (r₁ := l*r) (m := l/K) (K := 4*K*K₁) (L := 4*K^2*K₁) hν hH (upperHalf_closed _)
    (upperHalf_convex _) (upperHalf_fat _) hx hr (by positivity) (by positivity) ?_ (le_of_eq ?_) hκ hκ0
    ha ha1 hB ?_ ?_ ?_ ?_ hR ?_ ?_
  · have h := one_le_mul_of_one_le_of_one_le hK big
    linarith [show 4*K^2*K₁ = 4*(K*(K*K₁)) by ring]
  · field_simp
  · intro y hy
    refine (referenceNormal_continuousAt hc hc1 (reg y hy).1 fun h => ?_).continuousWithinAt
    have := (g₁ y hy).2.2.2
    rw [h,inner_zero_right] at this
    exact lt_irrefl _ this
  · intro y hy
    obtain ⟨_,h₁,h₂,h₃⟩ := g₁ y hy
    exact ⟨h₁,injective_of_detJet h₁ h₂,h₂,h₃⟩
  · intro y hy
    exact sheet_nhds emb hy.1 (reg y hy).2.2.1 sub (reg y hy).2.2.2 (eq y hy)
  · intro y hy
    exact (g₂ x hxT y hy).1
  · intro y hy
    have h := lip y hy
    rw [ex,← eq₀ y hy] at h
    have h₁ := (g₂ x hxT y hy).2
    have h₂ : dist x y ≤ r := mem_closedBall'.mp hy.2
    have d0 : 0 ≤ l*dist x y := mul_nonneg hl.le dist_nonneg
    have h₃ : |R (Φ x)-R (Φ y)| ≤ 2*K*K₁*(l*dist x y) := by
      refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) K10.le).trans ?_)
      have := mul_le_mul_of_nonneg_right hK (mul_nonneg K10.le d0)
      linarith
    have h₄ : 2*K*K₁*(l*dist x y) ≤ 2*K*K₁*(l*r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hl.le) (by positivity)
    have h₅ : K₁*(l*r) ≤ K*K₁*(l*r) := by
      have := mul_le_mul_of_nonneg_right hK (show 0 ≤ K₁*(l*r) by positivity)
      linarith
    have h₆ : 0 ≤ K*K₁*(l*dist x y) := by positivity
    have h₇ := abs_le.mp h₃
    have h₈ : 0 ≤ K*K₁*(l*r) := by positivity
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,h₃.trans ?_⟩
    have : 4*K*K₁*(l*r)*(dist x y/r) = 4*(K*K₁*(l*dist x y)) := by field_simp
    rw [this]
    linarith
  · intro F y hy
    exact ⟨g₃ y hy,g₄ x hxT y hy⟩

end SteklovLean.Realization.Finite.StackOuter
