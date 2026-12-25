module

public import SteklovLean.Realization.Finite.ChartSource
public import SteklovLean.Realization.Finite.SheetNhds
public import SteklovLean.Realization.Finite.StackSheetSource

@[expose] public section

/-!
# The source norm of the surface at a point of an outer sheet

`sheet_source_at` applies `chart_source_bound` to the lifted map of a sheet: the estimates of
`wallBound` on the closed half-ball `{t ≥ t₀} ∩ {|y-x| ≤ r}` give the bound for `Ω R² H` on the patch of the
surface at the image point.
-/

noncomputable section
open Set Filter Metric Topology
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- Pointwise form of a scaled norm of order zero. -/
theorem patch_values {S : Set Plane} {u : Plane → ℝ} {a r M : ℝ} (hm : MemScaledHolder S 0 a r u)
    (hb : scaledHolderNorm S 0 a r u ≤ M) :
    (∀ x ∈ S, |u x| ≤ M) ∧ ∀ x ∈ S, ∀ y ∈ S, |u x-u y| ≤ M*(dist x y/r)^a := by
  have hr := hm.2.2.1
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hb
  have h := ENNReal.ofReal_le_ofReal hb
  rw [scaledHolderNorm,ENNReal.ofReal_toReal hm.2.2.2.2.ne,eScaledHolderNorm_zero_order] at h
  constructor
  · intro x hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp
      ((ofReal_norm_le_eSupNormOn S u x hx).trans ((le_add_right le_rfl).trans h))
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    rw [sub_self,abs_zero]
    positivity
  have pr : 0 < r^a := Real.rpow_pos_of_pos hr a
  have pd : 0 < dist x y^a := Real.rpow_pos_of_pos (dist_pos.mpr hxy) a
  have h₁ : r^a*(‖u x-u y‖/dist x y^a) ≤ M := by
    refine (ENNReal.ofReal_le_ofReal_iff hM).mp ?_
    rw [ENNReal.ofReal_mul pr.le]
    exact (mul_le_mul_right (ofReal_holderQuotient_le S a u x y hx hy) _).trans
      ((le_add_left le_rfl).trans h)
  rw [Real.div_rpow dist_nonneg hr.le,← mul_div_assoc,le_div_iff₀ pr]
  rw [← mul_div_assoc,div_le_iff₀ pd,Real.norm_eq_abs] at h₁
  linarith

/-- The reference normal is continuous where the height is smooth and the normal is not zero. -/
theorem referenceNormal_continuousAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {f : Plane → ℝ} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) (h : referenceNormal c f x.1 x.2 ≠ 0) :
    ContinuousAt (fun y : Plane => referenceNormal c f y.1 y.2) x := by
  have vec {g₀ g₁ g₂ : Plane → ℝ} (h₀ : Continuous g₀) (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
      Continuous fun y => (WithLp.toLp 2 ![g₀ y,g₁ y,g₂ y] : ExteriorAmbient) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have hn := neckScale_pos hc hc1
  have rad : Continuous fun y : Plane => annulusRadius c y.1 := by
    unfold annulusRadius
    exact continuous_const.mul (Real.continuous_cosh.comp continuous_fst)
  have ch : Continuous fun y : Plane => (Real.cosh y.1)⁻¹ :=
    (Real.continuous_cosh.comp continuous_fst).inv₀ fun y => (Real.cosh_pos _).ne'
  have co : Continuous fun y : Plane => Real.cos y.2 := Real.continuous_cos.comp continuous_snd
  have si : Continuous fun y : Plane => Real.sin y.2 := Real.continuous_sin.comp continuous_snd
  have sh : Continuous fun y : Plane => Real.sinh y.1 := Real.continuous_sinh.comp continuous_fst
  have th : Continuous fun y : Plane => Real.tanh y.1 := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact sh.div (Real.continuous_cosh.comp continuous_fst) fun y => (Real.cosh_pos _).ne'
  have v₁ : Continuous fun y : Plane => annulusNormal y.1 y.2 :=
    vec (ch.neg.mul co) (ch.neg.mul si) th
  have v₂ : Continuous fun y : Plane => annulusTimeVector c y.1 y.2 :=
    vec ((continuous_const.mul sh).mul co) ((continuous_const.mul sh).mul si) continuous_const
  have v₃ : Continuous fun y : Plane => annulusAngleVector c y.1 y.2 :=
    vec (rad.neg.mul si) (rad.mul co) continuous_const
  have cu : Continuous fun y : Plane => curvature c y.1 := by
    unfold curvature
    exact continuous_const.div (rad.pow 2) fun y => (pow_pos (annulusRadius_pos hc hc1 _) 2).ne'
  have w : ContinuousAt (fun y : Plane => f (y.1,y.2)*curvature c y.1) x :=
    hf.continuousAt.mul cu.continuousAt
  have df : ContinuousAt (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).continuousAt
  have p (v : Plane) : ContinuousAt (fun y : Plane => fderiv ℝ f (y.1,y.2) v) x :=
    df.clm_apply continuousAt_const
  have area : ContinuousAt (fun y : Plane => areaNormal c y.1 y.2 (f (y.1,y.2)*curvature c y.1)
      (fderiv ℝ f (y.1,y.2) (1,0)) (fderiv ℝ f (y.1,y.2) (0,1))) x := by
    unfold areaNormal
    exact ((((rad.pow 2).continuousAt.mul (continuousAt_const.sub (w.pow 2))).smul v₁.continuousAt).sub
      (((p _).mul (continuousAt_const.sub w)).smul v₂.continuousAt)).sub
      (((p _).mul (continuousAt_const.add w)).smul v₃.continuousAt)
  refine (area.norm.inv₀ ?_).smul area
  intro h0
  refine h ?_
  change ‖areaNormal c x.1 x.2 _ _ _‖⁻¹ • areaNormal c x.1 x.2 _ _ _ = 0
  rw [h0,inv_zero,zero_smul]

/-- **The surface at a point of an outer sheet.** -/
theorem sheet_source_at {α ρ₀ κ₀ τ B K₁ κ r : ℝ} {J : Type} [Fintype J] {b : ℝ} {v w : J → ℝ}
    {u : stackCylinder → ℝ}
    (est : wallBound α ρ₀ κ₀ τ B v (wallField b v w))
    (val : ∀ r : ℝ, 0 < r → ∀ (x : Plane) (hx : x ∈ wallRegion v r),
      u (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) = wallField b v w x)
    {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ}
    (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    {cut : Set stackCylinder} (emb : IsEmbedding (cut.domRestrict (outerSheet (4/5) u)))
    (sub : outerSheet (4/5) u '' cut ⊆ M) (ha : 0 < α) (ha1 : α < 1) (hB : 0 ≤ B) (hr : 0 < r)
    (hr1 : r ≤ 1/2) (hrρ : 2*r ≤ ρ₀) (hrτ : κ₀*τ ≤ r^2) {x : Plane} (hx : x ∈ upperHalf T₀)
    (reg : ∀ y ∈ upperHalf T₀ ∩ closedBall x r, y ∈ wallRegion v r ∧
      ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4 ∧ cut ∈ 𝓝 (cylinderPoint T₀ y) ∧
      outerSheet (4/5) u '' cut ∈ 𝓝[M] (outerSheet (4/5) u (cylinderPoint T₀ y)))
    (hK : 1 ≤ K₁) (hκ : κ*(512*K₁) < 1) (hκ0 : 0 ≤ κ)
    (hR : 0 < R (outerSheet (4/5) u (cylinderPoint T₀ x)))
    (hRr : R (outerSheet (4/5) u (cylinderPoint T₀ x)) ≤ K₁*r)
    (lip : ∀ y ∈ upperHalf T₀ ∩ closedBall x r,
      |R (outerSheet (4/5) u (cylinderPoint T₀ x))-R (outerSheet (4/5) u (cylinderPoint T₀ y))| ≤
        K₁*(‖outerSheet (4/5) u (cylinderPoint T₀ x)-outerSheet (4/5) u (cylinderPoint T₀ y)‖+
          dist x y)) :
    sourceBoundAt M (R (outerSheet (4/5) u (cylinderPoint T₀ x))) α κ (512*K₁*(3*(16*K₁)^2*B))
      (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X)
      (outerSheet (4/5) u (cylinderPoint T₀ x)) := by
  let D := upperHalf T₀
  let T := D ∩ closedBall x r
  let f := wallField b v w
  let Φ := auxSheet (4/5) f
  let S := interior T
  have hTv : Convex ℝ T := (upperHalf_convex T₀).inter (convex_closedBall x r)
  have ne : S.Nonempty := by
    refine ⟨(x.1+r/2,x.2),mem_interior.mpr ⟨{y | T₀ < y.1} ∩ ball x r,fun y h =>
      ⟨(show T₀ < y.1 from h.1).le,ball_subset_closedBall h.2⟩,
      (isOpen_lt continuous_const continuous_fst).inter isOpen_ball,?_,?_⟩⟩
    · change T₀ < x.1+r/2
      have : T₀ ≤ x.1 := hx
      linarith
    · rw [mem_ball,Prod.dist_eq]
      refine max_lt ?_ (by simpa using hr)
      change dist (x.1+r/2) x.1 < r
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith)]
      linarith
  have cl : T ⊆ closure S := by
    rw [hTv.closure_interior_eq_closure_of_nonempty_interior ne]
    exact subset_closure
  have diam : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ 2*r := fun y hy z hz => by
    have h₁ := mem_closedBall.mp (interior_subset hy).2
    have h₂ := mem_closedBall.mp (interior_subset hz).2
    linarith [dist_triangle_right y z x]
  obtain ⟨g₁,g₂,g₃,g₄⟩ := est r hr hr1 hrτ S T isOpen_interior hTv.interior diam
    (fun y hy z hz => (diam y hy z hz).trans hrρ) (fun y hy => (reg y (interior_subset hy)).1) cl
    (fun y hy => (reg y hy).1) (fun y hy => (reg y hy).2.1)
  obtain ⟨p₁,p₂⟩ := patch_values g₃ g₄
  -- the lifted map
  have eq {ε : ℝ} (hε : 0 < ε) (y : Plane) (hy : y ∈ wallRegion v ε) :
      Φ y = outerSheet (4/5) u (cylinderPoint T₀ y) := by
    rw [cylinderPoint_eq hy.1]
    exact (outerSheet_planar u f y hy.1 (val ε hε y hy)).symm
  have half : wallRegion v r ⊆ wallRegion v (r/2) := fun y hy =>
    ⟨hy.1,fun j => le_trans (by linarith) (hy.2 j)⟩
  have open' (y : Plane) (hy : y ∈ T) : ∀ᶠ z in 𝓝[D] y, z ∈ wallRegion v (r/2) := by
    have h : ∀ j, ∀ᶠ z : Plane in 𝓝 y, r/2 < z.1-T₀+angleChord ((-v j+z.2 : ℝ) : Real.Angle) := by
      intro j
      have c : Continuous fun z : Plane => z.1-T₀+angleChord ((-v j+z.2 : ℝ) : Real.Angle) :=
        (continuous_fst.sub continuous_const).add (angleChord_continuous.comp
          (Real.Angle.continuous_coe.comp (continuous_const.add continuous_snd)))
      exact c.continuousAt.eventually_const_lt (lt_of_lt_of_le (by linarith) ((reg y hy).1.2 j))
    filter_upwards [self_mem_nhdsWithin,(eventually_all.mpr h).filter_mono nhdsWithin_le_nhds]
      with z h₁ h₂ using ⟨h₁,fun j => (h₂ j).le⟩
  have hxT : x ∈ T := ⟨hx,mem_closedBall_self hr.le⟩
  have ex : outerSheet (4/5) u (cylinderPoint T₀ x) = Φ x := (eq hr x (reg x hxT).1).symm
  rw [ex] at hR hRr ⊢
  have smooth (y : Plane) (hy : y ∈ T) : ContDiffAt ℝ 2 f y :=
    (wallField_solution b v w hr (by linarith) (reg y hy).1).1.of_le (by simp)
  refine chart_source_bound (Φ := Φ) (n := fun y => referenceNormal (4/5) f y.1 y.2) (D := D)
    (r := r) (r₁ := r) (m := 1/32) (K := 16*K₁) (L := 512*K₁) hν hH (upperHalf_closed T₀) (upperHalf_convex T₀)
    (upperHalf_fat T₀) hx hr hr (by norm_num) (by linarith) (le_of_eq (by ring)) hκ hκ0 ha ha1 hB ?_ ?_ ?_ ?_
    hR ?_ ?_
  · intro y hy
    refine (referenceNormal_continuousAt (by norm_num) (by norm_num) (smooth y hy) fun h => ?_).continuousWithinAt
    have := (g₁ y hy).2.2.2
    rw [h,inner_zero_right] at this
    exact lt_irrefl _ this
  · intro y hy
    obtain ⟨_,h₁,h₂,h₃⟩ := g₁ y hy
    exact ⟨h₁,injective_of_detJet h₁ h₂,h₂,h₃⟩
  · intro y hy
    refine sheet_nhds emb hy.1 (reg y hy).2.2.1 sub (reg y hy).2.2.2 ?_
    filter_upwards [open' y hy] with z hz using eq (by linarith) z hz
  · intro y hy
    have := (g₂ x hxT y hy).1
    linarith
  · intro y hy
    have h := lip y hy
    rw [ex,← eq hr y (reg y hy).1] at h
    have h₁ := (g₂ x hxT y hy).2
    have h₂ : dist x y ≤ r := mem_closedBall'.mp hy.2
    have h₃ : |R (Φ x)-R (Φ y)| ≤ 14*K₁*dist x y := by
      refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) (by linarith)).trans (le_of_eq ?_))
      ring
    have h₄ : 14*K₁*dist x y ≤ 14*K₁*r := mul_le_mul_of_nonneg_left h₂ (by linarith)
    have h₅ : 0 ≤ K₁*r := by positivity
    have h₆ : 0 ≤ K₁*dist x y := by positivity
    have h₇ := abs_le.mp h₃
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,h₃.trans ?_⟩
    have : 16*K₁*r*(dist x y/r) = 16*K₁*dist x y := by field_simp
    rw [this]
    linarith
  · intro F y hy
    exact ⟨p₁ y hy,p₂ x hxT y hy⟩

end SteklovLean.Realization.Finite.StackOuter
