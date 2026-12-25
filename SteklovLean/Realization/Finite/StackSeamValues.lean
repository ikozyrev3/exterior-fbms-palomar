module

public import SteklovLean.Realization.Finite.StackSeamSheet

@[expose] public section

/-!
# The mean curvature on the sheet at the seam

The estimates of the sheet in the coordinates `(t,θ)` give a bound and a Hölder bound for `ρ² H` in the horizontal
coordinates of the bridge chart, on the closed half ring `4ρ ≤ |y| ≤ 9ρ/2`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The estimates of `wallBound` on a closed half ball. -/
theorem wall_ball {α ρ₀ κ₀ τ B r : ℝ} {J : Type} {v : J → ℝ} {f : Plane → ℝ} (est : wallBound α ρ₀ κ₀ τ B v f)
    (hr : 0 < r) (hr1 : r ≤ 1/2) (hrρ : 2*r ≤ ρ₀) (hrτ : κ₀*τ ≤ r^2) {x : Plane} (hx : x ∈ upperHalf T₀)
    (reg : ∀ y ∈ upperHalf T₀ ∩ closedBall x r, y ∈ wallRegion v r ∧ ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4) :
    (∀ y ∈ upperHalf T₀ ∩ closedBall x r, ContDiffAt ℝ 2 (auxSheet (4/5) f) y ∧
      0 < detJet (jet (referenceNormal (4/5) f y.1 y.2) (auxSheet (4/5) f) y.1 y.2 1) ∧
      0 < ⟪oriented (jet (referenceNormal (4/5) f y.1 y.2) (auxSheet (4/5) f) y.1 y.2 1),
        referenceNormal (4/5) f y.1 y.2⟫) ∧
    (∀ y ∈ upperHalf T₀ ∩ closedBall x r, ∀ z ∈ upperHalf T₀ ∩ closedBall x r,
      ‖auxSheet (4/5) f y-auxSheet (4/5) f z‖ ≤ 13*dist y z) ∧
    (∀ y ∈ upperHalf T₀ ∩ closedBall x r, |auxSource (4/5) f y.1 y.2 r| ≤ B) ∧
    ∀ y ∈ upperHalf T₀ ∩ closedBall x r, ∀ z ∈ upperHalf T₀ ∩ closedBall x r,
      |auxSource (4/5) f y.1 y.2 r-auxSource (4/5) f z.1 z.2 r| ≤ B*(dist y z/r)^α := by
  let T := upperHalf T₀ ∩ closedBall x r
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
    (fun y hy => (reg y hy).1) (fun y hy => (reg y hy).2)
  obtain ⟨p₁,p₂⟩ := patch_values g₃ g₄
  refine ⟨fun y hy => ?_,fun y hy z hz => (g₂ y hy z hz).2,p₁,p₂⟩
  obtain ⟨_,h₁,h₂,h₃⟩ := g₁ y hy
  exact ⟨h₁,h₂,h₃⟩

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
  {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ : ℝ} {u : ℕ → stackCylinder → ℝ}
  {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ} {j : stackMarks ell N k} {g : Plane → stackCylinder}

/-- The lift of a point of the cylinder near the angle `θ`. -/
def markLift (θ : Real.Angle) (q : stackCylinder) : Plane := ((q.1 : ℝ),θ.toReal+(collarLift θ q).2)

theorem markLift_mem (θ : Real.Angle) (q : stackCylinder) : markLift θ q ∈ upperHalf T₀ := q.1.2

theorem markLift_point (θ : Real.Angle) (q : stackCylinder) : cylinderPoint T₀ (markLift θ q) = q := by
  rw [cylinderPoint_eq (markLift_mem θ q)]
  refine Prod.ext rfl ?_
  change ((θ.toReal+Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ)) : ℝ) : Real.Angle) = q.2
  rw [Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  exact add_sub_cancel (G := AddCircle (2*Real.pi)) _ _

theorem markLift_dist (θ : Real.Angle) {q q' : stackCylinder} (hq : ‖collarLift θ q‖ < 1)
    (hq' : ‖collarLift θ q'‖ < 1) : dist (markLift θ q) (markLift θ q') ≤ collarMetric q q' := by
  let x := Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))
  let y := Real.Angle.toReal (q'.2-(show AddCircle (2*Real.pi) from θ))
  have hx : |x| < 1 := (norm_snd_le (collarLift θ q)).trans_lt hq
  have hy : |y| < 1 := (norm_snd_le (collarLift θ q')).trans_lt hq'
  have he : ((y-x : ℝ) : Real.Angle) = q'.2-q.2 := by
    rw [Real.Angle.coe_sub,show (x : Real.Angle) = q.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,
      show (y : Real.Angle) = q'.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,sub_sub_sub_cancel_right]
  have ht : Real.Angle.toReal (q'.2-q.2) = y-x := by
    rw [← he,Real.Angle.toReal_coe_eq_self_iff]
    constructor <;> linarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2,(abs_lt.mp hy).1,(abs_lt.mp hy).2,Real.pi_gt_three]
  unfold collarMetric
  rw [ht,dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |(q'.1 : ℝ)-q.1| |(θ.toReal+y)-(θ.toReal+x)| ≤ _
  rw [add_sub_add_left_eq_sub]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- The balls of radius `ρ/200` around the lifted points are in the region of the estimates. -/
theorem seamSection.region (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {y : Plane} (hy : y ∈ seamRing ρ) (θ : Real.Angle) :
    ∀ x ∈ upperHalf T₀ ∩ closedBall (markLift θ (g y)) (ρ/200),
      x ∈ wallRegion (markAngle (ell := ell) (k := k) a) (ρ/200) ∧ ‖annulusPosition (4/5) x.1 x.2‖ ≤ 4 := by
  intro z hz
  set x := markLift θ (g y) with ex
  have hx : x ∈ upperHalf T₀ := markLift_mem θ (g y)
  have d : dist x z ≤ ρ/200 := mem_closedBall'.mp hz.2
  have pq : annulusPosition (4/5) x.1 x.2 = annulusCylinderPosition (4/5) (g y) := by
    rw [← markLift_point θ (g y),← ex,cylinderPoint_eq hx]
    exact (annulusCylinderPosition_coe _ _ _).symm
  have px : ‖annulusPosition (4/5) x.1 x.2‖ ≤ 3 := by
    rw [pq]; exact mark_position H (j := j) hρ1 (by linarith [S.close y hy])
  have c := (annulus_chord_upper stack_neck hx hz.1 (by linarith) (by linarith)).2
  refine ⟨⟨hz.1,fun l => ?_⟩,?_⟩
  · have h₁ := (S.low H hρ hy l).le.trans (centre_separation _ (g y) (by rw [← pq]; linarith))
    have h₂ := angleChord_lift_lipschitz (-markAngle a l+x.2) (-markAngle a l+z.2)
    have e : ((-markAngle a l+x.2 : ℝ) : Real.Angle) =
        ((HSub.hSub (α := AddCircle (2*Real.pi)) (β := AddCircle (2*Real.pi)) (g y).2 (a l.1.val.val l.2)) :
          Real.Angle) := by
      have e₂ : ((x.2 : ℝ) : Real.Angle) = (g y).2 := by
        have := congrArg Prod.snd (markLift_point θ (g y))
        exact this
      rw [Real.Angle.coe_add,Real.Angle.coe_neg,e₂]
      change -((Real.Angle.toReal (a l.1.val.val l.2) : ℝ) : Real.Angle)+_ = _
      rw [Real.Angle.coe_toReal]
      exact neg_add_eq_sub (α := AddCircle (2*Real.pi)) _ _
    have h₃ : |x.1-z.1| ≤ dist x z := by rw [← Real.dist_eq]; exact le_max_left _ _
    have h₄ : |x.2-z.2| ≤ dist x z := by rw [← Real.dist_eq]; exact le_max_right _ _
    rw [e,add_sub_add_left_eq_sub] at h₂
    have h₅ := (abs_le.mp h₂).2
    have h₆ := (abs_le.mp h₃).2
    change 2*ρ ≤ 9*(x.1-T₀+_) at h₁
    linarith
  · have := norm_le_norm_sub_add (annulusPosition (4/5) z.1 z.2) (annulusPosition (4/5) x.1 x.2)
    rw [norm_sub_rev] at this
    linarith

/-- Division by `Ω` in a local Hölder estimate. -/
theorem omega_divide : ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ExteriorAmbient} {h h' B t α : ℝ}, 0 ≤ B → 0 ≤ t → t ≤ 1 →
    0 < α → α < 1 → ‖X-Y‖ ≤ 13*t → |Ω X*h| ≤ B → |Ω Y*h'| ≤ B → |Ω X*h-Ω Y*h'| ≤ B*t^α →
    |h| ≤ C*B ∧ |h-h'| ≤ C*B*t^α := by
  obtain ⟨LΩ,hLΩ,lipΩ⟩ := omega_lipschitz
  obtain ⟨K₀,hK₀,cmp⟩ := omega_comparison
  have w0 : 0 < Ω 0 := articleSectionTwoAuxiliaryAmbientOmega_pos _
  let c := K₀/Ω 0
  have hc : 0 < c := by positivity
  have low (X : ExteriorAmbient) : 1 ≤ c*Ω X := by
    have := (cmp 0 X).2
    unfold c
    rw [div_mul_eq_mul_div,le_div_iff₀ w0]
    linarith
  have div (X : ExteriorAmbient) (s : ℝ) : |s| ≤ c*|Ω X*s| := by
    rw [abs_mul,abs_of_pos (articleSectionTwoAuxiliaryAmbientOmega_pos X),← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) (low X)
  refine ⟨c+c*(1+LΩ*13*c),by positivity,?_⟩
  intro X Y h h' B t α hB t0 t1 ha ha1 hd h₁ h₂ h₃
  have tp : t ≤ t^α := by
    calc t = t^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' t0 t1 ha.le ha1.le
  have p0 : 0 ≤ t^α := Real.rpow_nonneg t0 α
  have b₁ : |h| ≤ c*B := (div X h).trans (mul_le_mul_of_nonneg_left h₁ hc.le)
  have b₂ : |h'| ≤ c*B := (div Y h').trans (mul_le_mul_of_nonneg_left h₂ hc.le)
  have r₁ : 0 ≤ c*(1+LΩ*13*c)*B := by positivity
  refine ⟨b₁.trans (by linarith),?_⟩
  have e : Ω X*(h-h') = (Ω X*h-Ω Y*h')-(Ω X-Ω Y)*h' := by ring
  have b₃ : |(Ω X-Ω Y)*h'| ≤ LΩ*(13*t^α)*(c*B) := by
    rw [abs_mul]
    exact mul_le_mul ((lipΩ X Y).trans (mul_le_mul_of_nonneg_left (hd.trans (by linarith)) hLΩ)) b₂
      (abs_nonneg _) (by positivity)
  have b₄ : |Ω X*(h-h')| ≤ (1+LΩ*13*c)*B*t^α := by
    rw [e]
    exact (abs_sub _ _).trans ((add_le_add h₃ b₃).trans (le_of_eq (by ring)))
  have r₂ : 0 ≤ c*B*t^α := by positivity
  calc |h-h'| ≤ c*((1+LΩ*13*c)*B*t^α) := (div X _).trans (mul_le_mul_of_nonneg_left b₄ hc.le)
    _ ≤ _ := by linarith

theorem seamRing_lift (S : seamSection a o p ell ρ u k j g) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {y : Plane}
    (hy : y ∈ seamRing ρ) : ‖collarLift (a j.1.val.val j.2) (g y)‖ < 1 := by
  have h := collarLift_le_distance stack_neck (a j.1.val.val j.2) (g y)
  have h' := S.close y hy
  change _ ≤ 24*centreDistance (stackCentre a j) (g y) at h
  linarith

/-- **The curvature on the sheet over the closed half ring.** -/
theorem seam_values {α ρ₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hρ₀ : 0 < ρ₀) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ : ℝ}
      {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ} {j : stackMarks ell N k}
      {g : Plane → stackCylinder},
      0 < ρ → ρ ≤ ε → ζ ≤ 1/4 → sheetSetting a o p ell ρ ζ u D k → seamSection a o p ell ρ u k j g →
      ∀ {b B : ℝ} {w : stackMarks ell N k → ℝ}, 0 ≤ B →
        wallBound α ρ₀ (1/40000) (ρ^2) B (markAngle (ell := ell) (k := k) a)
          (wallField b (markAngle (ell := ell) (k := k) a) w) →
        (∀ r : ℝ, 0 < r → ∀ (x : Plane) (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) r),
          u k (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) =
            wallField b (markAngle (ell := ell) (k := k) a) w x) →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (stackSurface a o p ell ρ u D) ν →
        (∀ X ∈ stackSurface a o p ell ρ u D, curvatureAt (stackSurface a o p ell ρ u D) (ν X) X (H X)) →
        ContinuousOn (fun y => outerSheet (4/5) (u k) (g y)) (seamRing ρ) ∧
        (∀ y ∈ seamRing ρ, outerSheet (4/5) (u k) (g y) ∈ stackSurface a o p ell ρ u D) ∧
        ∀ y ∈ seamRing ρ, |ρ^2*H (outerSheet (4/5) (u k) (g y))| ≤ C*B ∧ ∀ z ∈ seamRing ρ,
          |ρ^2*H (outerSheet (4/5) (u k) (g y))-ρ^2*H (outerSheet (4/5) (u k) (g z))| ≤
            C*B*(800/ρ*dist y z)^α := by
  obtain ⟨C,hC,dv⟩ := omega_divide
  refine ⟨40000*(2*C),min (1/400) ρ₀,by positivity,by positivity,?_⟩
  intro N a o p ell ρ ζ u D k j g hρ hρε hζ set S b B w hB est val ν H hν hH
  have hρ1 : ρ ≤ 1/400 := hρε.trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₀ := hρε.trans (min_le_right _ _)
  let W := stackSurface a o p ell ρ u D
  let f := wallField b (markAngle (ell := ell) (k := k) a) w
  let Φ := auxSheet (4/5) f
  let θ := a j.1.val.val j.2
  let l : Plane → Plane := fun y => markLift θ (g y)
  let Ψ : Plane → ExteriorAmbient := fun y => outerSheet (4/5) (u k) (g y)
  let r := ρ/200
  have hr : 0 < r := by unfold r; positivity
  have memW (y : Plane) (hy : y ∈ seamRing ρ) : Ψ y ∈ W :=
    .inl (mem_iUnion.mpr ⟨⟨k,set.mem⟩,mem_image_of_mem _ (S.cut set hρ hy)⟩)
  have cΨ : ContinuousOn Ψ (seamRing ρ) := set.loc.cont.comp (S.continuousOn set hρ) S.base
  have ld (y : Plane) (hy : y ∈ seamRing ρ) (z : Plane) (hz : z ∈ seamRing ρ) : dist (l y) (l z) ≤ 4*dist y z :=
    (markLift_dist θ (seamRing_lift S hρ hρ1 hy) (seamRing_lift S hρ hρ1 hz)).trans (S.metric set hρ hy hz)
  have eq {e : ℝ} (he : 0 < e) (x : Plane) (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) e) :
      Φ x = outerSheet (4/5) (u k) (cylinderPoint T₀ x) := by
    rw [cylinderPoint_eq hx.1]
    exact (outerSheet_planar (u k) f x hx.1 (val e he x hx)).symm
  have regn (y : Plane) (hy : y ∈ seamRing ρ) := S.region set hρ hρ1 hy θ
  have self (y : Plane) : l y ∈ upperHalf T₀ ∩ closedBall (l y) r :=
    ⟨markLift_mem θ (g y),mem_closedBall_self hr.le⟩
  have eΨ (y : Plane) (hy : y ∈ seamRing ρ) : Φ (l y) = Ψ y := by
    rw [eq hr (l y) (regn y hy _ (self y)).1]
    change outerSheet (4/5) (u k) (cylinderPoint T₀ (markLift θ (g y))) = _
    rw [markLift_point]
  have data (y : Plane) (hy : y ∈ seamRing ρ) := wall_ball est hr (by unfold r; linarith)
    (by unfold r; linarith) (le_of_eq (by unfold r; ring)) (markLift_mem θ (g y)) (regn y hy)
  -- one sign on the open ring
  let O := openRing (4*ρ) (9/2*ρ)
  have h4 : 0 < 4*ρ := by positivity
  obtain ⟨pre,clo⟩ := ring_ray h4 (by linarith : 4*ρ < 9/2*ρ)
  have sub : O ⊆ seamRing ρ := fun y hy => ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  have cl : ContinuousOn l (seamRing ρ) := by
    have : LipschitzOnWith 4 l (seamRing ρ) := LipschitzOnWith.of_dist_le_mul fun y hy z hz => ld y hy z hz
    exact this.continuousOn
  have sm (y : Plane) (hy : y ∈ seamRing ρ) : ContDiffAt ℝ 2 f (l y) :=
    (wallField_solution b _ w hr (by unfold r; linarith) (regn y hy _ (self y)).1).1.of_le (by simp)
  obtain ⟨σ,hσ,sgn⟩ := curvature_in_chart (Φ := Φ) (n := fun x => referenceNormal (4/5) f x.1 x.2)
    (D := upperHalf T₀) (T := l '' O) hν hH (upperHalf_convex T₀) (upperHalf_fat T₀)
    (pre.image l (cl.mono sub)) (by rintro _ ⟨y,_,rfl⟩; exact markLift_mem θ (g y))
    (by
      rintro _ ⟨y,hy,rfl⟩
      refine (referenceNormal_continuousAt (by norm_num) (by norm_num) (sm y (sub hy)) fun h => ?_).continuousWithinAt
      have := ((data y (sub hy)).1 _ (self y)).2.2
      rw [h,inner_zero_right] at this
      exact lt_irrefl _ this)
    (by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨h₁,h₂,h₃⟩ := (data y (sub hy)).1 _ (self y)
      exact ⟨h₁,injective_of_detJet h₁ h₂,h₂,h₃⟩)
    (by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨n₁,n₂⟩ := S.nhds set hζ hρ hρ1 (sub hy) hy.2.1
      have ep : cylinderPoint T₀ (l y) = g y := markLift_point θ (g y)
      refine sheet_nhds set.embedding (markLift_mem θ (g y)) (by rw [ep]; exact n₁)
        (fun Y hY => .inl (mem_iUnion.mpr ⟨⟨k,set.mem⟩,hY⟩)) (by rw [ep]; exact n₂) ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (l y) hr)] with z h₁ h₂
      exact eq hr z (regn y (sub hy) z ⟨h₁,h₂⟩).1)
  have vs (y : Plane) (hy : y ∈ O) : Ω (Ψ y)*(r^2*H (Ψ y)) = σ*auxSource (4/5) f (l y).1 (l y).2 r := by
    have := sgn (l y) (mem_image_of_mem _ hy)
    rw [eΨ y (sub hy)] at this
    rw [this,← eΨ y (sub hy)]
    unfold auxSource
    ring
  have b₀ (y : Plane) (hy : y ∈ O) : |Ω (Ψ y)*(r^2*H (Ψ y))| ≤ B := by
    rw [vs y hy,abs_mul,hσ,one_mul]
    exact (data y (sub hy)).2.2.1 _ (self y)
  have one (y : Plane) (hy : y ∈ O) : |r^2*H (Ψ y)| ≤ C*B :=
    (dv (Y := Ψ y) (h' := r^2*H (Ψ y)) (t := 0) hB le_rfl zero_le_one ha ha1 (by simp) (b₀ y hy) (b₀ y hy)
      (by rw [sub_self,abs_zero,Real.zero_rpow ha.ne',mul_zero])).1
  have CB : 0 ≤ C*B := by positivity
  have two (y : Plane) (hy : y ∈ O) (z : Plane) (hz : z ∈ O) :
      |r^2*H (Ψ y)-r^2*H (Ψ z)| ≤ 2*(C*B)*(800/ρ*dist y z)^α := by
    set t := dist (l y) (l z)/r with ht
    have t0 : 0 ≤ t := by positivity
    have tl : t ≤ 800/ρ*dist y z := by
      rw [ht,div_le_iff₀ hr]
      refine (ld y (sub hy) z (sub hz)).trans (le_of_eq ?_)
      unfold r
      field_simp
      ring
    have tα := Real.rpow_le_rpow t0 tl ha.le
    have p0 : 0 ≤ t^α := Real.rpow_nonneg t0 α
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tα (by positivity))
    rcases le_total t 1 with t1 | t1
    · have mz : l z ∈ upperHalf T₀ ∩ closedBall (l y) r :=
        ⟨markLift_mem θ (g z),mem_closedBall'.mpr ((div_le_one hr).mp t1)⟩
      have h₁ : ‖Ψ y-Ψ z‖ ≤ 13*t := by
        rw [← eΨ y (sub hy),← eΨ z (sub hz)]
        refine ((data y (sub hy)).2.1 _ (self y) _ mz).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [ht,le_div_iff₀ hr]
        exact mul_le_of_le_one_right dist_nonneg (by unfold r; linarith)
      have h₂ := (dv hB t0 t1 ha ha1 h₁ (b₀ y hy) (b₀ z hz) (by
        rw [vs y hy,vs z hz,← mul_sub,abs_mul,hσ,one_mul]
        exact (data y (sub hy)).2.2.2 _ (self y) _ mz)).2
      have : 0 ≤ C*B*t^α := by positivity
      linarith
    · have h₁ : 1 ≤ t^α := Real.one_le_rpow t1 ha.le
      calc _ ≤ C*B+C*B := (abs_sub _ _).trans (add_le_add (one y hy) (one z hz))
        _ = 2*(C*B)*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  refine ⟨cΨ,memW,?_⟩
  have cu : ContinuousOn (fun y => ρ^2*H (Ψ y)) (halfRing (4*ρ) (9/2*ρ)) :=
    continuousOn_const.mul ((curvature_continuous hν hH).comp cΨ memW)
  have er (h : ℝ) : ρ^2*h = 40000*(r^2*h) := by unfold r; ring
  refine pair_closure ha sub clo cu fun y hy => ⟨?_,fun z hz => ?_⟩
  · rw [er,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 40000)]
    have := one y hy
    linarith
  · rw [er,er (H (Ψ z)),← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 40000)]
    exact (mul_le_mul_of_nonneg_left (two y hy z hz) (by norm_num)).trans (le_of_eq (by ring))

end SteklovLean.Realization.Finite.StackOuter
