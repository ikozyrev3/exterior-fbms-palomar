module

public import SteklovLean.Realization.Flux.ClosedForm
public import SteklovLean.Realization.Flux.SheetRegion
public import SteklovLean.Realization.Flux.TailCircle

@[expose] public section

/-!
# The flux of a half bridge is a jump on its sheet

`sheet_closed`: the flux form of a Killing field on the corrected sheet is closed on the region outside the bridges, if the source vanishes
there. `bridge_jump`: the flux through a curve on the tail of a half bridge is the difference of the primitive at two points `l < r` of the
edge; outside the interval `(l,r)` the edge keeps away from the bridge.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "E3" => ExteriorAmbient
local notation "T₀" => Real.artanh (4/5 : ℝ)

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ e : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

/-- The sheet over the half plane of `(t,θ)`. -/
def sheetMap (f : stackCylinder → ℝ) (y : Plane) : E3 := outerSheet (4/5) f (cylinderPoint T₀ y)

/-- The circles far from the marks belong to the region. -/
theorem region_level (hρ1 : ρ ≤ 1/400) {f : stackCylinder → ℝ} {T : ℝ} (hT : T₀+1 ≤ T) (θ : ℝ) :
    ((T,θ) : Plane) ∈ sheetRegion a o p ell ρ k f := by
  refine ⟨by change T₀ ≤ T; linarith,fun t ht j => ?_⟩
  have h : 1/8 ≤ centreDistance (stackCentre a j) (cylinderPoint T₀ (t,θ)) :=
    end_distance _ ((hT.trans ht).trans (le_max_right _ _))
  exact ⟨by linarith,fun h' => by linarith⟩

variable {β : Phase × ℝ → Phase} {ν : E3 → E3} {R w : E3 → ℝ}

/-- **The flux form is closed on the region.** -/
theorem sheet_closed (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)))
    (g : smallGraph (stackSurface a o p ell ρ u D) β ν R w) (hR : ∀ X ∈ stackSurface a o p ell ρ u D, 0 < R X) {q : E3 → ℝ}
    (eq : sourceEq (stackSurface a o p ell ρ u D) β ν R w q) (q0 : ∀ x ∈ stackCut a o p ell ρ k (u k), q (outerSheet (4/5) (u k) x) = 0)
    {K : E3 → E3} (hK : killing K) (T : ℝ) :
    closedForm (sheetRegion a o p ell ρ k (u k)) (edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) (0,1))
      (edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) (1,0)) T := by
  have uD : UniqueDiffOn ℝ (upperHalf T₀) := uniqueDiffOn_convex (upperHalf_convex _) (upperHalf_fat _)
  have ch {x : Plane} (hx : x ∈ sheetRegion a o p ell ρ k (u k)) :
      chartedAt (stackSurface a o p ell ρ u D) (sheetMap (u k)) (upperHalf T₀) x := sheetSetting.region_charted H hζ hρ hρ1 ext hx
  have cont (v : Plane) : ContinuousOn (edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) v) (sheetRegion a o p ell ρ k (u k)) :=
    fun x hx => by
      obtain ⟨r,i,-⟩ := g.at (ch hx)
      exact (edgeForm_continuous hK uD hx.1 r i v).mono fun y hy => hy.1
  refine ⟨fun x hx t ht => sheetRegion_up hx ht,cont _,cont _,fun t θ₁ θ₂ ht hθ sub => ?_⟩
  exact g.rectangle hR eq hK uD ht hθ (fun x hx => (sub hx).1) fun x hx =>
    ⟨ch (sub hx),q0 _ (sheetSetting.region_mem H hζ hρ hρ1 (sub hx))⟩

/-- The coordinates `(t-T₀,θ-θ_j)` depend in a Lipschitz way on the coordinates of the bridge. -/
theorem markAtlas.lipschitz (A : markAtlas a o p ell k ρ (u k)) (j : stackMarks ell N k) {x y : stackCylinder}
    (hx : x ∈ stackBase a ell ρ k) (hy : y ∈ stackBase a ell ρ k) (nx : centreDistance (stackCentre a j) x ≤ 16*ρ)
    (ny : centreDistance (stackCentre a j) y ≤ 16*ρ) :
    ‖collarLift (a j.1.val.val j.2) y-collarLift (a j.1.val.val j.2) x‖ ≤ 2*‖markCoord a o p (u k) j y-markCoord a o p (u k) j x‖ := by
  have h := A.near j x hx y hy nx ny
  have t := norm_sub_norm_le ((4/5:ℝ) • (collarLift (a j.1.val.val j.2) y-collarLift (a j.1.val.val j.2) x))
    (markCoord a o p (u k) j y-markCoord a o p (u k) j x)
  rw [norm_sub_rev ((4/5:ℝ) • _) _,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4/5)] at t
  linarith [norm_nonneg (markCoord a o p (u k) j y-markCoord a o p (u k) j x),
    norm_nonneg (collarLift (a j.1.val.val j.2) y-collarLift (a j.1.val.val j.2) x)]

/-- The radius of the circle. -/
def seamRadius (ρ : ℝ) : ℝ := 21/5*ρ

/-- The circle in the cylinder. -/
def liftedCircle (a : (i : ℕ) → Fin (N i) → Real.Angle) (ρ : ℝ) (j : stackMarks ell N k) (g : Plane → stackCylinder) (φj φ : ℝ) : Plane :=
  ((T₀,φj) : Plane)+collarLift (a j.1.val.val j.2) (g (seamRadius ρ • cutNormal φ))

theorem liftedCircle_point {j : stackMarks ell N k} {g : Plane → stackCylinder} {φj : ℝ} (hφ : (φj : Real.Angle) = a j.1.val.val j.2) (φ : ℝ) :
    cylinderPoint T₀ (liftedCircle a ρ j g φj φ) = g (seamRadius ρ • cutNormal φ) := by
  let x := g (seamRadius ρ • cutNormal φ)
  have h : T₀ ≤ (liftedCircle a ρ j g φj φ).1 := by
    change T₀ ≤ T₀+((x.1 : ℝ)-T₀)
    linarith [show T₀ ≤ (x.1 : ℝ) from x.1.2]
  rw [cylinderPoint_eq h]
  refine Prod.ext (Subtype.ext ?_) ?_
  · change T₀+((x.1 : ℝ)-T₀) = x.1; ring
  · change ((φj+Real.Angle.toReal (x.2-(show AddCircle (2*Real.pi) from a j.1.val.val j.2)) : ℝ) : Real.Angle) = x.2
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal,hφ]
    exact add_sub_cancel (G := AddCircle (2*Real.pi)) _ _

/-- The marks and the circle around one of them. -/
structure circleSetting (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ)
    (u : ℕ → stackCylinder → ℝ) (k : ℕ) (j : stackMarks ell N k) (g : Plane → stackCylinder) (φj : ℝ) : Prop where
  angle : (φj : Real.Angle) = a j.1.val.val j.2
  low : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ c ≤ 21/5, away a o p ell ρ k (u k) c (cylinderPoint T₀ (liftedCircle a ρ j g φj φ))
  close : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), centreDistance (stackCentre a j) (cylinderPoint T₀ (liftedCircle a ρ j g φj φ)) ≤ 15*ρ
  coord : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2),
    markCoord a o p (u k) j (cylinderPoint T₀ (liftedCircle a ρ j g φj φ)) = seamRadius ρ • cutNormal φ
  small : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), ‖liftedCircle a ρ j g φj φ-(T₀,φj)‖ ≤ 360*ρ
  up : ∀ φ, T₀ ≤ (liftedCircle a ρ j g φj φ).1
  cont : ContinuousOn (liftedCircle a ρ j g φj) (Icc (-(Real.pi/2)) (Real.pi/2))

theorem circle_ring (hρ : 0 < ρ) {φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) : seamRadius ρ • cutNormal φ ∈ seamRing ρ := by
  have r0 : 0 ≤ seamRadius ρ := by unfold seamRadius; positivity
  refine ⟨mul_nonneg r0 (Real.cos_nonneg_of_mem_Icc hφ),?_,?_⟩ <;> rw [flatRadius_polar r0] <;> unfold seamRadius <;> linarith

theorem circle_setting {j : stackMarks ell N k} {g : Plane → stackCylinder} (S : seamData a o p ell ρ ζ e u D k j g)
    (A : markAtlas a o p ell k ρ (u k)) {φj : ℝ} (hφ : (φj : Real.Angle) = a j.1.val.val j.2) :
    circleSetting a o p ell ρ u k j g φj := by
  have hρ := S.pos
  have H := S.sheets k S.mem
  have pt := liftedCircle_point (a := a) (ρ := ρ) (j := j) (g := g) hφ
  refine ⟨hφ,fun φ h c hc l => ?_,fun φ h => ?_,fun φ h => ?_,fun φ h => ?_,fun φ => ?_,?_⟩
  · rw [pt]
    refine ⟨S.sect.low H hρ (circle_ring hρ h) l,fun n => ?_⟩
    by_cases el : l = j
    · rw [el,S.sect.coord _ (circle_ring hρ h),flatRadius_polar (by unfold seamRadius; positivity)]
      exact mul_le_mul_of_nonneg_right hc hρ.le
    · linarith [other_mark H (by linarith [S.sect.close _ (circle_ring hρ h)]) el]
  · rw [pt]; exact S.sect.close _ (circle_ring hρ h)
  · rw [pt]; exact S.sect.coord _ (circle_ring hρ h)
  · have h₁ := collarLift_le_distance stack_neck (a j.1.val.val j.2) (g (seamRadius ρ • cutNormal φ))
    have h₂ := S.sect.close _ (circle_ring hρ h)
    change _ ≤ 24*centreDistance (stackCentre a j) _ at h₁
    rw [liftedCircle,add_sub_cancel_left]
    linarith
  · change T₀ ≤ T₀+(((g (seamRadius ρ • cutNormal φ)).1 : ℝ)-T₀)
    linarith [show T₀ ≤ ((g (seamRadius ρ • cutNormal φ)).1 : ℝ) from (g (seamRadius ρ • cutNormal φ)).1.2]
  · have L : LipschitzOnWith 2 (fun y => collarLift (a j.1.val.val j.2) (g y)) (seamRing ρ) := LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
      have := markAtlas.lipschitz A j (S.sect.base z hz) (S.sect.base y hy) (by linarith [S.sect.close z hz]) (by linarith [S.sect.close y hy])
      rw [S.sect.coord y hy,S.sect.coord z hz] at this
      rw [dist_eq_norm,dist_eq_norm]; exact this
    have c : Continuous fun φ => seamRadius ρ • cutNormal φ := by unfold cutNormal; fun_prop
    exact continuousOn_const.add (L.continuousOn.comp c.continuousOn fun φ h => circle_ring hρ h)

variable {j : stackMarks ell N k} {g : Plane → stackCylinder} {φj : ℝ}

/-- The end points of the interval cut out of the edge. -/
def leftEnd (a : (i : ℕ) → Fin (N i) → Real.Angle) (ρ : ℝ) (j : stackMarks ell N k) (g : Plane → stackCylinder) (φj : ℝ) : ℝ :=
  (liftedCircle a ρ j g φj (-(Real.pi/2))).2
def rightEnd (a : (i : ℕ) → Fin (N i) → Real.Angle) (ρ : ℝ) (j : stackMarks ell N k) (g : Plane → stackCylinder) (φj : ℝ) : ℝ :=
  (liftedCircle a ρ j g φj (Real.pi/2)).2


theorem circle_edge (C : circleSetting a o p ell ρ u k j g φj) (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) {φ : ℝ}
    (h : φ = Real.pi/2 ∨ φ = -(Real.pi/2)) : (liftedCircle a ρ j g φj φ).1 = T₀ := by
  have m : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by rcases h with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
  have b := (C.low φ m 4 (by norm_num)).base hρ
  have := (H.loc.coord j b (by linarith [C.close φ m])).2.mp (by
    rw [C.coord φ m]
    change seamRadius ρ*Real.cos φ = 0
    rcases h with rfl | rfl <;> simp)
  rw [cylinderPoint_eq (C.up φ)] at this
  exact this

/-- The coordinates of a point near the mark. -/
theorem lift_point (hφ : (φj : Real.Angle) = a j.1.val.val j.2) {x : Plane} (h : T₀ ≤ x.1) (n : |x.2-φj| < Real.pi) :
    collarLift (a j.1.val.val j.2) (cylinderPoint T₀ x) = x-((T₀,φj) : Plane) := by
  rw [cylinderPoint_eq h]
  refine Prod.ext rfl ?_
  change Real.Angle.toReal (((x.2 : ℝ) : Real.Angle)-a j.1.val.val j.2) = x.2-φj
  rw [← hφ,← Real.Angle.coe_sub]
  exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp n).1,(abs_lt.mp n).2.le⟩

theorem circle_angle (C : circleSetting a o p ell ρ u k j g φj) (hρ1 : 21*ρ ≤ 1/8192) {φ : ℝ} (h : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) :
    |(liftedCircle a ρ j g φj φ).2-φj| ≤ 1/100 ∧ (liftedCircle a ρ j g φj φ).1 ≤ T₀+1/100 := by
  have s := C.small φ h
  have h₁ := (norm_fst_le _).trans s
  have h₂ := (norm_snd_le _).trans s
  change |(liftedCircle a ρ j g φj φ).1-T₀| ≤ _ at h₁
  change |(liftedCircle a ρ j g φj φ).2-φj| ≤ _ at h₂
  exact ⟨by linarith,by linarith [(abs_le.mp h₁).2]⟩

/-- The interval is not empty and short. -/
theorem circle_interval (C : circleSetting a o p ell ρ u k j g φj) (H : sheetSetting a o p ell ρ ζ u D k)
    (A : markAtlas a o p ell k ρ (u k)) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192) :
    leftEnd a ρ j g φj < rightEnd a ρ j g φj ∧ φj-1/100 ≤ leftEnd a ρ j g φj ∧ rightEnd a ρ j g φj ≤ φj+1/100 := by
  have m₁ : -(Real.pi/2) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := left_mem_Icc.mpr (by linarith [Real.pi_pos])
  have m₂ : Real.pi/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := right_mem_Icc.mpr (by linarith [Real.pi_pos])
  have c₁ := abs_le.mp (circle_angle C hρ1 m₁).1
  have c₂ := abs_le.mp (circle_angle C hρ1 m₂).1
  refine ⟨?_,by unfold leftEnd; linarith,by unfold rightEnd; linarith⟩
  have near := A.near j _ ((C.low _ m₁ 4 (by norm_num)).base hρ) _ ((C.low _ m₂ 4 (by norm_num)).base hρ)
    (by linarith [C.close _ m₁]) (by linarith [C.close _ m₂])
  have pi3 := Real.pi_gt_three
  rw [C.coord _ m₁,C.coord _ m₂,lift_point C.angle (C.up _) (by rw [abs_lt]; constructor <;> linarith),
    lift_point C.angle (C.up _) (by rw [abs_lt]; constructor <;> linarith),sub_sub_sub_cancel_right] at near
  have e : liftedCircle a ρ j g φj (Real.pi/2)-liftedCircle a ρ j g φj (-(Real.pi/2)) =
      ((0,rightEnd a ρ j g φj-leftEnd a ρ j g φj) : Plane) := by
    refine Prod.ext ?_ rfl
    change (liftedCircle a ρ j g φj (Real.pi/2)).1-(liftedCircle a ρ j g φj (-(Real.pi/2))).1 = 0
    rw [circle_edge C H hρ (.inl rfl),circle_edge C H hρ (.inr rfl),sub_self]
  rw [e] at near
  have s := (norm_snd_le _).trans near
  simp only [cutNormal,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,Real.sin_pi_div_two,Real.sin_neg,Prod.norm_def,norm_zero,Real.norm_eq_abs] at s
  rw [max_eq_right (abs_nonneg _)] at s
  by_contra! n
  rw [abs_of_nonpos (by linarith : rightEnd a ρ j g φj-leftEnd a ρ j g φj ≤ 0)] at s
  have := (abs_le.mp s).2
  unfold seamRadius at this
  linarith

/-- **Outside the interval the edge, and everything above it, keeps away from the bridge.** -/
theorem circle_outside (C : circleSetting a o p ell ρ u k j g φj) (H : sheetSetting a o p ell ρ ζ u D k)
    (A : markAtlas a o p ell k ρ (u k)) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192) {θ : ℝ}
    (out : ∀ n : ℤ, θ ≤ leftEnd a ρ j g φj+n*(2*Real.pi) ∨ rightEnd a ρ j g φj+n*(2*Real.pi) ≤ θ) {t : ℝ} (ht : T₀ ≤ t)
    (b : cylinderPoint T₀ (t,θ) ∈ stackBase a ell ρ k) (n : centreDistance (stackCentre a j) (cylinderPoint T₀ (t,θ)) ≤ 16*ρ) :
    83/20*ρ ≤ flatRadius (markCoord a o p (u k) j (cylinderPoint T₀ (t,θ))) := by
  have m₁ : -(Real.pi/2) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := left_mem_Icc.mpr (by linarith [Real.pi_pos])
  have m₂ : Real.pi/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := right_mem_Icc.mpr (by linarith [Real.pi_pos])
  have pi3 := Real.pi_gt_three
  let x := cylinderPoint T₀ (t,θ)
  let θ' : ℝ := (collarLift (a j.1.val.val j.2) x).2
  have e₁ : (collarLift (a j.1.val.val j.2) x).1 = t-T₀ := by
    change max T₀ t-T₀ = t-T₀; rw [max_eq_right ht]
  obtain ⟨i,hi⟩ : ∃ i : ℤ, θ = φj+θ'+i*(2*Real.pi) := by
    have h : ((φj+θ' : ℝ) : Real.Angle) = (θ : Real.Angle) := by
      change ((φj+Real.Angle.toReal (x.2-(show AddCircle (2*Real.pi) from a j.1.val.val j.2)) : ℝ) : Real.Angle) = _
      rw [Real.Angle.coe_add,Real.Angle.coe_toReal,C.angle]
      exact add_sub_cancel (G := AddCircle (2*Real.pi)) _ _
    obtain ⟨i,hi⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h.symm
    exact ⟨i,by linarith⟩
  -- the comparison with an end point
  have key (φ s : ℝ) (hs : (φ = Real.pi/2 ∧ s = 1) ∨ (φ = -(Real.pi/2) ∧ s = -1)) (m : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2))
      (side : 0 ≤ s*(φj+θ'-(liftedCircle a ρ j g φj φ).2)) : 83/20*ρ ≤ flatRadius (markCoord a o p (u k) j x) := by
    have c := abs_le.mp (circle_angle C hρ1 m).1
    have b₁ := (C.low _ m 4 (by norm_num)).base hρ
    have n₁ := C.close _ m
    have near := A.near j _ b₁ x b (by linarith) n
    have l := lift_point C.angle (C.up φ) (by rw [abs_lt]; constructor <;> linarith)
    have ed := circle_edge C H hρ (φ := φ) (by rcases hs with h | h; exacts [.inl h.1,.inr h.1])
    have d : collarLift (a j.1.val.val j.2) x-collarLift (a j.1.val.val j.2) (cylinderPoint T₀ (liftedCircle a ρ j g φj φ)) =
        ((t-T₀,φj+θ'-(liftedCircle a ρ j g φj φ).2) : Plane) := by
      rw [l]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sub,e₁,Prod.fst_sub,ed]; simp
      · change θ'-((liftedCircle a ρ j g φj φ).2-φj) = _; ring
    rw [d,C.coord _ m] at near
    have r0 : 0 ≤ seamRadius ρ := by unfold seamRadius; positivity
    have cs : Real.cos φ = 0 ∧ Real.sin φ = s := by rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have p₁ : (seamRadius ρ • cutNormal φ).1 = 0 := by change seamRadius ρ*Real.cos φ = 0; rw [cs.1,mul_zero]
    have p₂ : (seamRadius ρ • cutNormal φ).2 = seamRadius ρ*s := by change seamRadius ρ*Real.sin φ = _; rw [cs.2]
    have r := radius_step (sub_nonneg.mpr ht) p₁.ge r0 (flatRadius_polar r0 φ).ge near (.inr ⟨p₁,by
      rw [p₂,mul_assoc]; exact mul_nonneg r0 side⟩)
    refine le_trans ?_ r
    unfold seamRadius
    linarith
  rcases out i with h | h
  · refine key (-(Real.pi/2)) (-1) (.inr ⟨rfl,rfl⟩) m₁ ?_
    unfold leftEnd at h
    linarith
  · refine key (Real.pi/2) 1 (.inl ⟨rfl,rfl⟩) m₂ ?_
    unfold rightEnd at h
    linarith

end SteklovLean.Realization.Flux
