module

public import SteklovLean.Realization.Finite.BridgeScaleLipschitz
public import SteklovLean.Realization.Finite.StackBridgeCore

@[expose] public section

/-!
# The tails and the collars of a half bridge as one graph

In the sphere chart the rectangle of a half bridge is, on each side `d = ±1`, the graph of the single height
`D.collar ρ d` over `{x₁ ≥ 0, a (cosh 1 + 1) ≤ |x| ≤ 4ρ}`: up to the radius `ρ` this height is the forced tail. We show
that the graph map is continuous there and that it gives all points of the rectangle near its points.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The closed half plane of the chart. -/
def halfPlane : Set Plane := {y | 0 ≤ y.1}

/-- The graph of the side `d`. -/
def collarGraph (D : StackHalfBridge) (ρ d : ℝ) (y : Plane) : ExteriorAmbient := chartGraph (D.collar ρ d) y

theorem graphPoint_ext {f : Plane → ℝ} {y : Plane} {X : ExteriorAmbient} (h₀ : X 0 = y.1) (h₁ : X 1 = y.2)
    (h₂ : X 2 = f y) : articlePregluingVerticalGraphPoint f y = X := by
  ext i
  fin_cases i <;> simp [articlePregluingVerticalGraphPoint,PiLp.single_apply,h₀,h₁,h₂]

variable {D : StackHalfBridge} {ρ d : ℝ}

/-- The collar is the forced tail up to the radius `ρ`. -/
theorem collar_tail (hρ : 0 < ρ) {x : Plane} (hx : flatRadius x ≤ ρ) :
    D.collar ρ d x = tailHeight D.χ D.a D.k D.c d D.B x := by
  have h0 : 0 ≤ articlePregluingRadiusSq x := by unfold articlePregluingRadiusSq; positivity
  have h1 : articlePregluingRadiusSq x ≤ ρ^2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  unfold StackHalfBridge.collar interpolant
  rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ (h1.trans (by nlinarith))]
  exact articlePregluingGraphBlend_eq_inner hρ.le (by linarith) _ _ _ h1

/-- A point of the core on the side `d` is a point of the graph. -/
theorem core_on_collar (hv : D.valid ρ) (hd : |d| = 1) {w : Plane} (hw : w ∈ halfStrip) (h1 : 0 ≤ d*w.1)
    (hr : D.a*(Real.cosh 1+1) ≤ forcedFactor D.χ D.a D.k D.c w.1 w.2)
    (hr' : forcedFactor D.χ D.a D.k D.c w.1 w.2 ≤ ρ) :
    collarGraph D ρ d (ray w.2 (forcedFactor D.χ D.a D.k D.c w.1 w.2)) = coreChart D w := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  set r := forcedFactor D.χ D.a D.k D.c w.1 w.2 with hrr
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨_,_,u⟩ := tailParam_spec c1 c2 c3 c4 c5 d1 d2 d3 hr hd hw
  have e := u w.1 h1 rfl
  obtain ⟨p₀,p₁⟩ := forced_horizontal true D.χ D.a D.k 0 D.c D.B w.1 w.2
  unfold collarGraph chartGraph coreChart
  refine congrArg sphereChart (graphPoint_ext p₀ p₁ ?_)
  rw [collar_tail hρ (by rw [flatRadius_ray r0.le]; exact hr')]
  unfold tailHeight
  simp only [ray_square,Real.sqrt_sq r0.le,ray_half_angle r0 hw,← e]

/-- A point of the graph up to the radius `ρ` is a point of the core on the side `d`. -/
theorem collar_on_core (hv : D.valid ρ) (hd : |d| = 1) {x : Plane} (hx : x ∈ tailPlane D.a ρ)
    (hr : flatRadius x ≤ ρ) :
    ∃ w ∈ halfStrip, 1 < d*w.1 ∧ forcedFactor D.χ D.a D.k D.c w.1 w.2 = flatRadius x ∧
      x = ray w.2 (flatRadius x) ∧ collarGraph D ρ d x = coreChart D w := by
  have hv' := hv
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv'
  have r0 : 0 < flatRadius x := lt_of_lt_of_le (by positivity) hx.2.1
  obtain ⟨s,hs,φ,e⟩ := ray_surjective r0 (tailPlane_collar d1 hx)
  have s0 : 0 < s := r0.trans_le hs.1
  have es : flatRadius x = s := by rw [← e,flatRadius_ray s0.le]
  have hφ : |φ.val| ≤ Real.pi/2 := abs_le.mpr φ.property
  obtain ⟨t₁,t₂,_⟩ := tailParam_spec c1 c2 c3 c4 c5 d1 d2 d3 (ρ := s) (by rw [← es]; exact hx.2.1) hd hφ
  set σ := tailParam D.χ D.a D.k D.c d s φ.val
  refine ⟨(σ,φ.val),hφ,t₁,t₂.trans es.symm,by rw [es]; exact e.symm,?_⟩
  have h := core_on_collar hv hd (w := (σ,φ.val)) hφ (by linarith) (by
    change _ ≤ forcedFactor D.χ D.a D.k D.c σ φ.val
    rw [t₂,← es]; exact hx.2.1) (by
    change forcedFactor D.χ D.a D.k D.c σ φ.val ≤ ρ
    rw [t₂,← es]; exact hr)
  rw [← h]
  change _ = collarGraph D ρ d (ray φ.val (forcedFactor D.χ D.a D.k D.c σ φ.val))
  rw [t₂,e]

/-- The three pieces of the rectangle. -/
theorem rectangle_pieces (hv : D.valid ρ) (p : coreRectangle) :
    D.rectangle ρ (⟨p.1.val/4,by constructor <;> linarith [p.1.property.1,p.1.property.2]⟩,p.2) =
        collarRectangle ρ true (D.collar ρ (-1)) p ∧
      D.rectangle ρ (⟨(1+p.1.val)/4,by constructor <;> linarith [p.1.property.1,p.1.property.2]⟩,p.2) =
        rectangleMap D.χ D.a D.k D.c ρ D.B p ∧
      D.rectangle ρ (⟨(1+p.1.val)/2,by constructor <;> linarith [p.1.property.1,p.1.property.2]⟩,p.2) =
        collarRectangle ρ false (D.collar ρ 1) p := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv
  obtain ⟨⟨t,t0,t1⟩,φ⟩ := p
  let F := collarRectangle ρ true (D.collar ρ (-1))
  let G := rectangleMap D.χ D.a D.k D.c ρ D.B
  let H := collarRectangle ρ false (D.collar ρ 1)
  have eR : D.rectangle ρ = appendRect (appendRect F G) H := rfl
  have hl : F (⟨1,by simp⟩,φ) = G (⟨0,by simp⟩,φ) := by
    have e := (rectangle_seam c1 c2 c3 c4 c5 d1 d2 d3 d4 D.B φ ⟨0,by simp⟩ (-1)
      (.inl ⟨rfl,rfl⟩) D.gap D.outer).2
    simpa [F,G,collarRectangle,BridgeScale.radialPoint,StackHalfBridge.collar] using e.symm
  have hu : G (⟨1,by simp⟩,φ) = H (⟨0,by simp⟩,φ) := by
    have e := (rectangle_seam c1 c2 c3 c4 c5 d1 d2 d3 d4 D.B φ ⟨1,by simp⟩ 1
      (.inr ⟨rfl,rfl⟩) D.gap D.outer).2
    simpa [G,H,collarRectangle,BridgeScale.radialPoint,StackHalfBridge.collar] using e
  have inner (P Q : RectMap) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s ≤ 1/2 → ∀ h' : 2*s ∈ Icc (0:ℝ) 1,
      appendRect P Q (⟨s,hs⟩,φ) = P (⟨2*s,h'⟩,φ) := fun h h' => by
    unfold appendRect
    rw [ite_eq_left (show 2*s ≤ 1 by linarith)]
    exact congrArg P (Prod.ext (Subtype.ext (min_eq_left h'.2)) rfl)
  have outer (P Q : RectMap) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 1/2 < s → ∀ h' : 2*s-1 ∈ Icc (0:ℝ) 1,
      appendRect P Q (⟨s,hs⟩,φ) = Q (⟨2*s-1,h'⟩,φ) := fun h h' => by
    unfold appendRect
    rw [ite_eq_right (show ¬ 2*s ≤ 1 by linarith)]
    exact congrArg Q (Prod.ext (Subtype.ext (max_eq_left h'.1)) rfl)
  have cg (P : RectMap) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1) (e : s = s') :
      P (⟨s,hs⟩,φ) = P (⟨s',hs'⟩,φ) := by subst e; rfl
  refine ⟨?_,?_,?_⟩
  · rw [eR,inner _ H _ _ (by linarith) ⟨by linarith,by linarith⟩,
      inner F G _ _ (by linarith) ⟨by linarith,by linarith⟩]
    exact cg F _ _ (by ring)
  · rw [eR,inner _ H _ _ (by linarith) ⟨by linarith,by linarith⟩]
    rcases t0.eq_or_lt with h | h
    · subst h
      rw [inner F G _ _ (by linarith) ⟨by linarith,by linarith⟩]
      exact (cg F _ _ (by ring)).trans hl
    · rw [outer F G _ _ (by linarith) ⟨by linarith,by linarith⟩]
      exact cg G _ _ (by ring)
  · rcases t0.eq_or_lt with h | h
    · subst h
      rw [eR,inner _ H _ _ (by linarith) ⟨by linarith,by linarith⟩,
        outer F G _ _ (by linarith) ⟨by linarith,by linarith⟩]
      exact (cg G _ _ (by ring)).trans hu
    · rw [eR,outer _ H _ _ (by linarith) ⟨by linarith,by linarith⟩]
      exact cg H _ _ (by ring)

theorem rectangle_cases (hv : D.valid ρ) (q : coreRectangle) :
    ∃ p, D.rectangle ρ q = collarRectangle ρ true (D.collar ρ (-1)) p ∨
      D.rectangle ρ q = rectangleMap D.χ D.a D.k D.c ρ D.B p ∨
      D.rectangle ρ q = collarRectangle ρ false (D.collar ρ 1) p := by
  obtain ⟨⟨t,t0,t1⟩,φ⟩ := q
  have cg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (e : t = s) :
      D.rectangle ρ (⟨t,t0,t1⟩,φ) = D.rectangle ρ (⟨s,hs⟩,φ) := by subst e; rfl
  rcases le_total t (1/4) with h | h
  · let p : coreRectangle := (⟨4*t,by linarith,by linarith⟩,φ)
    exact ⟨p,.inl ((cg _ (by change t = 4*t/4; ring)).trans (rectangle_pieces hv p).1)⟩
  rcases le_total t (1/2) with h' | h'
  · let p : coreRectangle := (⟨4*t-1,by linarith,by linarith⟩,φ)
    exact ⟨p,.inr (.inl ((cg _ (by change t = (1+(4*t-1))/4; ring)).trans (rectangle_pieces hv p).2.1))⟩
  · let p : coreRectangle := (⟨2*t-1,by linarith,by linarith⟩,φ)
    exact ⟨p,.inr (.inr ((cg _ (by change t = (1+(2*t-1))/2; ring)).trans (rectangle_pieces hv p).2.2))⟩

/-- The rectangle of one collar. -/
def sideRect (D : StackHalfBridge) (ρ d : ℝ) : RectMap := collarRectangle ρ (decide (d = -1)) (D.collar ρ d)

theorem side_facts (hv : D.valid ρ) (hd : |d| = 1) :
    Continuous (sideRect D ρ d) ∧ Continuous (rectangleMap D.χ D.a D.k D.c ρ D.B) ∧
      Function.Injective (rectangleMap D.χ D.a D.k D.c ρ D.B) ∧
      Disjoint (range (sideRect D ρ d)) (range (sideRect D ρ (-d))) ∧
      range (D.rectangle ρ) = range (sideRect D ρ d) ∪ range (rectangleMap D.χ D.a D.k D.c ρ D.B) ∪
        range (sideRect D ρ (-d)) := by
  have emb := hv.2.2.2
  have pc := rectangle_pieces hv
  have m : sideRect D ρ (-1) = collarRectangle ρ true (D.collar ρ (-1)) := by simp [sideRect]
  have q : sideRect D ρ 1 = collarRectangle ρ false (D.collar ρ 1) := by
    have : ¬ (1:ℝ) = -1 := by norm_num
    simp [sideRect,this]
  have cm : Continuous (sideRect D ρ (-1)) := by
    rw [m,← funext fun p => (pc p).1]
    refine emb.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd)
    fun_prop
  have cq : Continuous (sideRect D ρ 1) := by
    rw [q,← funext fun p => (pc p).2.2]
    refine emb.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd)
    fun_prop
  have cc : Continuous (rectangleMap D.χ D.a D.k D.c ρ D.B) := by
    rw [← funext fun p => (pc p).2.1]
    refine emb.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd)
    fun_prop
  have ic : Function.Injective (rectangleMap D.χ D.a D.k D.c ρ D.B) := by
    intro p p' h
    rw [← (pc p).2.1,← (pc p').2.1] at h
    have e := emb.injective h
    have e₁ : (1+p.1.val)/4 = (1+p'.1.val)/4 := congrArg (fun q : coreRectangle => q.1.val) e
    have e₂ := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext (by linarith)) e₂
  have dj : Disjoint (range (sideRect D ρ (-1))) (range (sideRect D ρ 1)) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨p,rfl⟩ ⟨p',h⟩
    rw [m,q,← (pc p).1,← (pc p').2.2] at h
    have e₁ : (1+p'.1.val)/2 = p.1.val/4 := congrArg (fun q : coreRectangle => q.1.val) (emb.injective h)
    linarith [p.1.property.2,p'.1.property.1]
  have rg : range (D.rectangle ρ) = range (sideRect D ρ (-1)) ∪ range (rectangleMap D.χ D.a D.k D.c ρ D.B) ∪
      range (sideRect D ρ 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p,rfl⟩
      obtain ⟨p',h | h | h⟩ := rectangle_cases hv p
      · exact .inl (.inl ⟨p',by rw [m,h]⟩)
      · exact .inl (.inr ⟨p',h.symm⟩)
      · exact .inr ⟨p',by rw [q,h]⟩
    · rintro _ ((⟨p,rfl⟩ | ⟨p,rfl⟩) | ⟨p,rfl⟩)
      · exact ⟨_,by rw [m]; exact (pc p).1⟩
      · exact ⟨_,(pc p).2.1⟩
      · exact ⟨_,by rw [q]; exact (pc p).2.2⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with rfl | rfl
  · refine ⟨cq,cc,ic,dj.symm,?_⟩
    rw [rg]
    ext X
    simp only [mem_union]
    tauto
  · rw [neg_neg]
    exact ⟨cm,cc,ic,dj,rg⟩

theorem side_range (hρ : 0 < ρ) (d : ℝ) : range (sideRect D ρ d) = collarGraph D ρ d '' halfCollar ρ := by
  rw [← radial_range hρ (decide (d = -1)),← range_comp]
  rfl

/-- The horizontal coordinates invert the graph map. -/
theorem plane_collar (hs : 4*ρ < 1) {x : Plane} (hx : flatRadius x ≤ 4*ρ) :
    chartPlane (collarGraph D ρ d x) = x ∧ ContDiffAt ℝ ∞ chartPlane (collarGraph D ρ d x) := by
  have h1 : x.1 < 1 := by
    have : x.1 ≤ flatRadius x := (le_abs_self _).trans (Real.abs_le_sqrt (by
      unfold articlePregluingRadiusSq; linarith [sq_nonneg x.2]))
    linarith
  obtain ⟨h₁,h₂⟩ := chartPlane_chart (Y := articlePregluingVerticalGraphPoint (D.collar ρ d) x)
    (by rw [articlePregluingVerticalGraphPoint_coord0]; exact h1)
  exact ⟨h₁.trans (articlePregluingVerticalGraphProjection_point _ _),h₂⟩

theorem flatRadius_continuous : Continuous flatRadius := by
  unfold flatRadius articlePregluingRadiusSq
  fun_prop

/-- **The graph map of a side.** It is continuous on the closed half annulus and maps it into the rectangle, and
near its points with radius below `4ρ` the rectangle consists of its values. The same holds at the rim `|y| = 4ρ`
with the closed half annulus as domain. -/
theorem collar_graph (hv : D.valid ρ) (hs : 4*ρ < 1) (hd : |d| = 1) :
    ContinuousOn (collarGraph D ρ d) (tailPlane D.a ρ) ∧
      (∀ x ∈ tailPlane D.a ρ, collarGraph D ρ d x ∈ range (D.rectangle ρ)) ∧
      (∀ y ∈ halfPlane, D.a*(Real.cosh 1+1) < flatRadius y → flatRadius y < 4*ρ →
        map (collarGraph D ρ d) (𝓝[halfPlane] y) = 𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y)) ∧
      ∀ y ∈ tailPlane D.a ρ, D.a*(Real.cosh 1+1) < flatRadius y →
        map (collarGraph D ρ d) (𝓝[tailPlane D.a ρ] y) = 𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y) := by
  have hv' := hv
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv'
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  obtain ⟨cs,cc,ic,dj,rg⟩ := side_facts hv hd
  have hd' : |(-d)| = 1 := by rwa [abs_neg]
  obtain ⟨cs',_,_,_,_⟩ := side_facts hv hd'
  let G := rectangleMap D.χ D.a D.k D.c ρ D.B
  let w : coreRectangle → Plane := fun p => (straighten c1 c2 c3 c4 c5 d1 d2 d3 d4 p).val
  have wc : Continuous w := continuous_subtype_val.comp
    (straighten_embedding c1 c2 c3 c4 c5 d1 d2 d3 d4).continuous
  have wm (p : coreRectangle) : w p ∈ halfStrip ∧ forcedFactor D.χ D.a D.k D.c (w p).1 (w p).2 ≤ ρ :=
    (straighten c1 c2 c3 c4 c5 d1 d2 d3 d4 p).property
  have ws (z : Plane) (h₁ : z ∈ halfStrip) (h₂ : forcedFactor D.χ D.a D.k D.c z.1 z.2 ≤ ρ) : ∃ p, w p = z := by
    obtain ⟨p,hp⟩ := (straighten_bijective c1 c2 c3 c4 c5 d1 d2 d3 d4).2 ⟨z,h₁,h₂⟩
    exact ⟨p,congrArg Subtype.val hp⟩
  have wG (p : coreRectangle) : G p = coreChart D (w p) := rfl
  let rf : Plane → ℝ := fun z => forcedFactor D.χ D.a D.k D.c z.1 z.2
  have fc : Continuous rf := (forced_radius_smooth c1 true D.a D.k 0 D.c).continuous
  -- the two parts of the core
  let U : Set coreRectangle := {p | 0 ≤ d*(w p).1 ∧ D.a*(Real.cosh 1+1) ≤ rf (w p)}
  let V : Set coreRectangle := {p | d*(w p).1 ≤ 1}
  have cU : IsClosed U := (isClosed_le continuous_const (continuous_const.mul (continuous_fst.comp wc))).inter
    (isClosed_le continuous_const (fc.comp wc))
  have cV : IsClosed V := isClosed_le (continuous_const.mul (continuous_fst.comp wc)) continuous_const
  let K := range (sideRect D ρ d) ∪ G '' U
  have hK : IsCompact K := (isCompact_range cs).union (cU.isCompact.image cc)
  -- values of the graph map
  have split (x : Plane) (hx : x ∈ tailPlane D.a ρ) :
      (x ∈ halfCollar ρ ∧ collarGraph D ρ d x ∈ range (sideRect D ρ d)) ∨
        ∃ p, 1 < d*(w p).1 ∧ rf (w p) = flatRadius x ∧ collarGraph D ρ d x = G p := by
    rcases le_total ρ (flatRadius x) with h | h
    · have e : flatRadius x^2 = articlePregluingRadiusSq x := Real.sq_sqrt (by
        unfold articlePregluingRadiusSq; positivity)
      have hc : x ∈ halfCollar ρ := ⟨hx.1,by rw [← e]; exact pow_le_pow_left₀ hρ.le h 2,
        by rw [← e]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx.2.2 2⟩
      exact .inl ⟨hc,by rw [side_range hρ]; exact mem_image_of_mem _ hc⟩
    · obtain ⟨z,h₁,h₂,h₃,_,h₅⟩ := collar_on_core hv hd hx h
      obtain ⟨p,rfl⟩ := ws z h₁ (h₃.le.trans h)
      exact .inr ⟨p,h₂,h₃,h₅⟩
  have inK (x : Plane) (hx : x ∈ tailPlane D.a ρ) : collarGraph D ρ d x ∈ K := by
    rcases split x hx with ⟨_,h⟩ | ⟨p,h₁,h₂,h₃⟩
    · exact .inl h
    · exact .inr ⟨p,⟨by linarith,by rw [h₂]; exact hx.2.1⟩,h₃.symm⟩
  -- points of the compact set are recovered from their horizontal coordinates
  have back (Z : ExteriorAmbient) (hZ : Z ∈ K) : ∃ x, x ∈ halfPlane ∧ flatRadius x ≤ 4*ρ ∧ collarGraph D ρ d x = Z := by
    rcases hZ with h | ⟨p,hp,rfl⟩
    · rw [side_range hρ] at h
      obtain ⟨x,hx,rfl⟩ := h
      exact ⟨x,hx.1,Real.sqrt_le_iff.mpr ⟨by positivity,hx.2.2⟩,rfl⟩
    · have r0 : 0 < rf (w p) := lt_of_lt_of_le (by positivity) hp.2
      refine ⟨ray (w p).2 (rf (w p)),?_,?_,core_on_collar hv hd (wm p).1 hp.1 hp.2 (wm p).2⟩
      · exact mul_nonneg r0.le (Real.cos_nonneg_of_mem_Icc
          (show (w p).2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from abs_le.mp (wm p).1))
      · rw [flatRadius_ray r0.le]
        linarith [(show rf (w p) ≤ ρ from (wm p).2)]
  have cont : ContinuousOn (collarGraph D ρ d) (tailPlane D.a ρ) := by
    intro y hy
    refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using inK x hx
    · intro Z hZ hcl
      obtain ⟨x,_,hx,rfl⟩ := back Z hZ
      obtain ⟨e,ce⟩ := plane_collar (D := D) (d := d) hs hx
      have h₁ := hcl.tendsto_comp ce.continuousAt.tendsto
      have h₂ : Tendsto (chartPlane ∘ collarGraph D ρ d) (𝓝[tailPlane D.a ρ] y) (𝓝 y) := by
        refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (plane_collar hs hz.2.2).1.symm
      rw [e] at h₁
      have : x = y := by
        have h₃ : ClusterPt x (𝓝 y) := h₁.clusterPt.mono h₂
        exact eq_of_nhds_neBot h₃
      rw [this]
  have maps (x : Plane) (hx : x ∈ tailPlane D.a ρ) : collarGraph D ρ d x ∈ range (D.rectangle ρ) := by
    rw [rg]
    rcases inK x hx with h | ⟨p,_,h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨p,h⟩)
  suffices gen : ∀ y ∈ tailPlane D.a ρ, D.a*(Real.cosh 1+1) < flatRadius y →
      map (collarGraph D ρ d) (𝓝[tailPlane D.a ρ] y) = 𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y) by
    refine ⟨cont,maps,fun y hy h₁ h₂ => ?_,gen⟩
    have hy' : y ∈ tailPlane D.a ρ := ⟨hy,h₁.le,h₂.le⟩
    have near : 𝓝[halfPlane] y = 𝓝[tailPlane D.a ρ] y := by
      have o : ∀ᶠ x in 𝓝 y, D.a*(Real.cosh 1+1) < flatRadius x ∧ flatRadius x < 4*ρ :=
        (flatRadius_continuous.continuousAt.eventually_const_lt h₁).and
          (flatRadius_continuous.continuousAt.eventually_lt_const h₂)
      refine le_antisymm ?_ (nhdsWithin_mono _ fun x hx => hx.1)
      refine nhdsWithin_le_iff.mpr ?_
      filter_upwards [o.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x h h'
      exact ⟨h',h.1.le,h.2.le⟩
    rw [near]
    exact gen y hy' h₁
  intro y hy' h₁
  obtain ⟨eQ,cQ⟩ := plane_collar (D := D) (d := d) hs hy'.2.2
  refine le_antisymm (tendsto_nhdsWithin_iff.mpr ⟨cont y hy',?_⟩) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx using maps x hx
  -- the other pieces are closed and do not contain the point
  have a₁ : collarGraph D ρ d y ∉ range (sideRect D ρ (-d)) := by
    intro h
    have h' := h
    rw [side_range hρ] at h
    obtain ⟨z,hz,ez⟩ := h
    have hz' : flatRadius z ≤ 4*ρ := Real.sqrt_le_iff.mpr ⟨by positivity,hz.2.2⟩
    have e := (plane_collar (D := D) (d := -d) hs hz').1
    rw [ez,eQ] at e
    subst e
    refine disjoint_left.mp dj ?_ h'
    rw [side_range hρ]
    exact mem_image_of_mem _ hz
  have a₂ : collarGraph D ρ d y ∉ G '' V := by
    rintro ⟨p,hp,e⟩
    have r0 := (half_cosh_comparison c1 c2 c3 c4 c5 d1 d2 d3 (w p).1 (wm p).1).1
    have e₁ : chartPlane (G p) = ray (w p).2 (rf (w p)) :=
      chartPlane_core c1 c2 c3 c4 c5 d1 d2 d3 d4 hs (straighten c1 c2 c3 c4 c5 d1 d2 d3 d4 p)
    rw [e,eQ] at e₁
    have ry : flatRadius y = rf (w p) := by rw [e₁]; exact flatRadius_ray r0.le
    obtain ⟨z,b₁,b₂,b₃,_,b₅⟩ := collar_on_core hv hd hy' (by rw [ry]; exact (wm p).2)
    obtain ⟨p',rfl⟩ := ws z b₁ (by rw [b₃,ry]; exact (wm p).2)
    have : p = p' := ic (e.trans b₅)
    subst this
    have hp' : d*(w p).1 ≤ 1 := hp
    linarith
  have o₁ : ∀ᶠ Z in 𝓝 (collarGraph D ρ d y), Z ∉ range (sideRect D ρ (-d)) :=
    (isCompact_range cs').isClosed.isOpen_compl.mem_nhds a₁
  have o₂ : ∀ᶠ Z in 𝓝 (collarGraph D ρ d y), Z ∉ G '' V :=
    (cV.isCompact.image cc).isClosed.isOpen_compl.mem_nhds a₂
  have o₃ : ∀ᶠ Z in 𝓝 (collarGraph D ρ d y), D.a*(Real.cosh 1+1) < flatRadius (chartPlane Z) := by
    refine (flatRadius_continuous.continuousAt.comp cQ.continuousAt).eventually_const_lt ?_
    change _ < flatRadius (chartPlane _)
    rwa [eQ]
  have key : ∀ᶠ Z in 𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y),
      collarGraph D ρ d (chartPlane Z) = Z ∧ chartPlane Z ∈ tailPlane D.a ρ := by
    filter_upwards [o₁.filter_mono nhdsWithin_le_nhds,o₂.filter_mono nhdsWithin_le_nhds,
      o₃.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Z h₁ h₂ h₃ h₄
    have hZ : Z ∈ K := by
      rw [rg] at h₄
      rcases h₄ with (h | ⟨p,rfl⟩) | h
      · exact .inl h
      · have hp : 1 < d*(w p).1 := by
          by_contra! h
          exact h₂ ⟨p,h,rfl⟩
        have e₁ : chartPlane (G p) = ray (w p).2 (rf (w p)) :=
          chartPlane_core c1 c2 c3 c4 c5 d1 d2 d3 d4 hs (straighten c1 c2 c3 c4 c5 d1 d2 d3 d4 p)
        have r0 := (half_cosh_comparison c1 c2 c3 c4 c5 d1 d2 d3 (w p).1 (wm p).1).1
        change _ < flatRadius (chartPlane (G p)) at h₃
        rw [e₁,flatRadius_ray r0.le] at h₃
        exact .inr ⟨p,⟨by linarith,h₃.le⟩,rfl⟩
      · exact (h₁ h).elim
    obtain ⟨x,hx,hx',rfl⟩ := back Z hZ
    have e := (plane_collar (D := D) (d := d) hs hx').1
    rw [e] at h₃ ⊢
    exact ⟨rfl,hx,h₃.le,hx'⟩
  have t : Tendsto chartPlane (𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y)) (𝓝[tailPlane D.a ρ] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,key.mono fun Z h => h.2⟩
    have h := cQ.continuousAt.tendsto
    rw [eQ] at h
    exact h.mono_left nhdsWithin_le_nhds
  calc 𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y) =
        map (collarGraph D ρ d ∘ chartPlane) (𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y)) := by
        have e : collarGraph D ρ d ∘ chartPlane =ᶠ[𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y)] id :=
          key.mono fun Z h => h.1
        rw [map_congr e,map_id]
    _ = map (collarGraph D ρ d) (map chartPlane (𝓝[range (D.rectangle ρ)] (collarGraph D ρ d y))) := map_map.symm
    _ ≤ _ := map_mono t

end SteklovLean.Realization.Finite.StackOuter
