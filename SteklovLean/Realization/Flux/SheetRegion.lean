module

public import SteklovLean.Realization.Flux.CorrectedChart
public import SteklovLean.Realization.Flux.MarkAtlas

@[expose] public section

/-!
# The region of a sheet outside its bridges

`away c`: the points of the cylinder over which the radius in the coordinates of every bridge is at least `cρ`. `sheetRegion`: the points
of the half plane of `(t,θ)` for which the whole half line above belongs to `away (81/20)`. The region is closed upwards; it contains a
neighbourhood of every point of `away (41/10)` and of every point of the edge outside the bridges; and the sheet is a chart of the surface
at its points.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)
local notation "E3" => ExteriorAmbient

/-- The distance to a point of the edge increases with the height. -/
theorem centreDistance_mono (θ : AddCircle (2*Real.pi)) {q q' : stackCylinder} (h : (q.1 : ℝ) ≤ q'.1) (e : q.2 = q'.2) :
    centreDistance (boundaryCylinderPoint (4/5) θ) q ≤ centreDistance (boundaryCylinderPoint (4/5) θ) q' := by
  have n0 : (0:ℝ) < neckScale (4/5) := by linarith [stack_neck]
  have key (q : stackCylinder) : centreDistance (boundaryCylinderPoint (4/5) θ) q^2 = (annulusRadius (4/5) q.1-annulusRadius (4/5) T₀)^2+
    annulusRadius (4/5) T₀*annulusRadius (4/5) q.1*angleChord (q.2-θ)^2+
      (neckScale (4/5)*((q.1 : ℝ)-T₀))^2 := ambient_chord_identity (c := 4/5) (boundaryCylinderPoint (4/5) θ) q
  have ht : T₀ ≤ (q.1 : ℝ) := q.1.2
  have mono {s t : ℝ} (hs : T₀ ≤ s) (hst : s ≤ t) : annulusRadius (4/5) s ≤ annulusRadius (4/5) t := by
    refine mul_le_mul_of_nonneg_left ?_ n0.le
    rw [Real.cosh_le_cosh,abs_of_nonneg (wall_pos.trans hs),abs_of_nonneg (wall_pos.trans (hs.trans hst))]
    exact hst
  have p₀ : 0 < annulusRadius (4/5) T₀ := annulusRadius_pos (by norm_num) (by norm_num) _
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  change centreDistance _ q^2 ≤ centreDistance _ q'^2
  rw [key,key,e]
  have m₁ := mono le_rfl ht
  have m₂ := mono ht h
  have a₁ := pow_le_pow_left₀ (sub_nonneg.mpr m₁) (sub_le_sub_right m₂ (annulusRadius (4/5) T₀)) 2
  have a₂ := pow_le_pow_left₀ (mul_nonneg n0.le (sub_nonneg.mpr ht)) (mul_le_mul_of_nonneg_left (sub_le_sub_right h T₀) n0.le) 2
  have a₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m₂ p₀.le) (sq_nonneg (angleChord (q'.2-θ)))
  linarith

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

/-- The radius in the coordinates of every bridge is at least `cρ`. -/
def away (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ) (k : ℕ) (f : stackCylinder → ℝ)
    (c : ℝ) (q : stackCylinder) : Prop :=
  ∀ j : stackMarks ell N k, 2*ρ < centreDistance (stackCentre a j) q ∧
    (centreDistance (stackCentre a j) q ≤ 16*ρ → c*ρ ≤ flatRadius (markCoord a o p f j q))

theorem away.base {f : stackCylinder → ℝ} {c : ℝ} (hρ : 0 < ρ) {q : stackCylinder} (h : away a o p ell ρ k f c q) :
    q ∈ stackBase a ell ρ k := fun j => by linarith [(h j).1]

/-- The points of the base close to a mark are inside the cut. -/
theorem sheetSetting.cut_low (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) (j : stackMarks ell N k) {q : stackCylinder}
    (hq : q ∈ stackBase a ell ρ k) (h : 4*ρ ≤ flatRadius (markCoord a o p (u k) j q)) : 2*ρ < centreDistance (stackCentre a j) q := by
  by_contra! h'
  refine (H.loc.band _ hq j (by linarith)).2.1 h' ((H.loc.test j hq (by linarith)).mpr ?_)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (flatRadius_sq _)

/-- **A half line in the direction of the axis**: a bound of the radii at the points of the base is sufficient. -/
theorem sheetSetting.column (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {c θ t₁ : ℝ} (hc : 4 ≤ c)
    (S : ∀ j : stackMarks ell N k, ∀ t, t₁ ≤ t → cylinderPoint T₀ (t,θ) ∈ stackBase a ell ρ k →
      centreDistance (stackCentre a j) (cylinderPoint T₀ (t,θ)) ≤ 16*ρ → c*ρ ≤ flatRadius (markCoord a o p (u k) j (cylinderPoint T₀ (t,θ))))
    {t : ℝ} (h : t₁ ≤ t) : away a o p ell ρ k (u k) c (cylinderPoint T₀ (t,θ)) := by
  have dist (j : stackMarks ell N k) (t : ℝ) (h : t₁ ≤ t) : 2*ρ < centreDistance (stackCentre a j) (cylinderPoint T₀ (t,θ)) := by
    -- at the points of the base
    have good (t : ℝ) (h : t₁ ≤ t) (h₁ : ρ ≤ centreDistance (stackCentre a j) (cylinderPoint T₀ (t,θ))) :
        2*ρ < centreDistance (stackCentre a j) (cylinderPoint T₀ (t,θ)) := by
      by_contra! h₂
      have b : cylinderPoint T₀ (t,θ) ∈ stackBase a ell ρ k := fun l => by
        by_cases e : l = j
        · rw [e]; exact h₁
        · linarith [other_mark H (by linarith) e]
      have := sheetSetting.cut_low H hρ j b ((mul_le_mul_of_nonneg_right hc hρ.le).trans (S j t h b (by linarith)))
      linarith
    by_contra! h₂
    have h₃ : centreDistance (stackCentre a j) (cylinderPoint T₀ (t,θ)) < ρ := by
      by_contra! h₃
      linarith [good t h h₃]
    -- a point above at the distance `ρ`
    have cont : Continuous fun s : ℝ => centreDistance (stackCentre a j) (cylinderPoint T₀ (s,θ)) := by
      refine (centreDistance_continuous (by norm_num) (by norm_num) _).comp ?_
      have c₁ : Continuous fun s : ℝ => max T₀ s := continuous_const.max continuous_id
      have c₂ : Continuous fun _ : ℝ => ((θ : ℝ) : AddCircle (2*Real.pi)) := continuous_const
      exact (c₁.subtype_mk _).prodMk c₂
    have top : 1/8 ≤ centreDistance (stackCentre a j) (cylinderPoint T₀ (max t (T₀+1),θ)) :=
      end_distance _ ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc (le_max_left t (T₀+1)) cont.continuousOn ⟨h₃.le,(show ρ ≤ 1/8 by linarith).trans top⟩
    have := good s (h.trans hs.1) es.ge
    simp only at es
    linarith
  refine fun j => ⟨dist j t h,fun h₁ => S j t h (fun l => by linarith [dist l t h]) h₁⟩

/-- **The whole half line above a point of `away c`.** -/
theorem sheetSetting.above (H : sheetSetting a o p ell ρ ζ u D k) (A : markAtlas a o p ell k ρ (u k)) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400)
    {c c' θ t₁ : ℝ} (hc : 4 ≤ c) (hc' : c ≤ 99/100*c') (ht : T₀ ≤ t₁) (h₀ : away a o p ell ρ k (u k) c' (cylinderPoint T₀ (t₁,θ)))
    {t : ℝ} (h : t₁ ≤ t) : away a o p ell ρ k (u k) c (cylinderPoint T₀ (t,θ)) := by
  refine sheetSetting.column H hρ hρ1 hc (fun j t h b n => ?_) h
  have n₀ : centreDistance (stackCentre a j) (cylinderPoint T₀ (t₁,θ)) ≤ 16*ρ :=
    (centreDistance_mono (a j.1.val.val j.2) (q := cylinderPoint T₀ (t₁,θ)) (q' := cylinderPoint T₀ (t,θ))
      (by change max T₀ t₁ ≤ max T₀ t; exact max_le_max le_rfl h) rfl).trans n
  have b₀ := h₀.base hρ
  have near := A.near j _ b₀ _ b n₀ n
  have e : collarLift (a j.1.val.val j.2) (cylinderPoint T₀ (t,θ))-collarLift (a j.1.val.val j.2) (cylinderPoint T₀ (t₁,θ)) =
      ((t-t₁,0) : Plane) := by
    refine Prod.ext ?_ (sub_self _)
    change max T₀ t-T₀-(max T₀ t₁-T₀) = t-t₁
    rw [max_eq_right ht,max_eq_right (ht.trans h)]; ring
  rw [e] at near
  have r := radius_step (sub_nonneg.mpr h) (H.loc.coord j b₀ n₀).1 (mul_nonneg (show 0 ≤ c' by linarith) hρ.le) ((h₀ j).2 n₀) near (.inl rfl)
  refine le_trans ?_ r
  nlinarith

/-- The region. -/
def sheetRegion (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ) (k : ℕ)
    (f : stackCylinder → ℝ) : Set Plane :=
  {x | T₀ ≤ x.1 ∧ ∀ t, x.1 ≤ t → away a o p ell ρ k f (81/20) (cylinderPoint T₀ (t,x.2))}

theorem sheetRegion_up {f : stackCylinder → ℝ} {x : Plane} (h : x ∈ sheetRegion a o p ell ρ k f) {t : ℝ} (ht : x.1 ≤ t) :
    ((t,x.2) : Plane) ∈ sheetRegion a o p ell ρ k f := ⟨h.1.trans ht,fun s hs => h.2 s (ht.trans hs)⟩

theorem away.nearby {f : stackCylinder → ℝ} {c : ℝ} (hρ : 0 < ρ) (L : stackCutLocal a o p ell k ρ f)
    {c' : ℝ} (hc : c' < c) {q : stackCylinder} (h : away a o p ell ρ k f c q) :
    ∀ᶠ q' in 𝓝 q, away a o p ell ρ k f c' q' := by
  have cd (j : stackMarks ell N k) : ContinuousAt (centreDistance (stackCentre a j)) q :=
    (centreDistance_continuous (by norm_num : (0:ℝ) < 4/5) (by norm_num) (stackCentre a j)).continuousAt
  have base : ∀ᶠ z in 𝓝 q, z ∈ stackBase a ell ρ k :=
    eventually_all.mpr fun j => ((cd j).eventually_const_lt (by linarith [(h j).1] : ρ < _)).mono fun _ hz => hz.le
  refine eventually_all.mpr fun j => ?_
  rcases lt_or_ge (16*ρ) (centreDistance (stackCentre a j) q) with l | l
  · filter_upwards [(cd j).eventually_const_lt (h j).1,(cd j).eventually_const_lt l] with z h₁ h₂ using ⟨h₁,fun h₃ => absurd h₃ (not_le.mpr h₂)⟩
  · have cm : ContinuousAt (markCoord a o p f j) q :=
      (markCoord_continuousAt L j (h.base hρ) l).continuousAt base
    filter_upwards [(cd j).eventually_const_lt (h j).1,(flatRadius_continuous.continuousAt.comp cm).eventually_const_lt
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hc hρ) ((h j).2 l))] with z h₁ h₂ using ⟨h₁,fun _ => h₂.le⟩

/-- **The region is a neighbourhood** of the points of `away c`, `c > 41/10`. -/
theorem sheetSetting.region_nhds (H : sheetSetting a o p ell ρ ζ u D k) (A : markAtlas a o p ell k ρ (u k)) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1/400) {c : ℝ} (hc : 41/10 < c) {x : Plane} (hx : x ∈ upperHalf T₀)
    (h : away a o p ell ρ k (u k) c (cylinderPoint T₀ x)) : sheetRegion a o p ell ρ k (u k) ∈ 𝓝[upperHalf T₀] x := by
  have ev := h.nearby hρ H.loc hc
  rw [← cylinderPoint_nhds hx] at ev
  filter_upwards [ev,self_mem_nhdsWithin] with y hy hy'
  exact ⟨hy',fun t ht => sheetSetting.above H A hρ hρ1 (c' := 41/10) (by norm_num) (by norm_num) hy' hy ht⟩

/-- The points of `away (81/20)` are inner points of the sheet in the surface. -/
theorem sheetSetting.away_nhds (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    {q : stackCylinder} (h : away a o p ell ρ k (u k) (81/20) q) : stackCut a o p ell ρ k (u k) ∈ 𝓝 q ∧
      outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
        𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u k) q) := by
  rcases le_total (T₀+1) (q.1 : ℝ) with ht | ht
  · exact H.end_nhds hζ hρ (by linarith) ht
  have h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4 := (compact_position ht).trans (by norm_num)
  refine H.nhds hζ hρ (by linarith) (fun j => ⟨by linarith [(h j).1],fun n => ?_⟩) h4
  rw [mark_radius]
  rcases le_total (centreDistance (stackCentre a j) q) (16*ρ) with l | l
  · exact (h j).2 l
  · have d := abs_le.mp (H.distance hζ hρ (h.base hρ) h4 (mark_mem j) j.2)
    change -(9/32*ρ) ≤ _-centreDistance (stackCentre a j) q ∧ _-centreDistance (stackCentre a j) q ≤ _ at d
    have m := H.near _ (mark_mem j) (by have := j.1.property.2; omega) j.2 q (h.base hρ) (by linarith [d.2])
    rw [mark_radius] at m
    linarith [d.1]

/-- **The sheet is a chart of the surface over the region.** -/
theorem sheetSetting.region_charted (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)))
    {x : Plane} (hx : x ∈ sheetRegion a o p ell ρ k (u k)) :
    chartedAt (stackSurface a o p ell ρ u D) (fun y => outerSheet (4/5) (u k) (cylinderPoint T₀ y)) (upperHalf T₀) x := by
  have hx₁ : T₀ ≤ x.1 := hx.1
  let q := cylinderPoint T₀ x
  obtain ⟨n₁,n₂⟩ := sheetSetting.away_nhds H hζ hρ hρ1 (hx.2 x.1 le_rfl)
  change stackCut a o p ell ρ k (u k) ∈ 𝓝 q at n₁
  obtain ⟨Φ,hΦ,inj⟩ := ext q (mem_of_mem_nhds n₁)
  -- the translation by a period
  let v : Plane := cylinderLift q q-x
  have v₁ : v.1 = 0 := by
    change max T₀ x.1-x.1 = 0
    rw [max_eq_right hx₁,sub_self]
  have v₂ : ((v.2 : ℝ) : AddCircle (2*Real.pi)) = 0 := by
    have := congrArg Prod.snd (cylinderLift_coe (c := 4/5) q q)
    change (((cylinderLift q q).2-x.2 : ℝ) : AddCircle (2*Real.pi)) = 0
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr this
  have ex : x+v = cylinderLift q q := add_sub_cancel _ _
  let Ψ : Plane → E3 := fun y => Φ (y+v)
  have tr : ContDiffAt ℝ 6 (fun y : Plane => y+v) x := (contDiff_id.add contDiff_const).contDiffAt
  have sΨ : ContDiffAt ℝ 6 Ψ x := ContDiffAt.comp (g := Φ) (f := fun y : Plane => y+v) x (by rw [ex]; exact hΦ.smooth) tr
  have ev : ∀ᶠ z in 𝓝[upperHalf T₀] x, Ψ z = outerSheet (4/5) (u k) (cylinderPoint T₀ z) := by
    have t : Tendsto (fun y : Plane => y+v) (𝓝 x) (𝓝 (cylinderLift q q)) := by rw [← ex]; exact tr.continuousAt
    filter_upwards [(t.eventually hΦ.extends_).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
    have hz₁ : T₀ ≤ (z+v).1 := by rw [Prod.fst_add,v₁,add_zero]; exact hz'
    rw [show Ψ z = Φ (z+v) from rfl,← hz hz₁,cylinderPoint_eq hz']
    refine congrArg _ (Prod.ext (Subtype.ext (by simp [v₁])) ?_)
    change ((z.2+v.2 : ℝ) : AddCircle (2*Real.pi)) = _
    rw [AddCircle.coe_add,v₂,add_zero]
  refine ⟨Ψ,sΨ.of_le (by norm_num),ev.mono fun z hz => hz.symm,⟨sΨ.of_le (by norm_num),?_,upperHalf_convex _,upperHalf_fat _,hx₁,?_⟩⟩
  · have : fderiv ℝ Ψ x = fderiv ℝ Φ (x+v) := fderiv_comp_add_right v
    rw [this,ex]; exact inj
  · exact sheet_nhds H.embedding hx₁ n₁ (fun Y hY => .inl (mem_iUnion.mpr ⟨⟨k,H.mem⟩,hY⟩)) n₂ ev

theorem sheetSetting.region_mem (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    {x : Plane} (hx : x ∈ sheetRegion a o p ell ρ k (u k)) : cylinderPoint T₀ x ∈ stackCut a o p ell ρ k (u k) :=
  mem_of_mem_nhds (sheetSetting.away_nhds H hζ hρ hρ1 (hx.2 x.1 le_rfl)).1

end SteklovLean.Realization.Flux
