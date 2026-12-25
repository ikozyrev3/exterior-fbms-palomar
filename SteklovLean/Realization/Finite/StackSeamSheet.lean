module

public import SteklovLean.Realization.Finite.StackCollarSource

@[expose] public section

/-!
# The sheet near the seam with a half bridge

Near a mark the sheet is a graph over the horizontal plane of the bridge chart, for the radii up to `9ρ/2`. The
section `g` gives the point of the sheet over `y`. Its points with `|y| ≥ 4ρ` are retained in the surface.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
  {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ : ℝ} {u : ℕ → stackCylinder → ℝ}
  {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

/-- The horizontal coordinates of the bridge chart, as a function in space. -/
def spacePlane (θ : Real.Angle) (b p : ℝ) (Z : ExteriorAmbient) : Plane := chartPlane ((stackFrame θ b p).symm Z)

theorem markCoord_space (f : stackCylinder → ℝ) (j : stackMarks ell N k) (x : stackCylinder) :
    markCoord a o p f j x =
      spacePlane (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (outerSheet (4/5) f x) := by
  have h := stackCutFrame_frame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
    ((stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)).symm (outerSheet (4/5) f x))
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  unfold spacePlane
  rw [← h]
  rfl

/-- The half ring at the seam on the side of the sheet. -/
def seamRing (ρ : ℝ) : Set Plane := halfRing (4*ρ) (9/2*ρ)

theorem seamRing_wide (hρ : 0 < ρ) {y : Plane} (hy : y ∈ seamRing ρ) : y ∈ wideHalfAnnulus ρ := by
  obtain ⟨h₀,h₁,h₂⟩ := hy
  have es : flatRadius y^2 = y.1^2+y.2^2 := Real.sq_sqrt (by unfold articlePregluingRadiusSq; positivity)
  have n₁ : |y.1| ≤ flatRadius y := Real.abs_le_sqrt (by unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2])
  have n₂ : |y.2| ≤ flatRadius y := Real.abs_le_sqrt (by unfold articlePregluingRadiusSq; linarith [sq_nonneg y.1])
  refine ⟨h₀,?_,?_⟩
  · by_contra! h
    have m₁ : |y.1| < 2*ρ := (le_max_left |y.1| |y.2|).trans_lt h
    have m₂ : |y.2| < 2*ρ := (le_max_right |y.1| |y.2|).trans_lt h
    have s₁ := pow_le_pow_left₀ (abs_nonneg _) m₁.le 2
    have s₂ := pow_le_pow_left₀ (abs_nonneg _) m₂.le 2
    rw [sq_abs] at s₁ s₂
    have s₃ := pow_le_pow_left₀ (by positivity) h₁ 2
    have : 0 < ρ^2 := by positivity
    linarith
  · change max |y.1| |y.2| ≤ _
    refine max_le ?_ ?_ <;> linarith

/-- A section of the sheet over the half ring. -/
theorem seam_section (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) (j : stackMarks ell N k) :
    ∃ g : Plane → stackCylinder, ∀ y ∈ seamRing ρ, g y ∈ stackBase a ell ρ k ∧
      centreDistance (stackCentre a j) (g y) ≤ 15*ρ ∧ markCoord a o p (u k) j (g y) = y := by
  classical
  have h (y : Plane) : ∃ x : stackCylinder, y ∈ seamRing ρ → x ∈ stackBase a ell ρ k ∧
      centreDistance (stackCentre a j) x ≤ 15*ρ ∧ markCoord a o p (u k) j x = y := by
    by_cases hy : y ∈ seamRing ρ
    · obtain ⟨x,hx⟩ := H.loc.cover j y (seamRing_wide hρ hy)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨stackCentre a j,fun h => absurd h hy⟩
  choose g hg using h
  exact ⟨g,hg⟩

/-- The points of the sheet over the half ring. -/
structure seamSection (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ)
    (u : ℕ → stackCylinder → ℝ) (k : ℕ) (j : stackMarks ell N k) (g : Plane → stackCylinder) : Prop where
  base : ∀ y ∈ seamRing ρ, g y ∈ stackBase a ell ρ k
  close : ∀ y ∈ seamRing ρ, centreDistance (stackCentre a j) (g y) ≤ 15*ρ
  coord : ∀ y ∈ seamRing ρ, markCoord a o p (u k) j (g y) = y

variable {j : stackMarks ell N k} {g : Plane → stackCylinder}

theorem mark_radius (f : stackCylinder → ℝ) (x : stackCylinder) :
    stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (outerSheet (4/5) f x) =
      flatRadius (markCoord a o p f j x) := by
  rw [markCoord_space]; rfl

/-- Another mark is far from the points near `j`. -/
theorem other_mark (H : sheetSetting a o p ell ρ ζ u D k) {x : stackCylinder}
    (hx : centreDistance (stackCentre a j) x ≤ 16*ρ) {l : stackMarks ell N k} (hl : l ≠ j) :
    17*ρ ≤ centreDistance (stackCentre a l) x := by
  have h := H.loc.sep j l hl
  have t := dist_triangle_right (annulusCylinderPosition (4/5) (stackCentre a l))
    (annulusCylinderPosition (4/5) (stackCentre a j)) (annulusCylinderPosition (4/5) x)
  change centreDistance (stackCentre a l) (stackCentre a j) ≤ centreDistance (stackCentre a l) x+
    centreDistance (stackCentre a j) x at t
  linarith

theorem seamSection.cut (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ)
    {y : Plane} (hy : y ∈ seamRing ρ) : g y ∈ stackCut a o p ell ρ k (u k) := by
  refine H.cut_mem hρ (S.base y hy) fun l hl => ?_
  by_cases e : l = j
  · subst e
    rw [mark_radius,S.coord y hy]
    exact hy.2.1
  · have := other_mark H (by linarith [S.close y hy]) e
    linarith

theorem seamSection.metric (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ)
    {y z : Plane} (hy : y ∈ seamRing ρ) (hz : z ∈ seamRing ρ) : collarMetric (g y) (g z) ≤ 4*dist y z := by
  have h := H.loc.lip j _ (S.base y hy) _ (S.base z hz) (by linarith [S.close y hy]) (by linarith [S.close z hz])
  rw [S.coord y hy,S.coord z hz] at h
  rwa [dist_comm,dist_eq_norm]

theorem seamSection.continuousOn (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k)
    (hρ : 0 < ρ) : ContinuousOn g (seamRing ρ) := by
  have : LipschitzOnWith 4 g (seamRing ρ) := LipschitzOnWith.of_dist_le_mul fun y hy z hz =>
    (collar_dist _ _).trans ((S.metric H hρ hz hy).trans_eq (by rw [dist_comm]; rfl))
  exact this.continuousOn

theorem mark_mem (j : stackMarks ell N k) : j.1.val.val ∈ Finset.Ioo 0 ell :=
  Finset.mem_Ioo.mpr ⟨j.1.2.1,j.1.val.2⟩

theorem stackPoint_norm (θ : Real.Angle) (b p : ℝ) : ‖stackPoint θ b p‖ = 1 := by
  unfold stackPoint
  rw [LinearIsometryEquiv.norm_map]
  have h : ‖sphereChartXAxis‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    simp [sphereChartXAxis]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- Points of the sheet near a mark lie in the compact part. -/
theorem near_position (H : sheetSetting a o p ell ρ ζ u D k) (θ : Real.Angle) (b s : ℝ) {x : stackCylinder}
    (hx : x ∈ stackBase a ell ρ k) (h : ‖outerSheet (4/5) (u k) x-stackPoint θ b s‖ ≤ 1/4) :
    ‖annulusCylinderPosition (4/5) x‖ ≤ 4 := by
  by_contra! h4
  have h₁ := H.far x hx h4.le
  have h₂ := stackPoint_norm θ b s
  have h₃ := norm_le_norm_sub_add (outerSheet (4/5) (u k) x) (stackPoint θ b s)
  linarith

theorem mark_position (H : sheetSetting a o p ell ρ ζ u D k) (hρ1 : ρ ≤ 1/400) {x : stackCylinder}
    (hx : centreDistance (stackCentre a j) x ≤ 20*ρ) : ‖annulusCylinderPosition (4/5) x‖ ≤ 3 := by
  have h₁ := H.centre _ (mark_mem j) j.2
  have h₂ := stackPoint_norm (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  have h₃ := norm_le_norm_sub_add (annulusCylinderPosition (4/5) (stackCentre a j))
    (stackPoint (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2))
  rw [norm_sub_rev] at h₃
  have t := norm_le_norm_sub_add (annulusCylinderPosition (4/5) x) (annulusCylinderPosition (4/5) (stackCentre a j))
  rw [norm_sub_rev,← dist_eq_norm] at t
  change dist _ _ ≤ _ at hx
  change ‖stackPoint _ _ _-annulusCylinderPosition (4/5) (stackCentre a j)‖ ≤ _ at h₁
  linarith

/-- The distance to the mark in space. -/
theorem seamSection.space (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k)
    (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {y : Plane} (hy : y ∈ seamRing ρ) :
    ‖outerSheet (4/5) (u k) (g y)-
      stackPoint (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)‖ ≤ 31/2*ρ := by
  have h₁ := S.close y hy
  have h₂ := (abs_le.mp (H.distance hζ hρ (S.base y hy)
    ((mark_position H hρ1 (by linarith)).trans (by norm_num)) (mark_mem j) j.2)).2
  change _-centreDistance (stackCentre a j) (g y) ≤ _ at h₂
  linarith

/-- A retained point near the mark is the point of the section over its horizontal coordinates. -/
theorem seamSection.unique (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k)
    (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {x : stackCylinder} (hx : x ∈ stackCut a o p ell ρ k (u k))
    (n : ‖outerSheet (4/5) (u k) x-
      stackPoint (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)‖ ≤ 157/10*ρ)
    (hr : flatRadius (markCoord a o p (u k) j x) ≤ 9/2*ρ) :
    markCoord a o p (u k) j x ∈ seamRing ρ ∧ x = g (markCoord a o p (u k) j x) := by
  have h₄ := near_position H _ _ _ hx.1 (n.trans (by linarith))
  have h₂ := (abs_le.mp (H.distance hζ hρ hx.1 h₄ (mark_mem j) j.2)).1
  change _ ≤ _-centreDistance (stackCentre a j) x at h₂
  have hc : centreDistance (stackCentre a j) x < 16*ρ := by linarith
  have low : 4*ρ ≤ flatRadius (markCoord a o p (u k) j x) := by
    rcases (mem_iInter.mp hx.2) j with h | h
    · exact absurd h (not_le.mpr hc)
    · change 4*ρ ≤ √((markCoord a o p (u k) j x).1^2+(markCoord a o p (u k) j x).2^2)
      exact Real.le_sqrt_of_sq_le ((H.loc.test j hx.1 hc.le).mp h)
  have mem : markCoord a o p (u k) j x ∈ seamRing ρ := ⟨(H.loc.coord j hx.1 hc.le).1,low,hr⟩
  exact ⟨mem,H.loc.inj j hx.1 (S.base _ mem) hc.le (by linarith [S.close _ mem]) (S.coord _ mem).symm⟩

theorem seamSection.low (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k)
    (hρ : 0 < ρ) {y : Plane} (hy : y ∈ seamRing ρ) (l : stackMarks ell N k) :
    2*ρ < centreDistance (stackCentre a l) (g y) := by
  have hc := S.close y hy
  by_cases e : l = j
  · subst e
    by_contra! h'
    refine (H.loc.band _ (S.base y hy) l (by linarith)).2.1 h' ((H.loc.test l (S.base y hy) (by linarith)).mpr ?_)
    exact (Real.le_sqrt (by positivity) (by positivity)).mp (by rw [S.coord y hy]; exact hy.2.1)
  · linarith [other_mark H (by linarith) e]

/-- Points of the open half ring are interior points of the retained sheet and of the sheet in the surface. -/
theorem seamSection.nhds (S : seamSection a o p ell ρ u k j g) (H : sheetSetting a o p ell ρ ζ u D k)
    (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {y : Plane} (hy : y ∈ seamRing ρ) (h : 4*ρ < flatRadius y) :
    stackCut a o p ell ρ k (u k) ∈ 𝓝 (g y) ∧
      outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
        𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u k) (g y)) := by
  have mem := S.cut H hρ hy
  have cont (l : stackMarks ell N k) : ContinuousAt (centreDistance (stackCentre a l)) (g y) :=
    (centreDistance_continuous (by norm_num : (0:ℝ) < 4/5) (by norm_num) (stackCentre a l)).continuousAt
  have hc := S.close y hy
  have low := S.low H hρ hy
  constructor
  · have base : ∀ᶠ z in 𝓝 (g y), z ∈ stackBase a ell ρ k :=
      eventually_all.mpr fun l => ((cont l).eventually_const_lt
        (by linarith [low l] : ρ < _)).mono fun _ hz => hz.le
    have cs : ContinuousAt (outerSheet (4/5) (u k)) (g y) := H.loc.cont.continuousAt base
    have ev : ∀ᶠ z in 𝓝 (g y), ∀ l : stackMarks ell N k, centreDistance (stackCentre a l) z ≤ 16*ρ →
        4*ρ ≤ stackRadius (a l.1.val.val l.2) (o l.1.val.val l.2) (p l.1.val.val l.2)
          (outerSheet (4/5) (u k) z) := by
      refine eventually_all.mpr fun l => ?_
      by_cases e : l = j
      · subst e
        obtain ⟨L,hL,lip⟩ := stackRadius_lipschitz
        have c₁ : Tendsto (fun z => ‖outerSheet (4/5) (u k) z-outerSheet (4/5) (u k) (g y)‖) (𝓝 (g y)) (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp cs
        have p₁ : 0 < min (1/8) ((flatRadius y-4*ρ)/(L+1)) :=
          lt_min (by norm_num) (div_pos (by linarith) (by linarith))
        filter_upwards [c₁.eventually_lt_const p₁] with z hz _
        obtain ⟨z₁,z₂⟩ := lt_min_iff.mp hz
        rw [lt_div_iff₀ (by linarith)] at z₂
        have n0 := norm_nonneg (outerSheet (4/5) (u k) z-outerSheet (4/5) (u k) (g y))
        have sp := S.space H hζ hρ hρ1 hy
        have t := norm_sub_le_norm_sub_add_norm_sub (outerSheet (4/5) (u k) z) (outerSheet (4/5) (u k) (g y))
          (stackPoint (a l.1.val.val l.2) (o l.1.val.val l.2) (p l.1.val.val l.2))
        have b := (abs_le.mp (lip (a l.1.val.val l.2) (o l.1.val.val l.2) (p l.1.val.val l.2)
          (outerSheet (4/5) (u k) z) (outerSheet (4/5) (u k) (g y)) (by linarith) (by linarith)).2).1
        rw [mark_radius (o := o) (p := p) (u k) (g y),S.coord y hy] at b
        linarith
      · filter_upwards [(cont l).eventually_const_lt (by linarith [other_mark H (by linarith) e] :
          16*ρ < _)] with z hz hz'
        exact absurd hz' (not_le.mpr hz)
    filter_upwards [base,ev] with z h₁ h₂ using H.cut_mem hρ h₁ h₂
  · refine H.surface_nhds hρ (by linarith) mem fun i hi l hik => ?_
    have hi' := Finset.mem_Ioo.mp hi
    let l' : stackMarks ell N k := ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,l⟩
    by_cases e : l' = j
    · right
      have h₁ := mark_radius (a := a) (o := o) (p := p) (j := l') (u k) (g y)
      have h₂ := S.coord y hy
      rw [← e] at h₂
      rw [h₂] at h₁
      exact h.trans_eq h₁.symm
    · left
      have h₁ := other_mark H (x := g y) (by linarith) e
      have h₂ := (abs_le.mp (H.distance hζ hρ mem.1
        ((mark_position H (j := j) hρ1 (by linarith)).trans (by norm_num)) hi l)).1
      change _ ≤ _-centreDistance (stackCentre a l') (g y) at h₂
      linarith

end SteklovLean.Realization.Finite.StackOuter
