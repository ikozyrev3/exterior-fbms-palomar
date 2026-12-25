module

public import SteklovLean.Realization.Finite.ArticleStackingOutside
public import SteklovLean.Realization.Finite.SheetPatch
public import SteklovLean.Realization.Finite.StackScaleLipschitz

@[expose] public section

/-!
# The source norm of the stacking at the points of its outer sheets

`stack_sheet_point` verifies the hypotheses of `sheet_source_at` on the constructed surface: at a point of a
sheet outside the seam with the bridges and in the compact part, the scale function is comparable to
the distance to the centres, so a fixed multiple of it is an admissible patch size.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

theorem position_radius (q : stackCylinder) :
    annulusRadius (4/5) q.1 ≤ ‖annulusCylinderPosition (4/5) q‖ ∧
      |annulusHeight (4/5) q.1| ≤ ‖annulusCylinderPosition (4/5) q‖ := by
  obtain ⟨t,θ⟩ := q
  induction θ using QuotientAddGroup.induction_on with | H θ => ?_
  have h := annulusCylinderPosition_coe (4/5) t θ
  have e : ‖annulusPosition (4/5) t θ‖^2 =
      annulusRadius (4/5) t^2+annulusHeight (4/5) t^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [annulusPosition,annulusCoordinates,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    linear_combination annulusRadius (4/5) t^2*Real.sin_sq_add_cos_sq θ
  change annulusRadius (4/5) t ≤ ‖annulusCylinderPosition (4/5) (t,(θ : AddCircle (2*Real.pi)))‖ ∧
    |annulusHeight (4/5) t| ≤ ‖annulusCylinderPosition (4/5) (t,(θ : AddCircle (2*Real.pi)))‖
  rw [h]
  constructor
  · exact le_of_sq_le_sq (by rw [e]; linarith [sq_nonneg (annulusHeight (4/5) t)]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by rw [e,sq_abs]; linarith [sq_nonneg (annulusRadius (4/5) t)]) (norm_nonneg _)

/-- In the compact part the distance to a centre is at most nine times the separation of the
parameters. -/
theorem centre_separation (θ : AddCircle (2*Real.pi)) (q : stackCylinder)
    (hq : ‖annulusCylinderPosition (4/5) q‖ ≤ 4) :
    centreDistance (boundaryCylinderPoint (4/5) θ) q ≤ 9*((q.1 : ℝ)-T₀+angleChord (q.2-θ)) := by
  have n0 : (0:ℝ) < neckScale (4/5) := by linarith [stack_neck]
  have h := ambient_chord_identity (c := 4/5) (boundaryCylinderPoint (4/5) θ) q
  change centreDistance _ q^2 = (annulusRadius (4/5) q.1-annulusRadius (4/5) T₀)^2+
    annulusRadius (4/5) T₀*annulusRadius (4/5) q.1*angleChord (q.2-θ)^2+
      (neckScale (4/5)*((q.1 : ℝ)-T₀))^2 at h
  obtain ⟨r₁,r₂⟩ := position_radius q
  have ht : T₀ ≤ (q.1 : ℝ) := q.1.2
  have mono : annulusRadius (4/5) T₀ ≤ annulusRadius (4/5) q.1 := by
    refine mul_le_mul_of_nonneg_left ?_ n0.le
    rw [Real.cosh_le_cosh,abs_of_nonneg wall_pos,abs_of_nonneg (wall_pos.trans ht)]
    exact ht
  have p₀ : 0 < annulusRadius (4/5) T₀ := annulusRadius_pos (by norm_num) (by norm_num) _
  have low : neckScale (4/5) ≤ annulusRadius (4/5) T₀ := le_mul_of_one_le_right n0.le (Real.one_le_cosh _)
  have c0 : 0 ≤ angleChord (q.2-θ) := norm_nonneg _
  set s := (q.1 : ℝ)-T₀ with hs
  have s0 : 0 ≤ s := by linarith
  have a₁ : (annulusRadius (4/5) q.1-annulusRadius (4/5) T₀)^2 ≤ 64*s^2 := by
    by_cases h1 : s ≤ 1
    · have := radial_increment n0 (s := T₀) (t := (q.1 : ℝ)) (by rw [abs_of_nonneg s0]; exact h1)
      rw [← hs,abs_of_nonneg s0,abs_of_nonneg (by linarith)] at this
      have h₁ : annulusRadius (4/5) q.1-annulusRadius (4/5) T₀ ≤ 8*s :=
        this.trans (mul_le_mul_of_nonneg_right (by linarith) s0)
      calc _ ≤ (8*s)^2 := pow_le_pow_left₀ (by linarith) h₁ 2
        _ = _ := by ring
    · have h₁ : annulusRadius (4/5) q.1-annulusRadius (4/5) T₀ ≤ 8*s := by linarith
      calc _ ≤ (8*s)^2 := pow_le_pow_left₀ (by linarith) h₁ 2
        _ = _ := by ring
  have a₂ : (neckScale (4/5)*s)^2 ≤ 16*s^2 := by
    have : neckScale (4/5)*s ≤ 4*s := mul_le_mul_of_nonneg_right (by linarith) s0
    calc _ ≤ (4*s)^2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have a₃ : annulusRadius (4/5) T₀*annulusRadius (4/5) q.1*angleChord (q.2-θ)^2 ≤
      16*angleChord (q.2-θ)^2 :=
    mul_le_mul_of_nonneg_right ((mul_le_mul (by linarith) (r₁.trans hq) (by linarith) (by norm_num)).trans
      (by norm_num : (4:ℝ)*4 ≤ 16)) (sq_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h]
  have := mul_nonneg s0 c0
  nlinarith [sq_nonneg s,sq_nonneg (angleChord (q.2-θ))]

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
  {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ δ : ℝ} {u : ℕ → stackCylinder → ℝ}
  {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

/-- The geometric facts about one sheet of a stacking that enter the estimate. -/
structure sheetSetting (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ)
    (ρ ζ : ℝ) (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge) (k : ℕ) : Prop where
  mem : k ∈ Finset.Icc 1 ell
  closed : ∀ l ∈ Finset.Icc 1 ell, IsClosed (outerSheet (4/5) (u l) '' stackCut a o p ell ρ l (u l))
  embedding : IsEmbedding ((stackCut a o p ell ρ k (u k)).domRestrict (outerSheet (4/5) (u k)))
  disjoint : ∀ l ∈ Finset.Icc 1 ell, k ≠ l →
    Disjoint (outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k))
      (outerSheet (4/5) (u l) '' stackCut a o p ell ρ l (u l))
  patch_closed : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, IsClosed ((D i j).patch ρ (a i j) (o i j) (p i j))
  contact : ∀ i ∈ Finset.Ioo 0 ell, ∀ j,
    let P := (D i j).patch ρ (a i j) (o i j) (p i j)
    let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)
    P ∩ sheet i = range ((D i j).arc ρ (a i j) (o i j) (p i j) (-1)) ∧
    P ∩ sheet (i+1) = range ((D i j).arc ρ (a i j) (o i j) (p i j) 1) ∧
    ∀ k ∈ Finset.Icc 1 ell, k ≠ i → k ≠ i+1 → Disjoint P (sheet k)
  outer : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ y ∈ halfAnnulus ρ,
    |(D i j).outer e y| ≤ ρ
  shift : ∀ q ∈ stackBase a ell ρ k, ‖annulusCylinderPosition (4/5) q‖ ≤ 4 →
    ‖outerSheet (4/5) (u k) q-annulusCylinderPosition (4/5) q‖ ≤ ζ*ρ
  centre : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ‖stackPoint (a i j) (o i j) (p i j)-
    annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) (a i j))‖ ≤ ρ/32
  loc : stackCutLocal a o p ell k ρ (u k)
  near : ∀ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) → ∀ j, ∀ x ∈ stackBase a ell ρ k,
    ‖outerSheet (4/5) (u k) x-stackPoint (a i j) (o i j) (p i j)‖ ≤ 1/8192 →
    ‖outerSheet (4/5) (u k) x-stackPoint (a i j) (o i j) (p i j)‖/2 ≤
      stackRadius (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) x)
  far : ∀ x ∈ stackBase a ell ρ k, 4 ≤ ‖annulusCylinderPosition (4/5) x‖ → 3 ≤ ‖outerSheet (4/5) (u k) x‖

/-- The point is at distance at least `cρ` from the centres, and near a centre its horizontal radius in the
chart of the bridge is at least `Λρ`. The seam with the bridge is at the radius `4ρ`. -/
def cleared (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ : ℝ) (k : ℕ)
    (f : stackCylinder → ℝ) (c Λ : ℝ) (q : stackCylinder) : Prop :=
  ∀ j : stackMarks ell N k, c*ρ ≤ centreDistance (stackCentre a j) q ∧
    (centreDistance (stackCentre a j) q ≤ 20*ρ → Λ*ρ ≤ stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2)
      (p j.1.val.val j.2) (outerSheet (4/5) f q))

theorem stackRadius_mark (f : stackCylinder → ℝ) (j : stackMarks ell N k) (x : stackCylinder) :
    stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (outerSheet (4/5) f x) =
      √((markCoord a o p f j x).1^2+(markCoord a o p f j x).2^2) := by
  have h := stackCutFrame_frame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
    ((stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)).symm (outerSheet (4/5) f x))
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  unfold stackRadius
  rw [← h]
  rfl

theorem sheetSetting.cut_mem {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) {q : stackCylinder}
    (hq : q ∈ stackBase a ell ρ k) (h : ∀ j : stackMarks ell N k, centreDistance (stackCentre a j) q ≤ 16*ρ →
      4*ρ ≤ stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
        (outerSheet (4/5) (u k) q)) : q ∈ stackCut a o p ell ρ k (u k) := by
  refine ⟨hq,mem_iInter.mpr fun j => ?_⟩
  by_cases hj : 16*ρ ≤ centreDistance (stackCentre a j) q
  · exact .inl hj
  · have h' := h j (not_le.mp hj).le
    rw [stackRadius_mark] at h'
    exact .inr ((H.loc.test j hq (not_le.mp hj).le).mpr
      ((Real.le_sqrt (by positivity) (by positivity)).mp h'))

theorem sheetSetting.far_mem {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) {c Λ : ℝ}
    (hc : 1 ≤ c) (hΛ : 4 ≤ Λ) {q : stackCylinder} (h : cleared a o p ell ρ k (u k) c Λ q) :
    q ∈ stackCut a o p ell ρ k (u k) :=
  H.cut_mem hρ (fun j => le_trans (le_mul_of_one_le_left hρ.le hc) (h j).1)
    fun j hj => (mul_le_mul_of_nonneg_right hΛ hρ.le).trans ((h j).2 (by linarith))

/-- Distance to a centre in space and on the annulus. -/
theorem sheetSetting.distance {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) {q : stackCylinder}
    (hq : q ∈ stackBase a ell ρ k) (h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4) {i : ℕ}
    (hi : i ∈ Finset.Ioo 0 ell) (j : Fin (N i)) :
    |‖outerSheet (4/5) (u k) q-stackPoint (a i j) (o i j) (p i j)‖-
      centreDistance (boundaryCylinderPoint (4/5) (a i j)) q| ≤ 9/32*ρ := by
  have h₁ := H.shift q hq h4
  have h₂ := H.centre i hi j
  have h₃ := mul_le_mul_of_nonneg_right hζ hρ.le
  have e : centreDistance (boundaryCylinderPoint (4/5) (a i j)) q = ‖annulusCylinderPosition (4/5) q-
      annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) (a i j))‖ := by
    rw [← dist_eq_norm,dist_comm]
    rfl
  rw [e]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have e' : outerSheet (4/5) (u k) q-stackPoint (a i j) (o i j) (p i j)-(annulusCylinderPosition (4/5) q-
      annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) (a i j))) =
      (outerSheet (4/5) (u k) q-annulusCylinderPosition (4/5) q)-(stackPoint (a i j) (o i j) (p i j)-
        annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) (a i j))) := by abel
  rw [e']
  exact (norm_sub_le _ _).trans (by linarith)

/-- A retained point that is not on a bridge has the sheet as a neighbourhood in the surface. -/
theorem sheetSetting.surface_nhds {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1/120) {q : stackCylinder} (mem : q ∈ stackCut a o p ell ρ k (u k))
    (far : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (i = k-1 ∨ i = k) →
      16*ρ < ‖outerSheet (4/5) (u k) q-stackPoint (a i j) (o i j) (p i j)‖ ∨
        4*ρ < stackRadius (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) q)) :
    outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
      𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u k) q) := by
  have imem : outerSheet (4/5) (u k) q ∈ outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) :=
    mem_image_of_mem _ mem
  let A : Finset.Icc 1 ell ⊕ (Σ i : Finset.Ioo 0 ell, Fin (N i)) → Set ExteriorAmbient :=
    Sum.elim (fun l => outerSheet (4/5) (u l) '' stackCut a o p ell ρ l (u l))
      fun e => (D e.1 e.2).patch ρ (a e.1 e.2) (o e.1 e.2) (p e.1 e.2)
  have hA : ∀ i, IsClosed (A i) := by
    rintro (l | e)
    · exact H.closed l l.2
    · exact H.patch_closed e.1 e.1.2 e.2
  refine piece_nhds (A := A) hA (k := .inl ⟨k,H.mem⟩) ?_ ?_
  · rintro X (hX | hX)
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hX
      exact mem_iUnion.mpr ⟨.inl l,hl⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hX
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨.inr ⟨i,j⟩,hj⟩
  · rintro (l | ⟨⟨i,hi⟩,j⟩) hne hX
    · refine disjoint_left.mp (H.disjoint l l.2 fun e => hne ?_) imem hX
      congr 1
      exact Subtype.ext e.symm
    · obtain ⟨c₁,c₂,c₃⟩ := H.contact i hi j
      have arc (t : ℝ) (ht : t = 1 ∨ t = -1) (hik : i = k-1 ∨ i = k)
          (hm : outerSheet (4/5) (u k) q ∈ range ((D i j).arc ρ (a i j) (o i j) (p i j) t)) : False := by
        obtain ⟨φ,hφ⟩ := hm
        have := (stack_arc_radius hρ hρ1 (a i j) (o i j) (p i j) t (H.outer i hi j t ht) φ)
        rw [hφ] at this
        exact (far i hi j hik).elim (fun h => absurd this.2 (not_le.mpr h)) fun h => h.ne' this.1
      by_cases e₁ : k = i
      · subst e₁
        exact arc (-1) (.inr rfl) (.inr rfl) (c₁ ▸ ⟨hX,imem⟩)
      by_cases e₂ : k = i+1
      · subst e₂
        exact arc 1 (.inl rfl) (.inl (by simp)) (c₂ ▸ ⟨hX,imem⟩)
      exact disjoint_left.mp (c₃ k H.mem e₁ e₂) hX imem

/-- Points outside the seam are interior points of the retained sheet and of the sheet in the surface. -/
theorem sheetSetting.nhds {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1/120) {q : stackCylinder} (h : cleared a o p ell ρ k (u k) (3/2) (81/20) q)
    (h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4) :
    stackCut a o p ell ρ k (u k) ∈ 𝓝 q ∧
      outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
        𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u k) q) := by
  have mem := H.far_mem hρ (by norm_num) (by norm_num) h
  have cont (j : stackMarks ell N k) : ContinuousAt (centreDistance (stackCentre a j)) q :=
    (centreDistance_continuous (by norm_num : (0:ℝ) < 4/5) (by norm_num) (stackCentre a j)).continuousAt
  have dist' (j : stackMarks ell N k) := H.distance hζ hρ mem.1 h4
    (Finset.mem_Ioo.mpr ⟨j.1.2.1,j.1.val.2⟩) j.2
  constructor
  · have base : ∀ᶠ z in 𝓝 q, z ∈ stackBase a ell ρ k :=
      eventually_all.mpr fun j => ((cont j).eventually_const_lt
        (lt_of_lt_of_le (by linarith : ρ < 3/2*ρ) (h j).1)).mono fun _ hz => hz.le
    have cs : ContinuousAt (outerSheet (4/5) (u k)) q := H.loc.cont.continuousAt base
    have ev : ∀ᶠ z in 𝓝 q, ∀ j : stackMarks ell N k, centreDistance (stackCentre a j) z ≤ 16*ρ →
        4*ρ ≤ stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
          (outerSheet (4/5) (u k) z) := by
      refine eventually_all.mpr fun j => ?_
      by_cases hj : centreDistance (stackCentre a j) q ≤ 20*ρ
      · obtain ⟨L,hL,lip⟩ := stackRadius_lipschitz
        have h₁ := (h j).2 hj
        have h₂ := (abs_le.mp (dist' j)).2
        change _-centreDistance (stackCentre a j) q ≤ _ at h₂
        have c₁ : Tendsto (fun z => ‖outerSheet (4/5) (u k) z-outerSheet (4/5) (u k) q‖) (𝓝 q) (𝓝 0) := by
          exact tendsto_iff_norm_sub_tendsto_zero.mp cs
        have p₁ : 0 < ρ/(20*(L+1)) := by positivity
        filter_upwards [c₁.eventually_lt_const p₁] with z hz _
        have b : (L+1)*‖outerSheet (4/5) (u k) z-outerSheet (4/5) (u k) q‖ ≤ ρ/20 := by
          have := mul_le_mul_of_nonneg_left hz.le (by linarith : 0 ≤ L+1)
          have e : (L+1)*(ρ/(20*(L+1))) = ρ/20 := by field_simp
          rwa [e] at this
        have n0 := norm_nonneg (outerSheet (4/5) (u k) z-outerSheet (4/5) (u k) q)
        have b' : ‖outerSheet (4/5) (u k) z-outerSheet (4/5) (u k) q‖ ≤ ρ/20 := by
          have := mul_nonneg hL n0
          linarith
        have t := norm_sub_le_norm_sub_add_norm_sub (outerSheet (4/5) (u k) z) (outerSheet (4/5) (u k) q)
          (stackPoint (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2))
        have l := (abs_le.mp (lip (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
          (outerSheet (4/5) (u k) z) (outerSheet (4/5) (u k) q) (by linarith) (by linarith)).2).1
        linarith
      · filter_upwards [(cont j).eventually_const_lt (lt_of_le_of_lt (by linarith) (not_le.mp hj) :
          16*ρ < _)] with z hz hz'
        exact absurd hz' (not_le.mpr hz)
    filter_upwards [base,ev] with z h₁ h₂ using H.cut_mem hρ h₁ h₂
  · refine H.surface_nhds hρ hρ1 mem fun i hi j hik => ?_
    have hi' := Finset.mem_Ioo.mp hi
    have h₁ := (h ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,j⟩).2
    have h₂ := (abs_le.mp (H.distance hζ hρ mem.1 h4 hi j)).1
    change centreDistance (boundaryCylinderPoint (4/5) (a i j)) q ≤ 20*ρ → 81/20*ρ ≤
      stackRadius (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) q) at h₁
    by_cases hj : centreDistance (boundaryCylinderPoint (4/5) (a i j)) q ≤ 20*ρ
    · exact .inr (lt_of_lt_of_le (by linarith) (h₁ hj))
    · exact .inl (by linarith [not_le.mp hj])

/-- The scale function is bounded, bounded below by `5ρ` and controlled by the distance to each centre. -/
theorem sheetSetting.scale {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}
    {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hR : stackingScale a o p ell ρ δ u D s R)
    (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hρδ : 40*ρ ≤ δ)
    {q : stackCylinder} (h : cleared a o p ell ρ k (u k) (3/2) 4 q)
    (h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4) :
    ρ/2 ≤ R (outerSheet (4/5) (u k) q) ∧ R (outerSheet (4/5) (u k) q) ≤ 5 ∧
      ∀ j : stackMarks ell N k, R (outerSheet (4/5) (u k) q) ≤ 10/δ*centreDistance (stackCentre a j) q := by
  have mem := H.far_mem hρ (by norm_num) le_rfl h
  obtain ⟨g₁,_,g₃,_⟩ := hR.2.2 k H.mem q mem
  set X := outerSheet (4/5) (u k) q with hX
  have rad := (position_radius q).1.trans h4
  have dst (i : ℕ) (hi : i ∈ Finset.Ioo 0 ell) (hik : i = k-1 ∨ i = k) (j : Fin (N i)) :
      ρ ≤ ‖X-stackPoint (a i j) (o i j) (p i j)‖ ∧ ‖X-stackPoint (a i j) (o i j) (p i j)‖ ≤
        2*centreDistance (boundaryCylinderPoint (4/5) (a i j)) q := by
    have hi' := Finset.mem_Ioo.mp hi
    have h₁ := (h ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,j⟩).1
    have h₂ := abs_le.mp (H.distance hζ hρ mem.1 h4 hi j)
    change 3/2*ρ ≤ centreDistance (boundaryCylinderPoint (4/5) (a i j)) q at h₁
    exact ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  have bounds : ρ/2 ≤ R X ∧ R X ≤ 5 := by
    by_cases ex : ∃ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) ∧ ∃ j,
        ‖X-stackPoint (a i j) (o i j) (p i j)‖ ≤ δ
    · obtain ⟨i,hi,hik,j,hj⟩ := ex
      obtain ⟨_,e₁,e₂⟩ := g₁ i hi hik j hj
      have := (dst i hi hik j).1
      exact ⟨le_trans (by linarith) e₁,e₂.trans (by linarith)⟩
    · obtain ⟨e₁,e₂⟩ := g₃ fun i hi hik j => by
        by_contra! hlt
        exact ex ⟨i,hi,hik,j,hlt.le⟩
      exact ⟨le_trans (by linarith) e₁,e₂.trans (by linarith)⟩
  refine ⟨bounds.1,bounds.2,?_⟩
  rintro ⟨⟨⟨i,hi₂⟩,hi₁,hik⟩,j⟩
  have hi : i ∈ Finset.Ioo 0 ell := Finset.mem_Ioo.mpr ⟨hi₁,hi₂⟩
  change R X ≤ 10/δ*centreDistance (boundaryCylinderPoint (4/5) (a i j)) q
  obtain ⟨d₁,d₂⟩ := dst i hi hik j
  have c0 : 0 ≤ centreDistance (boundaryCylinderPoint (4/5) (a i j)) q := dist_nonneg
  have big : 80 ≤ 10/δ := by rw [le_div_iff₀ hδ]; linarith
  by_cases hj : ‖X-stackPoint (a i j) (o i j) (p i j)‖ ≤ δ
  · have e₂ := (g₁ i hi hik j hj).2.2
    have := mul_le_mul_of_nonneg_right big c0
    refine (e₂.trans ?_).trans this
    linarith
  · have : δ ≤ 2*centreDistance (boundaryCylinderPoint (4/5) (a i j)) q := by linarith [not_le.mp hj]
    refine bounds.2.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith

/-- **The surface at the points of its sheets in the compact part, away from the bridges.** -/
theorem stack_sheet_point (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) : ∃ κ₀ ζ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧
    0 < ζ ∧ ∀ {α ρ₀ : ℝ}, 0 < α →
    α < 1 → 0 < ρ₀ → ∃ κ C ε : ℝ, 0 < κ ∧ 0 < C ∧ 0 < ε ∧
      ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ}
        {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
        {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
        0 < ρ → ρ ≤ ε → sheetSetting a o p ell ρ ζ u D k → stackingScale a o p ell ρ δ u D s R →
        ∀ {b B : ℝ} {w : stackMarks ell N k → ℝ}, 0 ≤ B →
          wallBound α ρ₀ κ₀ (ρ^2) B (markAngle (ell := ell) (k := k) a)
            (wallField b (markAngle (ell := ell) (k := k) a) w) →
          (∀ r : ℝ, 0 < r → ∀ (x : Plane) (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) r),
            u k (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) =
              wallField b (markAngle (ell := ell) (k := k) a) w x) →
        ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
          unitNormalOn (stackSurface a o p ell ρ u D) ν →
          (∀ X ∈ stackSurface a o p ell ρ u D, curvatureAt (stackSurface a o p ell ρ u D) (ν X) X (H X)) →
        ∀ q : stackCylinder, cleared a o p ell ρ k (u k) 2 (41/10) q →
          ‖annulusCylinderPosition (4/5) q‖ ≤ 3 →
          sourceBoundAt (stackSurface a o p ell ρ u D) (R (outerSheet (4/5) (u k) q)) α κ (C*B)
            (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X) (outerSheet (4/5) (u k) q) := by
  obtain ⟨K₃,hK₃,lipR⟩ := stackingScale_lipschitz hδ hδ1 (by norm_num : (0:ℝ) ≤ 4)
  obtain ⟨L,hL,rad⟩ := stackRadius_lipschitz
  let m := 72+24000*L
  have hm : 72 ≤ m := by unfold m; linarith
  let K₂ := 10*m/δ
  have hK₂ : 5760 ≤ K₂ := by unfold K₂; rw [le_div_iff₀ hδ]; linarith
  have p₂ : 0 < K₂ := by linarith
  refine ⟨(1/(2*K₂))^2,1/(80*(L+4)),by positivity,?_,by positivity,?_⟩
  · refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  intro α ρ₀ ha ha1 hρ₀
  let ρ₁ := min (ρ₀/2) (1/12)
  have hρ₁ : 0 < ρ₁ := by unfold ρ₁; positivity
  let K₁ := 8*K₃+K₂+5/ρ₁
  have q₁ : 0 < 5/ρ₁ := by positivity
  have hK₁ : 1 ≤ K₁ := by unfold K₁; linarith
  refine ⟨1/(1024*K₁),512*K₁*(3*(16*K₁)^2),min ρ₁ (min (δ/40) (1/400000)),by positivity,by positivity,by positivity,?_⟩
  intro N a o p ell ρ u D k s R hρ hρε set hR b B w hB est val ν H hν hH q hq h3
  have e₁ : ρ ≤ ρ₁ := hρε.trans (min_le_left _ _)
  have e₂ : 40*ρ ≤ δ := by linarith [hρε.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have e₃ : ρ ≤ 1/400000 := hρε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hζ : 1/(80*(L+4)) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq' : cleared a o p ell ρ k (u k) (3/2) 4 q := fun j =>
    ⟨le_trans (by linarith) (hq j).1,fun h => le_trans (by linarith) ((hq j).2 h)⟩
  have qmem := set.far_mem hρ (by norm_num) (by norm_num) hq
  set X := outerSheet (4/5) (u k) q with hX
  obtain ⟨R₁,R₂,R₃⟩ := set.scale hζ hR hρ hδ hδ1 e₂ hq' (h3.trans (by norm_num))
  rw [← hX] at R₁ R₂ R₃
  have R0 : 0 < R X := by linarith
  let r := min (R X/K₂) ρ₁
  have hr : 0 < r := by unfold r; positivity
  have r₁ : K₂*r ≤ R X := by
    have := min_le_left (R X/K₂) ρ₁
    rwa [le_div_iff₀ p₂,mul_comm] at this
  have r₂ : r ≤ ρ₁ := min_le_right _ _
  have r₃ : r ≤ 1/12 := r₂.trans (min_le_right _ _)
  have r₄ : 2*r ≤ ρ₀ := by linarith [r₂.trans (min_le_left _ _)]
  have r₅ : (1/(2*K₂))^2*ρ^2 ≤ r^2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (le_min ?_ ?_) 2
    · have e : 1/(2*K₂)*ρ = ρ/2/K₂ := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right R₁ p₂.le
    · refine le_trans (mul_le_of_le_one_left hρ.le ?_) e₁
      rw [div_le_one (by positivity)]
      linarith
  have r₆ : R X ≤ K₁*r := by
    rcases min_choice (R X/K₂) ρ₁ with e | e
    · have : r = R X/K₂ := e
      calc R X = K₂*r := by rw [this]; field_simp
        _ ≤ K₁*r := mul_le_mul_of_nonneg_right (by unfold K₁; linarith) hr.le
    · have : r = ρ₁ := e
      calc R X ≤ 5/ρ₁*r := by rw [this,div_mul_cancel₀ _ hρ₁.ne']; exact R₂
        _ ≤ K₁*r := mul_le_mul_of_nonneg_right (by unfold K₁; linarith) hr.le
  -- the lifted point
  let x : Plane := (q.1,Real.Angle.toReal q.2)
  have hx : x ∈ upperHalf T₀ := q.1.2
  have ex : cylinderPoint T₀ x = q := by
    rw [cylinderPoint_eq hx]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  have posn (y : Plane) (hy : y ∈ upperHalf T₀) :
      annulusCylinderPosition (4/5) (cylinderPoint T₀ y) = annulusPosition (4/5) y.1 y.2 := by
    rw [cylinderPoint_eq hy]
    exact annulusCylinderPosition_coe _ _ _
  have px : ‖annulusPosition (4/5) x.1 x.2‖ ≤ 3 := by rw [← posn x hx,ex]; exact h3
  have K₀ (j : stackMarks ell N k) : m*r ≤ centreDistance (stackCentre a j) q := by
    have h := r₁.trans (R₃ j)
    have e : K₂*r = 10/δ*(m*r) := by unfold K₂; ring
    rw [e] at h
    exact le_of_mul_le_mul_left h (by positivity)
  have near (y : Plane) (hy : y ∈ upperHalf T₀ ∩ closedBall x r) :
      dist x y ≤ r ∧ |annulusRadius (4/5) x.1-annulusRadius (4/5) y.1| ≤ 8*dist x y ∧
      ‖annulusPosition (4/5) x.1 x.2-annulusPosition (4/5) y.1 y.2‖ ≤ 12*dist x y := by
    have d : dist x y ≤ r := mem_closedBall'.mp hy.2
    exact ⟨d,annulus_chord_upper stack_neck hx hy.1 (by linarith) (by linarith)⟩
  have reg (y : Plane) (hy : y ∈ upperHalf T₀ ∩ closedBall x r) :
      ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4 ∧
      cleared a o p ell ρ k (u k) (3/2) (81/20) (cylinderPoint T₀ y) := by
    obtain ⟨d,_,c⟩ := near y hy
    have g₁ : ‖annulusPosition (4/5) y.1 y.2‖ ≤ 4 := by
      have := norm_le_norm_sub_add (annulusPosition (4/5) y.1 y.2) (annulusPosition (4/5) x.1 x.2)
      rw [norm_sub_rev] at this
      linarith
    have pq : annulusCylinderPosition (4/5) q = annulusPosition (4/5) x.1 x.2 := by rw [← posn x hx,ex]
    have pd : dist (annulusCylinderPosition (4/5) q) (annulusCylinderPosition (4/5) (cylinderPoint T₀ y)) ≤
        12*r := by
      rw [dist_eq_norm,posn y hy.1,pq]
      linarith
    have cmp (j : stackMarks ell N k) :
        centreDistance (stackCentre a j) q ≤ centreDistance (stackCentre a j) (cylinderPoint T₀ y)+12*r ∧
        centreDistance (stackCentre a j) (cylinderPoint T₀ y) ≤ centreDistance (stackCentre a j) q+12*r ∧
        72*r ≤ centreDistance (stackCentre a j) q := by
      have h₃ := dist_triangle_right (annulusCylinderPosition (4/5) (stackCentre a j))
        (annulusCylinderPosition (4/5) q) (annulusCylinderPosition (4/5) (cylinderPoint T₀ y))
      have h₄ := dist_triangle (annulusCylinderPosition (4/5) (stackCentre a j))
        (annulusCylinderPosition (4/5) q) (annulusCylinderPosition (4/5) (cylinderPoint T₀ y))
      exact ⟨h₃.trans (add_le_add_right pd _),h₄.trans (add_le_add_right pd _),
        (mul_le_mul_of_nonneg_right hm hr.le).trans (K₀ j)⟩
    have ybase : cylinderPoint T₀ y ∈ stackBase a ell ρ k := fun j => by
      obtain ⟨c₁,_,c₃⟩ := cmp j
      have := (hq j).1
      linarith
    refine ⟨g₁,?_⟩
    intro j
    obtain ⟨c₁,c₂,c₃⟩ := cmp j
    have h₁ := (hq j).1
    refine ⟨by linarith,fun hj => ?_⟩
    have hi : j.1.val.val ∈ Finset.Ioo 0 ell := Finset.mem_Ioo.mpr ⟨j.1.2.1,j.1.val.2⟩
    have dy := abs_le.mp (set.distance hζ hρ ybase (by rw [posn y hy.1]; exact g₁) hi j.2)
    change _ ≤ _-centreDistance (stackCentre a j) (cylinderPoint T₀ y) ∧
      _-centreDistance (stackCentre a j) (cylinderPoint T₀ y) ≤ _ at dy
    have big : centreDistance (stackCentre a j) q ≤ 24*ρ := by linarith
    by_cases hqj : centreDistance (stackCentre a j) q ≤ 20*ρ
    · have dx := abs_le.mp (set.distance hζ hρ qmem.1 (h3.trans (by norm_num)) hi j.2)
      change _ ≤ _-centreDistance (stackCentre a j) q ∧ _-centreDistance (stackCentre a j) q ≤ _ at dx
      have l := (abs_le.mp (rad (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
        (outerSheet (4/5) (u k) q) (outerSheet (4/5) (u k) (cylinderPoint T₀ y)) (by linarith)
        (by linarith)).2).2
      have s₁ := set.shift q qmem.1 (h3.trans (by norm_num))
      have s₂ := set.shift _ ybase (by rw [posn y hy.1]; exact g₁)
      have s₃ : ‖outerSheet (4/5) (u k) q-outerSheet (4/5) (u k) (cylinderPoint T₀ y)‖ ≤
          12*r+2*(1/(80*(L+4))*ρ) := by
        have e : outerSheet (4/5) (u k) q-outerSheet (4/5) (u k) (cylinderPoint T₀ y) =
            (outerSheet (4/5) (u k) q-annulusCylinderPosition (4/5) q)+
            (annulusCylinderPosition (4/5) q-annulusCylinderPosition (4/5) (cylinderPoint T₀ y))-
            (outerSheet (4/5) (u k) (cylinderPoint T₀ y)-
              annulusCylinderPosition (4/5) (cylinderPoint T₀ y)) := by abel
        rw [dist_eq_norm] at pd
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have := norm_add_le (outerSheet (4/5) (u k) q-annulusCylinderPosition (4/5) q)
          (annulusCylinderPosition (4/5) q-annulusCylinderPosition (4/5) (cylinderPoint T₀ y))
        linarith
      have s₄ := mul_le_mul_of_nonneg_left s₃ hL
      have s₅ : L*r ≤ ρ/1000 := by
        have := K₀ j
        have e : m*r = 72*r+24000*(L*r) := by unfold m; ring
        rw [e] at this
        linarith
      have s₆ : L*(1/(80*(L+4))*ρ) ≤ ρ/80 := by
        have e : L*(1/(80*(L+4))*ρ) = L/(L+4)*(ρ/80) := by field_simp
        rw [e]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      have s₇ : L*(12*r+2*(1/(80*(L+4))*ρ)) = 12*(L*r)+2*(L*(1/(80*(L+4))*ρ)) := by ring
      have := (hq j).2 hqj
      linarith
    · have n := set.near j.1.val.val hi j.1.2.2 j.2 _ ybase (by linarith)
      linarith [not_le.mp hqj]
  have main := sheet_source_at (u := u k) (cut := stackCut a o p ell ρ k (u k)) (K₁ := K₁)
    (κ := 1/(1024*K₁)) (r := r) (R := R) (x := x) est val hν hH set.embedding
    (fun Y hY => .inl (mem_iUnion.mpr ⟨⟨k,set.mem⟩,hY⟩)) ha ha1 hB hr (by linarith) r₄ r₅ hx ?_ hK₁ ?_
    (by positivity) (by rw [ex]; exact R0) (by rw [ex]; exact r₆) ?_
  · rw [ex] at main
    have e : 512*K₁*(3*(16*K₁)^2)*B = 512*K₁*(3*(16*K₁)^2*B) := by ring
    rw [e]
    exact main
  · intro y hy
    obtain ⟨g₁,g₂⟩ := reg y hy
    obtain ⟨d,_⟩ := near y hy
    refine ⟨⟨hy.1,fun j => ?_⟩,g₁,set.nhds hζ hρ (by linarith) g₂ (by rw [posn y hy.1]; exact g₁)⟩
    have h₁ := ((mul_le_mul_of_nonneg_right hm hr.le).trans (K₀ j)).trans
      (centre_separation _ q (by linarith))
    have h₂ := angleChord_lift_lipschitz (-markAngle a j+x.2) (-markAngle a j+y.2)
    have e : ((-markAngle a j+x.2 : ℝ) : Real.Angle) =
        ((HSub.hSub (α := AddCircle (2*Real.pi)) (β := AddCircle (2*Real.pi)) q.2 (a j.1.val.val j.2)) : Real.Angle) := by
      rw [Real.Angle.coe_add,Real.Angle.coe_neg]
      change -((Real.Angle.toReal (a j.1.val.val j.2) : ℝ) : Real.Angle)+
        ((Real.Angle.toReal q.2 : ℝ) : Real.Angle) = _
      rw [Real.Angle.coe_toReal,Real.Angle.coe_toReal]
      exact neg_add_eq_sub (α := AddCircle (2*Real.pi)) _ _
    have h₃ : |x.1-y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
    have h₄ : |x.2-y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
    rw [e,add_sub_add_left_eq_sub] at h₂
    have h₅ := (abs_le.mp h₂).2
    have h₆ := (abs_le.mp h₃).2
    change 72*r ≤ 9*(x.1-T₀+_) at h₁
    linarith
  · rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    linarith
  · intro y hy
    obtain ⟨g₁,g₂⟩ := reg y hy
    obtain ⟨_,d₁,_⟩ := near y hy
    have ry := (position_radius (cylinderPoint T₀ y)).1
    rw [posn y hy.1] at ry
    have e : ((cylinderPoint T₀ y).1 : ℝ) = y.1 := max_eq_right hy.1
    have h := lipR hR k set.mem q qmem
      (cylinderPoint T₀ y) (set.far_mem hρ (by norm_num) (by norm_num) g₂)
      ((position_radius q).1.trans (by linarith)) (ry.trans g₁)
    rw [ex]
    refine h.trans ?_
    rw [e]
    have n₀ := norm_nonneg (outerSheet (4/5) (u k) q-outerSheet (4/5) (u k) (cylinderPoint T₀ y))
    have m₀ : (0:ℝ) ≤ dist x y := dist_nonneg
    change _ ≤ 8*dist x y at d₁
    refine (mul_le_mul_of_nonneg_left (add_le_add_right d₁ _) (by linarith)).trans ?_
    calc K₃*(‖outerSheet (4/5) (u k) q-outerSheet (4/5) (u k) (cylinderPoint T₀ y)‖+8*dist x y) ≤
        8*K₃*(‖outerSheet (4/5) (u k) q-outerSheet (4/5) (u k) (cylinderPoint T₀ y)‖+dist x y) := by
          have := mul_nonneg (by linarith : 0 ≤ K₃) n₀
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold K₁; linarith) (by positivity)

end SteklovLean.Realization.Finite.StackOuter
