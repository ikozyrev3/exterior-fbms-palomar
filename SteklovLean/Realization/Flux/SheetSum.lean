module

public import SteklovLean.Realization.Flux.EndSheets
public import SteklovLean.Realization.Flux.JumpFlux

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

/-!
# The fluxes of the bridges of one sheet

`sheet_period`: the sum of the fluxes through the tails of all bridges of a sheet is the flux through every large circle of its end.
`sheet_sum`: if the flux through the circles of the end tends to zero, this sum vanishes.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Pointwise
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
open _root_.SteklovLean.Realization.Flux.EndDecay
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "E3" => ExteriorAmbient
local notation "T₀" => Real.artanh (4/5 : ℝ)

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
  {j : stackMarks ell N k} {g : Plane → stackCylinder} {φj : ℝ}
variable {β : Phase × ℝ → Phase} {ν : E3 → E3} {R w : E3 → ℝ}

theorem cylinderPoint_periodic (t θ : ℝ) (n : ℤ) : cylinderPoint T₀ (t,θ+n*(2*Real.pi)) = cylinderPoint T₀ (t,θ) := by
  refine Prod.ext rfl ?_
  change ((θ+n*(2*Real.pi) : ℝ) : Real.Angle) = (θ : Real.Angle)
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨n,by ring⟩

/-- The points of the edge over the interval are close to the mark. -/
theorem interval_close (C : circleSetting a o p ell ρ u k j g φj) (H : sheetSetting a o p ell ρ ζ u D k)
    (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192) {θ : ℝ} (h : θ ∈ Icc (leftEnd a ρ j g φj) (rightEnd a ρ j g φj)) :
    centreDistance (stackCentre a j) (cylinderPoint T₀ (T₀,θ)) ≤ 15*ρ := by
  have m₁ : -(Real.pi/2) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := left_mem_Icc.mpr (by linarith [Real.pi_pos])
  have m₂ : Real.pi/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := right_mem_Icc.mpr (by linarith [Real.pi_pos])
  have pi3 := Real.pi_gt_three
  have cd (θ : ℝ) : centreDistance (stackCentre a j) (cylinderPoint T₀ (T₀,θ)) = 4/5*angleChord (((θ-φj : ℝ)) : Real.Angle) := by
    rw [Real.Angle.coe_sub,C.angle,← boundary_centreDistance]
    unfold stackCentre
    rw [cylinderPoint_eq (show T₀ ≤ ((T₀,θ) : Plane).1 from le_rfl)]
    rfl
  have mono {x y : ℝ} (hxy : |x| ≤ |y|) (hy : |y| ≤ Real.pi) : angleChord ((x : ℝ) : Real.Angle) ≤ angleChord ((y : ℝ) : Real.Angle) := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change angleChord _^2 ≤ angleChord _^2
    rw [chord_sq_cos,chord_sq_cos,Real.Angle.cos_coe,Real.Angle.cos_coe]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hy hxy
    rw [Real.cos_abs,Real.cos_abs] at this
    linarith
  -- the two end points
  have ends (φ : ℝ) (m : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) (hφ : φ = Real.pi/2 ∨ φ = -(Real.pi/2)) :
      4/5*angleChord ((((liftedCircle a ρ j g φj φ).2-φj : ℝ)) : Real.Angle) ≤ 15*ρ := by
    have c := C.close φ m
    rw [show liftedCircle a ρ j g φj φ = (T₀,(liftedCircle a ρ j g φj φ).2) from Prod.ext (circle_edge C H hρ hφ) rfl,cd] at c
    exact c
  have c₁ := (circle_angle C hρ1 m₁).1
  have c₂ := (circle_angle C hρ1 m₂).1
  rw [cd]
  rcases le_total 0 (θ-φj) with s | s
  · refine (mul_le_mul_of_nonneg_left (mono (y := rightEnd a ρ j g φj-φj) ?_ (c₂.trans (by linarith))) (by norm_num)).trans (ends _ m₂ (.inl rfl))
    rw [abs_of_nonneg s]
    exact (by linarith [h.2] : _ ≤ rightEnd a ρ j g φj-φj).trans (le_abs_self _)
  · refine (mul_le_mul_of_nonneg_left (mono (y := leftEnd a ρ j g φj-φj) ?_ (c₁.trans (by linarith))) (by norm_num)).trans (ends _ m₁ (.inr rfl))
    rw [abs_of_nonpos s]
    exact (by linarith [h.1] : _ ≤ -(leftEnd a ρ j g φj-φj)).trans (neg_le_abs _)

/-- The intervals of different marks are disjoint, also after a translation by periods. -/
theorem intervals_disjoint {i j : stackMarks ell N k} (hij : i ≠ j) {gi gj : Plane → stackCylinder} {φi φj : ℝ}
    (Ci : circleSetting a o p ell ρ u k i gi φi) (Cj : circleSetting a o p ell ρ u k j gj φj) (H : sheetSetting a o p ell ρ ζ u D k)
    (A : markAtlas a o p ell k ρ (u k)) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192) :
    rightEnd a ρ i gi φi < leftEnd a ρ j gj φj ∨ rightEnd a ρ j gj φj < leftEnd a ρ i gi φi := by
  by_contra! h
  have li := (circle_interval Ci H A hρ hρ1).1
  have lj := (circle_interval Cj H A hρ hρ1).1
  let θ := max (leftEnd a ρ i gi φi) (leftEnd a ρ j gj φj)
  have h₁ := interval_close Ci H hρ hρ1 (θ := θ) ⟨le_max_left _ _,max_le li.le h.1⟩
  have h₂ := interval_close Cj H hρ hρ1 (θ := θ) ⟨le_max_right _ _,max_le h.2 lj.le⟩
  linarith [other_mark H (by linarith : centreDistance (stackCentre a i) _ ≤ 16*ρ) hij.symm]

theorem leftEnd_shift (x : ℝ) : leftEnd a ρ j g (φj+x) = leftEnd a ρ j g φj+x := by
  change φj+x+_ = φj+_+x; ring


/-- The angles of the marks, so that the intervals are in one period that ends with an interval. -/
theorem choose_angles {g : stackMarks ell N k → Plane → stackCylinder} (j₀ : stackMarks ell N k)
    (C : ∀ j (φ : ℝ), (φ : Real.Angle) = a j.1.val.val j.2 → circleSetting a o p ell ρ u k j (g j) φ) (H : sheetSetting a o p ell ρ ζ u D k)
    (A : markAtlas a o p ell k ρ (u k)) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192) :
    ∃ (B : ℝ) (φ : stackMarks ell N k → ℝ), ∀ j, (φ j : Real.Angle) = a j.1.val.val j.2 ∧ B ≤ leftEnd a ρ j (g j) (φ j) ∧
      rightEnd a ρ j (g j) (φ j) ≤ B+2*Real.pi := by
  have pi3 := Real.pi_gt_three
  let b : stackMarks ell N k → ℝ := fun j => (a j.1.val.val j.2).toReal
  have hb (j) : ((b j : ℝ) : Real.Angle) = a j.1.val.val j.2 := Real.Angle.coe_toReal _
  let B := rightEnd a ρ j₀ (g j₀) (b j₀)-2*Real.pi
  have i₀ := circle_interval (C j₀ _ (hb j₀)) H A hρ hρ1
  have ex (j) : ∃ x : ℝ, (x : Real.Angle) = a j.1.val.val j.2 ∧ B ≤ leftEnd a ρ j (g j) x ∧ rightEnd a ρ j (g j) x ≤ B+2*Real.pi := by
    by_cases e : j = j₀
    · subst e
      exact ⟨b j,hb j,by linarith,by linarith⟩
    · obtain ⟨n,hn,-⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < 2*Real.pi by linarith) (leftEnd a ρ j (g j) (b j)) B
      have hc : ((b j+n • (2*Real.pi) : ℝ) : Real.Angle) = a j.1.val.val j.2 := by
        rw [← hb j]
        exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨n,by rw [zsmul_eq_mul]; ring⟩
      rw [← leftEnd_shift] at hn
      refine ⟨_,hc,hn.1.le,?_⟩
      rcases intervals_disjoint e (C j _ hc) (C j₀ _ (hb j₀)) H A hρ hρ1 with h | h
      · linarith
      · linarith [hn.2]
  choose φ hφ using ex
  exact ⟨B,φ,hφ⟩

/-- The flux form of the sheet is periodic. -/
theorem edgeForm_periodic (K : E3 → E3) (f : stackCylinder → ℝ) (v : Plane) (t θ : ℝ) :
    edgeForm K (graphOver β ν w ∘ sheetMap f) (upperHalf T₀) v (t,θ+2*Real.pi) =
      edgeForm K (graphOver β ν w ∘ sheetMap f) (upperHalf T₀) v (t,θ) := by
  let Γ := graphOver β ν w ∘ sheetMap f
  let c : Plane := (0,2*Real.pi)
  have per (y : Plane) : Γ (y+c) = Γ y := by
    have := cylinderPoint_periodic (y.1) (y.2) 1
    rw [Int.cast_one,one_mul] at this
    change graphOver β ν w (outerSheet (4/5) f (cylinderPoint T₀ (y+c))) = graphOver β ν w (outerSheet (4/5) f (cylinderPoint T₀ y))
    rw [show y+c = (y.1,y.2+2*Real.pi) from Prod.ext (add_zero _) rfl,this]
  have sh : c +ᵥ upperHalf T₀ = upperHalf T₀ := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change T₀ ≤ -0+y.1 ↔ T₀ ≤ y.1
    rw [neg_zero,zero_add]
  have d : fderivWithin ℝ Γ (upperHalf T₀) ((t,θ)+c) = fderivWithin ℝ Γ (upperHalf T₀) (t,θ) := by
    have h := fderivWithin_comp_add_right (𝕜 := ℝ) (f := Γ) (s := upperHalf T₀) (x := (t,θ)) c
    rw [sh] at h
    rw [← h]
    exact congrArg (fun F => fderivWithin ℝ F (upperHalf T₀) (t,θ)) (funext per)
  have e : ((t,θ+2*Real.pi) : Plane) = (t,θ)+c := Prod.ext (add_zero _).symm rfl
  unfold edgeForm coreForm
  rw [e]
  change ⟪K (Γ ((t,θ)+c)),_⟫ = ⟪K (Γ (t,θ)),_⟫
  rw [per,d]

/-- The points of the edge outside the intervals are inner points of the region. -/
theorem edge_region {g : stackMarks ell N k → Plane → stackCylinder} {φ : stackMarks ell N k → ℝ}
    (C : ∀ j, circleSetting a o p ell ρ u k j (g j) (φ j)) (H : sheetSetting a o p ell ρ ζ u D k)
    (A : markAtlas a o p ell k ρ (u k)) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192) {B θ : ℝ} (h₁ : B ≤ θ) (h₂ : θ ≤ B+2*Real.pi)
    (l : ∀ j, B ≤ leftEnd a ρ j (g j) (φ j) ∧ rightEnd a ρ j (g j) (φ j) ≤ B+2*Real.pi)
    (out : ∀ j, θ ≤ leftEnd a ρ j (g j) (φ j) ∨ rightEnd a ρ j (g j) (φ j) ≤ θ) :
    sheetRegion a o p ell ρ k (u k) ∈ 𝓝[upperHalf T₀] ((T₀,θ) : Plane) := by
  have pi0 := Real.pi_pos
  refine sheetSetting.region_nhds H A hρ (by linarith) (c := 83/20) (by norm_num) (show T₀ ≤ ((T₀,θ) : Plane).1 from le_rfl) ?_
  refine sheetSetting.column H hρ (by linarith) (by norm_num) (t₁ := T₀) (fun j t ht b n => ?_) le_rfl
  refine circle_outside (C j) H A hρ hρ1 (fun i => ?_) ht b n
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hi
    right; nlinarith [(l j).2]
  · simpa using out j
  · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    left; nlinarith [(l j).1]

/-- The data at one mark of a sheet: the tail of its bridge, on which the source vanishes, and a curve on the tail. -/
structure markTail (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ ζ C : ℝ)
    (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge) (R q : E3 → ℝ) (k : ℕ) (j : stackMarks ell N k)
    (e : ℝ) (c : ℝ → ℝ) : Prop where
  seam : ∃ g, seamData a o p ell ρ ζ e u D k j g
  regular : heightsRegular (D j.1.val.val j.2) ρ
  tail : halfTail (stackSurface a o p ell ρ u D) R (D j.1.val.val j.2) ρ
    (stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)) C
  source : ∀ y ∈ halfPlane ∩ ring ρ (4*ρ),
    q (0+stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (collarGraph (D j.1.val.val j.2) ρ e y)) = 0
  smooth : ContDiff ℝ 2 c
  low : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), c φ ∈ Ioo ρ (4*ρ)

/-- **The sum of the fluxes of the bridges of a sheet is the flux through the circles of the end.** -/
theorem sheet_period {C : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (A : markAtlas a o p ell k ρ (u k)) (ne : Nonempty (stackMarks ell N k))
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)))
    (G : smallGraph (stackSurface a o p ell ρ u D) β ν R w) (hR : ∀ X ∈ stackSurface a o p ell ρ u D, 0 < R X) {q : E3 → ℝ}
    (eq : sourceEq (stackSurface a o p ell ρ u D) β ν R w q) (q0 : ∀ x ∈ stackCut a o p ell ρ k (u k), q (outerSheet (4/5) (u k) x) = 0)
    {e : stackMarks ell N k → ℝ} {c : stackMarks ell N k → ℝ → ℝ} (tl : ∀ j, markTail a o p ell ρ ζ C u D R q k j (e j) (c j))
    {K : E3 → E3} (hK : killing K) (tan : ∀ X, ⟪K X,X⟫ = 0) {T : ℝ} (hT : T₀+1 ≤ T) :
    ∑ j, curveFlux K (graphOver β ν w ∘ fun y => 0+stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
        (collarGraph (D j.1.val.val j.2) ρ (e j) y)) halfPlane (c j) (Real.pi/2) =
      ∫ s in (0:ℝ)..2*Real.pi, edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) (0,1) (T,s) := by
  classical
  choose g S using fun j => (tl j).seam
  obtain ⟨j₀⟩ := ne
  obtain ⟨B,φ,hφ⟩ := choose_angles (g := g) j₀ (fun j x hx => circle_setting (S j) A hx) H A hρ hρ1
  have Cs (j) := circle_setting (S j) A (hφ j).1
  let P := edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) (0,1)
  let Q := edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) (1,0)
  have cl : closedForm (sheetRegion a o p ell ρ k (u k)) P Q T := sheet_closed H hζ hρ hρ1 ext G hR eq q0 hK T
  have level := region_level (a := a) (o := o) (p := p) (ell := ell) (k := k) (f := u k) (show ρ ≤ 1/400 by linarith) hT
  have hT' : T₀ ≤ T := by linarith
  have per := cl.period level (p := 2*Real.pi) (fun θ => edgeForm_periodic K (u k) (0,1) T θ) (t := T₀) (θ := B)
    (fun s _ => edgeForm_periodic K (u k) (1,0) s B) hT'
  rw [← per]
  symm
  refine sum_jumps (f := fun θ => primitive P Q T (T₀,θ)) (l := fun j => leftEnd a ρ j (g j) (φ j)) (r := fun j => rightEnd a ρ j (g j) (φ j))
    Finset.univ (by linarith [Real.pi_pos]) (fun j _ => ⟨(hφ j).2.1,(circle_interval (Cs j) H A hρ hρ1).1,(hφ j).2.2⟩)
    (fun i _ j _ hij => ?_) (fun x y hx hxy hy out => ?_) (fun j _ => ?_)
  · rcases intervals_disjoint hij (Cs i) (Cs j) H A hρ hρ1 with h | h
    · exact .inl h.le
    · exact .inr h.le
  · have reg (θ : ℝ) (h : θ ∈ Icc x y) : sheetRegion a o p ell ρ k (u k) ∈ 𝓝[upperHalf T₀] ((T₀,θ) : Plane) :=
      edge_region Cs H A hρ hρ1 (hx.trans h.1) (h.2.trans hy) (fun j => (hφ j).2) fun j => by
        rcases out j (Finset.mem_univ _) with h' | h'
        · exact .inl (h.2.trans h')
        · exact .inr (h'.trans h.1)
    have st := cl.step_side level hT' (θ₁ := x) (θ₂ := y) fun s hs => by
      rw [uIcc_of_le hxy] at hs
      exact mem_of_mem_nhdsWithin (show T₀ ≤ ((T₀,s) : Plane).1 from le_rfl) (reg s hs)
    have z : ∫ s in x..y, P (T₀,s) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => ?_).trans (by simp)
      rw [uIcc_of_le hxy] at hs
      have n := reg s hs
      refine G.edge tan (sheetSetting.region_charted H hζ hρ hρ1 ext (mem_of_mem_nhdsWithin (show T₀ ≤ ((T₀,s) : Plane).1 from le_rfl) n)) ?_
      have t : Tendsto (fun t : ℝ => ((T₀,s) : Plane)+t • ((0,1) : Plane)) (𝓝 0) (𝓝[upperHalf T₀] (T₀,s)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun t => ?_⟩
        · have : Continuous fun t : ℝ => ((T₀,s) : Plane)+t • ((0,1) : Plane) := by fun_prop
          simpa using this.tendsto 0
        · change T₀ ≤ T₀+t*0; linarith
      filter_upwards [t.eventually n] with t ht
      refine ⟨ht.1,sheetSetting.region_charted H hζ hρ hρ1 ext ht,?_⟩
      refine (H.loc.ext _ (sheetSetting.region_mem H hζ hρ hρ1 ht).1).2.mpr ?_
      change max T₀ (T₀+t*0) = T₀
      rw [mul_zero,add_zero,max_self]
    rw [z] at st
    change primitive P Q T (T₀,x) = primitive P Q T (T₀,y)
    linarith
  · exact (bridge_jump (S j) A hρ1 (hφ j).1 (tl j).regular (tl j).tail ext G hR eq q0 (tl j).source hK tan hT (tl j).smooth (tl j).low).symm

/-- **The sum of the fluxes of the bridges of a sheet vanishes** if the flux through the circles of the end tends to zero. -/
theorem sheet_sum {C : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (A : markAtlas a o p ell k ρ (u k))
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)))
    (G : smallGraph (stackSurface a o p ell ρ u D) β ν R w) (hR : ∀ X ∈ stackSurface a o p ell ρ u D, 0 < R X) {q : E3 → ℝ}
    (eq : sourceEq (stackSurface a o p ell ρ u D) β ν R w q) (q0 : ∀ x ∈ stackCut a o p ell ρ k (u k), q (outerSheet (4/5) (u k) x) = 0)
    {e : stackMarks ell N k → ℝ} {c : stackMarks ell N k → ℝ → ℝ} (tl : ∀ j, markTail a o p ell ρ ζ C u D R q k j (e j) (c j))
    {K : E3 → E3} (hK : killing K) (tan : ∀ X, ⟪K X,X⟫ = 0)
    (lim : Tendsto (fun T : ℝ => ∫ s in (0:ℝ)..2*Real.pi, fluxForm K (endMap (4/5) (u k) β ν w) (0,1) (T,s)) atTop (𝓝 0)) :
    ∑ j, curveFlux K (graphOver β ν w ∘ fun y => 0+stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
        (collarGraph (D j.1.val.val j.2) ρ (e j) y)) halfPlane (c j) (Real.pi/2) = 0 := by
  rcases isEmpty_or_nonempty (stackMarks ell N k) with h | h
  · exact Finset.sum_of_isEmpty _
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) lim
  filter_upwards [eventually_ge_atTop (T₀+1)] with T hT
  rw [sheet_period H hζ hρ hρ1 A h ext G hR eq q0 tl hK tan hT]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have n : upperHalf T₀ ∈ 𝓝 ((T,s) : Plane) := by
    filter_upwards [(continuous_fst.continuousAt (x := ((T,s) : Plane))).eventually_const_lt (show T₀ < T by linarith)] with y hy using hy.le
  change edgeForm K (endMap (4/5) (u k) β ν w) (upperHalf T₀) (0,1) (T,s) = _
  unfold edgeForm coreForm fluxForm
  rw [fderivWithin_of_mem_nhds n]

end SteklovLean.Realization.Flux
