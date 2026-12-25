module

public import SteklovLean.Realization.Finite.StackEnds
public import SteklovLean.Realization.Finite.StackSeamPoints

@[expose] public section

/-!
# The norm of the source space on the stacking

`stackNormLE` is the norm of the source space on `stackSurface`: the scaled `C^{0,α}` norm at every point of the
bridges and of the part `t ≤ t₀+1` of the sheets, and the weighted norm on the ends `t ≥ t₀+1`.
`stacking_norm` collects the estimates at the bridge cores, the collars, the seams, the sheets and the ends.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "T₀" => Real.artanh (4/5 : ℝ)
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The surface without the ends `t > t₀+1`. -/
def stackCompact {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ)
    (ρ : ℝ) (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge) : Set ExteriorAmbient :=
  (⋃ k : Finset.Icc 1 ell, outerSheet (4/5) (u k) '' (stackCut a o p ell ρ k (u k) ∩ {x | (x.1 : ℝ) ≤ T₀+1})) ∪
    ⋃ i : Finset.Ioo 0 ell, ⋃ j, (D i j).patch ρ (a i j) (o i j) (p i j)

/-- The function `q` has norm at most `B` in the source space of the stacking: scale `R`, exponent `α`, patches of
size `κR`, weight `e^{δt}` on the ends. -/
def stackNormLE {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ)
    (ρ : ℝ) (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge)
    (R : ExteriorAmbient → ℝ) (α κ δ B : ℝ) (q : ExteriorAmbient → ℝ) : Prop :=
  (∀ X ∈ stackCompact a o p ell ρ u D, sourceBoundAt (stackSurface a o p ell ρ u D) (R X) α κ B q X) ∧
    ∀ k ∈ Finset.Icc 1 ell,
      endNormAt (fun x => outerSheet (4/5) (u k) (cylinderPoint T₀ x)) α δ B q


theorem compact_position {q : stackCylinder} (h : (q.1 : ℝ) ≤ T₀+1) : ‖annulusCylinderPosition (4/5) q‖ ≤ 3 := by
  have e : annulusCylinderPosition (4/5) q = annulusPosition (4/5) (markLift 0 q).1 (markLift 0 q).2 := by
    conv_lhs => rw [← markLift_point 0 q,cylinderPoint_eq (markLift_mem 0 q)]
    exact annulusCylinderPosition_coe _ _ _
  have s0 : 0 ≤ (q.1 : ℝ)-T₀ := sub_nonneg.mpr q.1.2
  obtain ⟨g₁,g₂⟩ := radius_growth s0
  rw [add_sub_cancel] at g₁ g₂
  have ex : Real.exp ((q.1 : ℝ)-T₀) ≤ 2.7182818286 :=
    (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_one_lt_d9.le
  have r0 : 0 < annulusRadius (4/5) q.1 := annulusRadius_pos (by norm_num) (by norm_num) _
  have r1 : annulusRadius (4/5) q.1^2 ≤ (11/5)^2 := pow_le_pow_left₀ r0.le (by linarith) 2
  have h1 : annulusHeight (4/5) q.1^2 ≤ (6/5)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [e]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [position_sq]
  change annulusRadius (4/5) q.1^2+annulusHeight (4/5) q.1^2 ≤ _
  linarith

theorem waist_radius {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1/16) : a*(Real.cosh 1+1) < a/ε := by
  have ch : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have h₁ := Real.exp_one_lt_d9
    have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  rw [lt_div_iff₀ hε]
  have h₁ : (Real.cosh 1+1)*ε ≤ 4*(1/16) := mul_le_mul (by linarith) hε1 hε.le (by norm_num)
  calc a*(Real.cosh 1+1)*ε = a*((Real.cosh 1+1)*ε) := by ring
    _ ≤ a*(4*(1/16)) := mul_le_mul_of_nonneg_left h₁ ha.le
    _ < a := by linarith

/-- The points of a half bridge: the core and the two collars. -/
theorem patch_cases {D : StackHalfBridge} {ρ S ε : ℝ} {τ α E : ℝ} (hv : D.valid ρ) (hρ0 : 0 < ρ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/16) (hS : 0 ≤ S)
    (err : bridgeError true D.χ D.a D.k 0 D.c α τ S ε E (Function.uncurry D.B)) {X : ExteriorAmbient}
    (hX : X ∈ range (D.rectangle ρ)) :
    (∃ x ∈ halfStrip, |x.1| ≤ S ∧ X = coreChart D x) ∨ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ y ∈ halfPlane,
      (2*(D.a/ε) ≤ flatRadius y ∨ ρ ≤ flatRadius y) ∧ flatRadius y ≤ 4*ρ ∧ X = collarGraph D ρ e y := by
  obtain ⟨q,rfl⟩ := hX
  have col (r : Bool) (p : coreRectangle) : BridgeScale.radialPoint ρ r p ∈ halfPlane ∧
      ρ ≤ flatRadius (BridgeScale.radialPoint ρ r p) ∧ flatRadius (BridgeScale.radialPoint ρ r p) ≤ 4*ρ := by
    obtain ⟨w₁,w₂⟩ := radial_window hρ0 r p
    have m := (radial_mem hρ0 r p).1
    refine ⟨m,?_,?_⟩ <;> · unfold BridgeScale.radialPoint; rw [flatRadius_ray (hρ0.le.trans w₁)]; assumption
  obtain ⟨p,h | h | h⟩ := rectangle_cases hv q
  · obtain ⟨m₁,m₂,m₃⟩ := col true p
    exact .inr ⟨-1,.inr rfl,_,m₁,.inr m₂,m₃,h⟩
  · rw [h]
    have mem : rectangleMap D.χ D.a D.k D.c ρ D.B p ∈ range (coreMap D.χ D.a D.k D.c ρ D.B) := by
      have hv' := hv
      obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv'
      exact ⟨straighten c1 c2 c3 c4 c5 d1 d2 d3 d4 p,rfl⟩
    obtain ⟨⟨w,hw,hr⟩,e⟩ := mem
    change coreChart D w = _ at e
    rw [← e]
    by_cases hs : |w.1| ≤ S
    · exact .inl ⟨w,hw,hs,rfl⟩
    push Not at hs
    have big : 2*(D.a/ε) ≤ forcedFactor D.χ D.a D.k D.c w.1 w.2 := err.2.2 w.1 w.2 (fun _ => hw) hs
    have ap : 0 < D.a := hv.2.1.1
    have lo := waist_radius ap hε hε1
    have q0 : 0 < D.a/ε := by positivity
    have r0 : 0 < forcedFactor D.χ D.a D.k D.c w.1 w.2 := by linarith
    have fin (e : ℝ) (he : e = 1 ∨ e = -1) (h0 : 0 ≤ e*w.1) : ∃ y ∈ halfPlane,
        (2*(D.a/ε) ≤ flatRadius y ∨ ρ ≤ flatRadius y) ∧ flatRadius y ≤ 4*ρ ∧
          coreChart D w = collarGraph D ρ e y := by
      have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
      refine ⟨ray w.2 (forcedFactor D.χ D.a D.k D.c w.1 w.2),?_,.inl ?_,?_,
        (core_on_collar hv he' hw h0 (by linarith) hr).symm⟩
      · obtain ⟨b₁,b₂⟩ := abs_le.mp (show |w.2| ≤ Real.pi/2 from hw)
        exact mul_nonneg r0.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le b₁ b₂)
      · rwa [flatRadius_ray r0.le]
      · rw [flatRadius_ray r0.le]
        have : forcedFactor D.χ D.a D.k D.c w.1 w.2 ≤ ρ := hr
        linarith
    rcases le_total 0 w.1 with h0 | h0
    · exact .inr ⟨1,.inl rfl,fin 1 (.inl rfl) (by linarith)⟩
    · exact .inr ⟨-1,.inr rfl,fin (-1) (.inr rfl) (by linarith)⟩
  · obtain ⟨m₁,m₂,m₃⟩ := col false p
    exact .inr ⟨1,.inl rfl,_,m₁,.inr m₂,m₃,h⟩

/-- **The norm of the initial error of the stacking**, from the estimates at the half bridges. -/
theorem stacking_norm (N : ℕ → ℕ) (M : ℕ) {q C d A α δ δ₁ C₀ S ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (ha : 0 < α) (ha1 : α < 1) (hδ : δ < 1) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1/8)
    (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    ∃ κ C₁ : ℝ, 0 < κ ∧ 0 < C₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight β i + A*τ)) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∀ (sc : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ExteriorAmbient → ℝ)
          (R : ExteriorAmbient → ℝ),
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) →
        stackingScale a o p (M+2) ρ δ₁ u D sc R → stackingScaleEnds a o p (M+2) ρ δ₁ C₀ u R →
        ∀ E : ℝ, 0 ≤ E → (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).a ≤ A*τ ∧
          bridgeError true (D i j).χ (D i j).a (D i j).k 0 (D i j).c α τ S ε E (Function.uncurry (D i j).B) ∧
          ∀ e : ℝ, |e| = 1 → CollarRings (D i j) ρ e ((D i j).a/ε) α E) →
        let W := stackSurface a o p (M+2) ρ u D
        ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ), unitNormalOn W ν →
          (∀ X ∈ W, curvatureAt W (ν X) X (H X)) →
          stackNormLE a o p (M+2) ρ u D R α κ δ (C₁*(E+τ^2*|Real.log τ|^6)) fun X => Ω X*R X^2*H X := by
  obtain ⟨κ₁,C₁,hκ₁,hC₁,core⟩ := stacking_core_points N M (S := S) hq hq1 hC hd hA ha ha1
  obtain ⟨κ₂,C₂,hκ₂,hC₂,collar⟩ := stacking_collar_points N M hq hq1 hC hd hA ha ha1
  obtain ⟨κ₃,C₃,hκ₃,hC₃,seam⟩ := stacking_seam_points N M hq hq1 hC hd hA ha ha1 hδ₁
  obtain ⟨κ₄,C₄,hκ₄,hC₄,sheet⟩ := stacking_sheet_points N M hq hq1 hC hd hA ha ha1 hδ₁ hδ₁1
  obtain ⟨C₅,hC₅,ends⟩ := stacking_sheet_ends N M (δ₁ := δ₁) (C₀ := C₀) hq hq1 hC hd hA ha ha1 hδ
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨min (min κ₁ κ₂) (min κ₃ κ₄),C₁+C₂+C₃+C₄+C₅,by positivity,by positivity,?_⟩
  filter_upwards [core,collar,seam,sheet,ends,stack_sheet_setting N M hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    self_mem_nhdsWithin,hr.eventually_lt_const (show 0 < ε/(2*A) by positivity)]
    with τ core collar seam sheet ends set ht hρA
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G sc R hsc hR hRe E hE err W ν H hν hH
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have B0 : 0 ≤ τ^2*|Real.log τ|^6 := by positivity
  set B := τ^2*|Real.log τ|^6
  let Q : ExteriorAmbient → ℝ := fun X => Ω X*R X^2*H X
  have eQ : (fun X => Ω X*(R X^2*H X)) = Q := funext fun X => (mul_assoc _ _ _).symm
  have up {κ' c E' : ℝ} {X : ExteriorAmbient} (hX : X ∈ W) (h : sourceBoundAt W (R X) α κ' (c*E') Q X)
      (h₁ : min (min κ₁ κ₂) (min κ₃ κ₄) ≤ κ') (h₂ : 0 ≤ c) (h₃ : c ≤ C₁+C₂+C₃+C₄+C₅) (h₄ : E' ≤ E+B) :
      sourceBoundAt W (R X) α (min (min κ₁ κ₂) (min κ₃ κ₄)) ((C₁+C₂+C₃+C₄+C₅)*(E+B)) Q X :=
    h.mono (hR.1 X hX).2 h₁ ((mul_le_mul_of_nonneg_left h₄ h₂).trans
      (mul_le_mul_of_nonneg_right h₃ (by positivity)))
  constructor
  · rintro X (hX | hX)
    · -- a point of a sheet
      obtain ⟨⟨k,hk⟩,x,⟨hx,hxt⟩,rfl⟩ := mem_iUnion.mp hX
      have mW : outerSheet (4/5) (u k) x ∈ W := .inl (mem_iUnion.mpr ⟨⟨k,hk⟩,mem_image_of_mem _ hx⟩)
      have st := set w z hz sep data D V T G k hk
      by_cases cl : cleared a o p (M+2) ρ k (u k) 2 (41/10) x
      · refine up mW (sheet w z hz sep data D V T G sc R hR ν H hν hH k hk x cl (compact_position hxt))
          ((min_le_right _ _).trans (min_le_right _ _)) hC₄.le (by linarith) (by linarith)
      · unfold cleared at cl
        push Not at cl
        obtain ⟨j,hj⟩ := cl
        have far : 2*ρ ≤ centreDistance (stackCentre a j) x := by
          by_contra! h
          refine (st.loc.band x hx.1 j (by linarith)).2.1 h.le ?_
          rcases (mem_iInter.mp hx.2) j with h' | h'
          · change 16*ρ ≤ centreDistance (stackCentre a j) x at h'
            linarith
          · exact h'
        obtain ⟨n₁,n₂⟩ := hj far
        have hk1 := (Finset.mem_Icc.mp hk).1
        obtain ⟨e,he⟩ : ∃ e : ℝ, (e = 1 ∧ k = j.1.val.val+1) ∨ (e = -1 ∧ k = j.1.val.val) := by
          rcases j.1.property.2 with h | h
          · exact ⟨1,.inl ⟨rfl,by omega⟩⟩
          · exact ⟨-1,.inr ⟨rfl,h.symm⟩⟩
        have he' : |e| = 1 := by rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
        have h := (seam w z hz sep data D V T G sc R hsc hR ν H hν hH _ (mark_mem j) j.2 e _ E k he
          ((err _ (mark_mem j) j.2).2.2 e he')).2 x hx n₁ n₂.le
        rw [eQ] at h
        exact up mW h ((min_le_right _ _).trans (min_le_left _ _)) hC₃.le (by linarith) le_rfl
    · -- a point of a half bridge
      have mW : X ∈ W := .inr hX
      obtain ⟨⟨i,hi⟩,hX⟩ := mem_iUnion.mp hX
      obtain ⟨j,Y,hY,rfl⟩ := mem_iUnion.mp hX
      obtain ⟨hat,er,rings⟩ := err i hi j
      have ap : 0 < (D i j).a := (V i hi j).2.1.1
      have lo : 2*((D i j).a/ε) ≤ ρ := by
        have h₁ : ρ*(2*A) < ε := (lt_div_iff₀ (by positivity)).mp hρA
        have e₂ : ρ^2 = τ := Real.sq_sqrt ht.le
        rw [← mul_div_assoc,div_le_iff₀ hε]
        have h₂ : ρ*(ρ*(2*A)) ≤ ρ*ε := mul_le_mul_of_nonneg_left h₁.le hρ0.le
        have h₃ : ρ*(ρ*(2*A)) = 2*(A*τ) := by rw [← e₂]; ring
        linarith
      rcases patch_cases (V i hi j) hρ0 hε hε1 hS er hY with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,y₁,y₂,rfl⟩
      · exact up mW (core w z hz sep data D V T G sc R δ₁ hsc hR ν H hν hH i hi j ε E hE hat er x hx hxS).2.2
          ((min_le_left _ _).trans (min_le_left _ _)) hC₁.le (by linarith) (by linarith)
      · have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
        have y₃ : 2*((D i j).a/ε) ≤ flatRadius y := y₁.elim id fun h => lo.trans h
        have q0 : 0 < (D i j).a/ε := by positivity
        rcases le_total (flatRadius y) (7/2*ρ) with h | h
        · have := (collar w z hz sep data D V T G sc R δ₁ hsc hR ν H hν hH i hi j e ((D i j).a/ε) E he q0
            (by linarith) ?_ (rings e he') y hy y₃ h).2.2
          · rw [eQ] at this
            exact up mW this ((min_le_left _ _).trans (min_le_right _ _)) hC₂.le (by linarith) (by linarith)
          · exact waist_radius ap hε hε1
        · obtain ⟨k,hk⟩ : ∃ k, (e = 1 ∧ k = i+1) ∨ (e = -1 ∧ k = i) := by
            rcases he with rfl | rfl
            · exact ⟨i+1,.inl ⟨rfl,rfl⟩⟩
            · exact ⟨i,.inr ⟨rfl,rfl⟩⟩
          have := (seam w z hz sep data D V T G sc R hsc hR ν H hν hH i hi j e _ E k hk (rings e he')).1 y hy h y₂
          rw [eQ] at this
          exact up mW this ((min_le_right _ _).trans (min_le_left _ _)) hC₃.le (by linarith) le_rfl
  · intro k hk x hx
    obtain ⟨m₁,m₂⟩ := ends w z hz sep data D V T G R hRe ν H hν hH k hk x hx
    have le : C₅*B ≤ (C₁+C₂+C₃+C₄+C₅)*(E+B) :=
      mul_le_mul (by linarith) (by linarith) B0 (by positivity)
    exact ⟨m₁.trans le,fun y hy h => (m₂ y hy h).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

end SteklovLean.Realization.Finite.StackOuter
