module

public import SteklovLean.Realization.Finite.StackSeamBound
public import SteklovLean.Realization.Finite.StackSeamValues

@[expose] public section

/-!
# The seams of the constructed stacking

`stacking_seam_points` gives the scaled Hölder bound of `Ω R² H` at the points of a half bridge with
`7√τ/2 ≤ |y| ≤ 4√τ` and at the points of the sheets with horizontal radius at most `41√τ/10` near a centre. With
`stacking_core_points`, `stacking_collar_points` and `stacking_sheet_points` this covers the neighbourhoods of the
centres.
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
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
  {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ e δ : ℝ} {u : ℕ → stackCylinder → ℝ}
  {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ} {j : stackMarks ell N k} {g : Plane → stackCylinder}

/-- The scale function at the seam is the horizontal radius. -/
theorem seamData.scale (T : seamData a o p ell ρ ζ e u D k j g)
    {sc : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}
    (hsc : (D j.1.val.val j.2).placedScale ρ (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
      (sc j.1.val.val j.2))
    (hR : stackingScale a o p ell ρ δ u D sc R) (hδ : 16*ρ ≤ δ) {y : Plane} (hy : y ∈ halfPlane)
    (h₁ : 3*ρ ≤ flatRadius y) (h₂ : flatRadius y < 9/2*ρ) :
    R (seamMap a o p ρ e u D j g y) = flatRadius y := by
  have hρ := T.pos
  have H := T.sheets k T.mem
  rcases le_total (flatRadius y) (4*ρ) with h | h
  · obtain ⟨ty,_⟩ := T.tail hy h₁ h
    rw [seamMap_collar h,hR.2.1 _ (mark_mem j) j.2 _ (T.patch ty),collar_scale T.valid T.side hsc ty]
    refine halfTailScale_outer hρ ?_
    have h0 : 0 ≤ articlePregluingRadiusSq y := by unfold articlePregluingRadiusSq; positivity
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (by positivity) (by change 2*ρ ≤ flatRadius y; linarith) 2
  · have hs : y ∈ seamRing ρ := ⟨hy,h,h₂.le⟩
    have c := (hR.2.2 k T.mem (g y) (T.sect.cut H hρ hs)).1 _ (mark_mem j) j.1.property.2 j.2
      ((T.sect.space H T.shift hρ T.small hs).trans (by linarith))
    rw [T.sheet hs]
    refine c.1.trans ?_
    rw [mark_radius,T.sect.coord y hs]

/-- A retained point near a centre with small horizontal radius is a value of the chart. -/
theorem seamData.sheet_point (T : seamData a o p ell ρ ζ e u D k j g) (hρ1 : 21*ρ ≤ 1/8192) {x : stackCylinder}
    (hx : x ∈ stackCut a o p ell ρ k (u k)) (hc : centreDistance (stackCentre a j) x ≤ 20*ρ)
    (hr : stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (outerSheet (4/5) (u k) x) ≤
      41/10*ρ) :
    ∃ y ∈ halfPlane, 4*ρ ≤ flatRadius y ∧ flatRadius y ≤ 41/10*ρ ∧
      seamMap a o p ρ e u D j g y = outerSheet (4/5) (u k) x := by
  have hρ := T.pos
  have H := T.sheets k T.mem
  have d := (abs_le.mp (H.distance T.shift hρ hx.1 ((mark_position H T.small hc).trans (by norm_num))
    (mark_mem j) j.2)).2
  change _-centreDistance (stackCentre a j) x ≤ _ at d
  have n := H.near _ (mark_mem j) j.1.property.2 j.2 x hx.1 (by linarith)
  rw [mark_radius] at hr n
  obtain ⟨m,ex⟩ := T.sect.unique H T.shift hρ T.small hx (by linarith) (by linarith)
  refine ⟨_,m.1,m.2.1,hr,?_⟩
  rw [T.sheet m,← ex]

theorem ringBound_mono {α R A B : ℝ} {f : ℂ → ℝ} (h : BridgeTail.RingBound true α R A f) (hR : 0 < R) (hAB : A ≤ B) :
    BridgeTail.RingBound true α R B f := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x hx
  exact ⟨h₁.trans hAB,fun y hy => (h₂ y hy).trans (mul_le_mul_of_nonneg_right hAB (by positivity))⟩

/-- **The seams of the constructed stacking.** The sheet `k` lies on the side `e` of the bridge `(i,j)`: `k = i+1`
for `e = 1` and `k = i` for `e = -1`. -/
theorem stacking_seam_points (N : ℕ → ℕ) (M : ℕ) {q C d A α δ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (ha : 0 < α) (ha1 : α < 1) (hδ : 0 < δ) :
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
        stackingScale a o p (M+2) ρ δ u D sc R →
        let W := stackSurface a o p (M+2) ρ u D
        ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ), unitNormalOn W ν →
          (∀ X ∈ W, curvatureAt W (ν X) X (H X)) →
        ∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∀ (e lo E : ℝ) (k : ℕ), (e = 1 ∧ k = i+1) ∨ (e = -1 ∧ k = i) →
          CollarRings (D i j) ρ e lo α E →
          (∀ x ∈ halfPlane, 7/2*ρ ≤ flatRadius x → flatRadius x ≤ 4*ρ →
            let X := stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e x)
            sourceBoundAt W (R X) α κ (C₁*(E+τ^2*|Real.log τ|^6)) (fun X => Ω X*(R X^2*H X)) X) ∧
          ∀ x ∈ stackCut a o p (M+2) ρ k (u k),
            centreDistance (boundaryCylinderPoint (4/5) (a i j)) x ≤ 20*ρ →
            stackRadius (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) x) ≤ 41/10*ρ →
            sourceBoundAt W (R (outerSheet (4/5) (u k) x)) α κ (C₁*(E+τ^2*|Real.log τ|^6))
              (fun X => Ω X*(R X^2*H X)) (outerSheet (4/5) (u k) x) := by
  obtain ⟨ρ₀,C₂,hρ₀,hC₂,sheets⟩ := stacking_sheets N M (δ := 0) one_pos ha ha1
    (show (0:ℝ) < 1/40000 by norm_num) (by norm_num)
  obtain ⟨C₃,ε,hC₃,hε,values⟩ := seam_values ha ha1 hρ₀
  obtain ⟨C₄,κ,hC₄,hκ,_,main⟩ := seam_source ha ha1
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨κ,C₄*(1+C₃*C₂),hκ,by positivity,?_⟩
  filter_upwards [sheets,stack_sheet_setting N M hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stack_patches_disjoint N M hq hq1 hC hd hA,self_mem_nhdsWithin,hr.eventually_lt_const hε,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),
    hr.eventually_lt_const (show 0 < δ/16 by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)] with τ sheets set disj ht hρε hρ1 hρδ hlog
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G sc R hsc hR W ν H hν hH i hi j e lo E k hk rings
  have hz' : ‖z.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hi' := Finset.mem_Ioo.mp hi
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < ε at hρε
  change ρ < 1/(21*8192) at hρ1
  change ρ < δ/16 at hρδ
  have mk : k ∈ Finset.Icc 1 (M+2) := by
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hik : i = k-1 ∨ i = k := by
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .inl (by simp)
    · exact .inr rfl
  let l : stackMarks (M+2) (stackingHeightSourceCount N) k := ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,j⟩
  have sets := set w z hz sep data D V T G
  obtain ⟨g,hg⟩ := seam_section (sets k mk) hρ0 l
  have S : seamSection a o p (M+2) ρ u k l g :=
    ⟨fun y hy => (hg y hy).1,fun y hy => (hg y hy).2.1,fun y hy => (hg y hy).2.2⟩
  have TT : seamData a o p (M+2) ρ (1/4) e u D k l g := by
    refine ⟨hρ0,by linarith,le_rfl,hk.imp (·.1) (·.1),sets,mk,S,V i hi j,?_,disj w z hz sep data D T⟩
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨g₂,G₂⟩
    · exact ⟨g₁,G₁⟩
  obtain ⟨val,est,_⟩ := sheets w q z hq hq1 hz' data k mk
  have e₂ : ρ^2 = τ := Real.sq_sqrt ht.le
  set B := τ^2*|Real.log τ|^6 with hB
  have B0 : 0 ≤ B := by positivity
  obtain ⟨_,_,v⟩ := values hρ0 hρε.le le_rfl (sets k mk) S (B := C₂*B) (by positivity) (by rw [e₂]; exact est) val hν hH
  obtain ⟨f,sf,bf,ef⟩ := rings.outer
  have E0 : 0 ≤ E := by
    have e : flatRadius (2*ρ,0) = 2*ρ := by
      unfold flatRadius articlePregluingRadiusSq
      rw [show (2*ρ)^2+(0:ℝ)^2 = (2*ρ)^2 by ring,Real.sqrt_sq (by positivity)]
    exact (abs_nonneg _).trans (bf (planeC (2*ρ,0)) ⟨by rw [planeC_norm,e]; linarith,
      by rw [planeC_norm,e]; linarith,fun _ => by rw [planeC_apply]; change 0 < 2*ρ; positivity⟩).1
  let E' := (1+C₃*C₂)*(E+B)
  have p₀ : 0 ≤ C₃*C₂ := by positivity
  have le₁ : E ≤ E' := by
    have : 0 ≤ C₃*C₂*(E+B) := by positivity
    change E ≤ (1+C₃*C₂)*(E+B)
    linarith
  have le₂ : C₃*(C₂*B) ≤ E' := by
    have : 0 ≤ C₃*C₂*E := by positivity
    change C₃*(C₂*B) ≤ (1+C₃*C₂)*(E+B)
    linarith
  have res := main TT hν hH (E := E')
    (fun y hy h₁ h₂ => TT.scale (hsc i hi j) hR (by linarith) hy h₁ h₂)
    ⟨f,sf.smooth,ringBound_mono bf hρ0 le₁,ef⟩
    (fun y hy => ⟨(v y hy).1.trans le₂,fun y' hy' => ((v y hy).2 y' hy').trans
      (mul_le_mul_of_nonneg_right le₂ (by positivity))⟩)
  rw [show C₄*(1+C₃*C₂)*(E+B) = C₄*E' by unfold E'; ring]
  constructor
  · intro x hx x₁ x₂
    have := res x hx x₁ (by linarith)
    rw [seamMap_collar x₂] at this
    exact this
  · intro x hx hc hs
    obtain ⟨y,hy,y₁,y₂,ey⟩ := TT.sheet_point (by linarith) hx hc hs
    have := res y hy (by linarith) y₂
    rwa [ey] at this

end SteklovLean.Realization.Finite.StackOuter
