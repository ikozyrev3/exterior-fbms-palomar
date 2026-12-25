module

public import SteklovLean.Realization.Finite.DoublingEdgeNeumann
public import SteklovLean.Realization.Finite.DoublingScaledCharts
public import SteklovLean.Realization.Finite.PatchFreeBoundary

@[expose] public section

/-!
# The free boundary of the doublings

At every point `X` of the unit sphere every normal of the doubling is orthogonal to `X`: on the sheets by the Robin condition
of the field, on the half bridges by the Neumann condition of the graphs (`window_free_boundary`). The full bridges do not
meet the sphere.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder StackHalfBridge
open FraserSargentProperEmbedding (HalfCylinder)
variable {U V : Type} [Fintype U] [Fintype V]

/-- **The surface meets the unit sphere orthogonally**: at the points `X` of the sphere every normal is orthogonal to `X`. -/
def freeBoundary (M : Set ExteriorAmbient) : Prop :=
  ∀ X ∈ M, ‖X‖ = 1 → ∀ N, normalAt M X N → ⟪X,N⟫ = 0


/-- The position vector at the points of a half bridge on the sphere. -/
theorem half_bridge_position {D : StackHalfBridge} {τ α S ε E : ℝ} (hv : D.valid (Real.sqrt τ)) (small : 4*(D.a*Real.cosh (S+1)) ≤ Real.sqrt τ)
    (lo₂ : 2*(D.a/ε) ≤ Real.sqrt τ) (lo₁ : D.a*(Real.cosh 1+1) < D.a/ε)
    (err : bridgeError true D.χ D.a D.k 0 D.c α τ S ε E (uncurry D.B)) (hρ : 0 < Real.sqrt τ)
    (hρ1 : 4*Real.sqrt τ < 1) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) (reg : heightsRegular D (Real.sqrt τ))
    (nB : ∀ y, |y| < 4*Real.sqrt τ → DifferentiableAt ℝ (uncurry D.B) (0,y) ∧ fderiv ℝ (uncurry D.B) (0,y) (1,0) = 0)
    (nC : ∀ i y, D.a*(Real.cosh 1+1) < |y| → |y| < 4*Real.sqrt τ → edgeNeumann (D.collar (Real.sqrt τ) (sheetSign i)) y)
    {X : ExteriorAmbient} (hX : X ∈ range (D.rectangle (Real.sqrt τ))) (n : ‖X‖ = 1) :
    positionCurve (range (D.rectangle (Real.sqrt τ))) X := by
  let ρ := Real.sqrt τ
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have lo0 : 0 < D.a/ε := div_pos d1 hε
  have axis (Y : ExteriorAmbient) (den : 0 < sphereChartDenom Y) (e : ‖sphereChart Y‖ = 1) : Y.ofLp 0 = 0 := by
    have h := sphereChart_norm_sq_sub_one Y den.ne'
    rw [e,one_pow,sub_self,eq_comm,div_eq_zero_iff] at h
    linarith [h.resolve_right den.ne']
  rcases patch_cases hv hρ hε hε1 hS err hX with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,y₁,y₂,rfl⟩
  · obtain ⟨cat,_,_⟩ := err.1 x hxS ((show |x.2| ≤ Real.pi/2 from hx).trans (by linarith [Real.pi_le_four]))
    have s : ContDiffAt ℝ 2 (coreChart D) x := (cat x (mem_ball_self one_pos)).1
    have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (show |x.2| ≤ Real.pi/2 from hx))
    have ch : D.a*Real.cosh x.1 ≤ D.a*Real.cosh (S+1) :=
      mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; linarith) d1.le
    have ch1 : D.a*1 ≤ D.a*Real.cosh x.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
    have f0 : 0 < forcedFactor D.χ D.a D.k D.c x.1 x.2 := by linarith [dev.1]
    have ang : x.2 = Real.pi/2 ∨ x.2 = -Real.pi/2 := by
      let Y := forcedHalf D.χ D.a D.k D.c D.B x.1 x.2
      have Y0 : Y.ofLp 0 = Real.cos x.2*forcedFactor D.χ D.a D.k D.c x.1 x.2 := forced_first D.χ D.a D.k D.c D.B x.1 x.2
      obtain ⟨b₁,b₂⟩ := abs_le.mp (show |x.2| ≤ Real.pi/2 from hx)
      have c0 : 0 ≤ Real.cos x.2 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le b₁ b₂
      have den : 0 < sphereChartDenom Y := by
        have c1' := Real.cos_le_one x.2
        have h1 : Y.ofLp 0 < 1 := by rw [Y0]; nlinarith [dev.2]
        unfold sphereChartDenom
        nlinarith [sq_nonneg ‖Y‖]
      have h := axis Y den n
      rw [Y0] at h
      have c := (mul_eq_zero.mp h).resolve_right f0.ne'
      by_contra! q
      have : 0 < Real.cos x.2 := Real.cos_pos_of_mem_Ioo
        ⟨lt_of_le_of_ne b₁ fun h => q.2 (by rw [← h]; ring),lt_of_le_of_ne b₂ q.1⟩
      linarith
    have s1 : |Real.sin x.2| = 1 := by rcases ang with h | h <;> rw [h] <;> simp [neg_div]
    have in' : |D.a*Real.cosh x.1*Real.sin x.2| < 4*Real.sqrt τ := by
      rw [abs_mul,s1,mul_one,abs_of_pos (mul_pos d1 (Real.cosh_pos _))]
      linarith
    exact core_position hv ang (by linarith [dev.2]) f0.ne' s.continuousAt (nB _ in').1 (nB _ in').2
  · have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
    have y₃ : D.a*(Real.cosh 1+1) < flatRadius y := by rcases y₁ with h | h <;> linarith
    obtain ⟨i,ei⟩ : ∃ i : Fin 2, sheetSign i = e := by
      rcases he with rfl | rfl
      · exact ⟨1,by simp [sheetSign]⟩
      · exact ⟨0,by simp [sheetSign]⟩
    have y0 : y.1 = 0 := by
      have le : y.1 ≤ flatRadius y := (le_abs_self _).trans (Real.abs_le_sqrt (by
        unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
      have c0 := articlePregluingVerticalGraphPoint_coord0 (D.collar ρ e) y
      have den : 0 < sphereChartDenom (articlePregluingVerticalGraphPoint (D.collar ρ e) y) := by
        unfold sphereChartDenom
        rw [c0]
        nlinarith [sq_nonneg ‖articlePregluingVerticalGraphPoint (D.collar ρ e) y‖]
      exact c0.symm.trans (axis _ den n)
    obtain ⟨_,z⟩ := y
    dsimp only at y0
    subst y0
    rw [flatRadius_edge] at y₂ y₃
    rw [← ei] at he' ⊢
    exact collar_position hv hρ1 he' y₃ y₂ (collar_rim_neumann hv he' reg (nC i) y₃ y₂)

/-- **The free boundary of a doubling**, in the window of the doubling parameters. -/
theorem window_free_boundary {G K L S ε : ℝ} (hg : 0 < G) (hK : 0 < K) (hL : 0 < L) (hS : 0 ≤ S) (hε : 0 < ε)
    (hε1 : ε ≤ 1/16) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ → sheetExterior A τ d →
      (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      ∀ {P : U ⊕ V → Set ExteriorAmbient}, doublingSetting A τ d P → nearCentres A τ d →
      (∀ e, seamCharted A τ d P e) → (∀ k, ∀ X ∈ P (.inl k), 1 < ‖X‖) →
      ∀ {r α E : ℝ} (a : collarAtlas A τ d r) (_ : exactHalfFrontier A τ d r) (D : HalfInputs V), D.valid a K →
      (∀ j, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j)) →
      (∀ j, markedGraph (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle j)) (Real.sqrt τ)
        (Function.uncurry (D.B j))) →
      (∀ i j, ContinuousOn (a.height i j) (halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      (∀ j, P (.inr j) = range (D.patch a j) ∧ halfRings (D.chartBridge a j) τ α S ε E) →
      freeBoundary (doublingSurface A τ d P) := by
  obtain ⟨r',_,local_⟩ := window_half_local (U := U) (V := V) hg
  obtain ⟨ε₁,hε₁,position⟩ := sheet_position
  obtain ⟨ε₂,hε₂,middle⟩ := markedGraph_neumann
  filter_upwards [local_,window_half_heights (U := U) (V := V) hg hK,window_half_neumann (U := U) (V := V) hg hK,
    doubling_sheets_immersed (U := U) (V := V) hg hL,baseAway_separated (U := U) (V := V) hg,
    waist_eventually_small hg (show 0 < min (min (ε₁/2) ε₂) (1/10000000) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d lo heights neu imm away hs hd hd1 u hu τ A hbg hbw hfw hp hh hw hb hsep ext size P set N seam full
      r α E a fro D hD hgap mk hhe hV
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨s,s₃⟩ := le_min_iff.mp (hs u hu)
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp s
  change Real.sqrt τ ≤ _ at s₁ s₂ s₃
  have im := imm u hu A hbg hbw hfw hp
  obtain ⟨w,_⟩ := lo u hu A hh hw hb hsep
  -- the sheets
  have sheet (i) (q) (hq : q ∈ verticalSheets A τ d i)
      (nb : verticalSheets A τ d i ∈ 𝓝 q ∧ outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i ∈
        𝓝[doublingSurface A τ d P] (outerSheet c (doublingSheets τ d A i) q))
      (n : ‖outerSheet c (doublingSheets τ d A i) q‖ = 1) (M : ExteriorAmbient)
      (hM : normalAt (doublingSurface A τ d P) (outerSheet c (doublingSheets τ d A i) q) M) :
      ⟪outerSheet c (doublingSheets τ d A i) q,M⟫ = 0 := by
    have h₀ : (q.1 : ℝ) = Real.artanh c := (ext i q hq).2.mp n
    obtain ⟨Φ,hΦ,inj⟩ := im q (away u hu A hh q hq.1) i
    obtain ⟨ch,eΦ⟩ := set.sheet_chart hΦ inj nb
    have e := cylinderLift_coe q q
    have q0 : cylinderPoint (Real.artanh c) (Real.artanh c,(cylinderLift q q).2) = q := by
      rw [cylinderPoint_eq (y := (Real.artanh c,(cylinderLift q q).2)) (le_refl (Real.artanh c))]
      exact Prod.ext (Subtype.ext h₀.symm) (by have h := congrArg Prod.snd e; exact h)
    have rob := sheet_robin (τ := τ) (φ := (cylinderLift q q).2) hd hd1.le A i (fun l hl => by
      have h₁ : q = boundaryCylinderPoint c (A.boundaryAngle l) := e.symm.trans (Prod.ext (Subtype.ext h₀) hl)
      have h₂ : Real.sqrt τ ≤ centreDistance (seamPole A (.inr l)) q := hq.1 (.inr l)
      have h₃ : centreDistance (seamPole A (.inr l)) q = 0 := by rw [h₁]; exact dist_self _
      linarith)
    dsimp only at rob
    rw [q0] at rob
    have sz := size i q ⟨hq.1,by linarith⟩
    obtain ⟨l,l0,hl⟩ := position hc2 hc.2 h₀ (sz.trans_lt (by linarith)) rob
      (hΦ.smooth.differentiableAt (by norm_num)) hΦ.extends_
    rw [← eΦ] at hM ⊢
    have o := ch.orthogonal hM (1,0)
    rw [hl,real_inner_smul_right] at o
    rw [real_inner_comm]
    exact (mul_eq_zero.mp o).resolve_left (show 0 < l by linarith).ne'
  refine doubling_cases set hc.1 hc.2 hn hρ s₃ seam (fun i q hq top => ?_) (fun i q hq top far => ?_) ?_
  · exact sheet i q hq (set.end_nhds N hc.1 hc.2 hn (by linarith) i top)
  · refine sheet i q hq (set.nhds_of_gt hc.1 hc.2 hρ (by linarith) (fun e => ⟨?_,far e⟩) (by linarith))
    by_contra! h
    have h₁ := far e (by linarith)
    have h₂ := (abs_le.mp (set.distance i hq.1 (by linarith) e)).2
    have h₃ := centreRadius_upper hc.1 hc.2 A e (X := outerSheet c (doublingSheets τ d A i) q) (by linarith)
    linarith
  · rintro (k | j) X hX n M hM
    · exact absurd n (full k X hX).ne'
    · obtain ⟨eP,rings⟩ := hV j
      have eP' := eP.trans (D.patch_range a j)
      have hX' := hX
      rw [eP'] at hX'
      obtain ⟨Y,hY,rfl⟩ := hX'
      have reg := heights u hu A hh hp hw hb hsep im w a D hD j (hgap j) (fun i => hhe i j)
      have pos := half_bridge_position rings.1 rings.2.1 rings.2.2.1 rings.2.2.2.1 rings.2.2.2.2.1 hρ (by linarith) hS hε hε1 reg (fun y hy => by
          obtain ⟨_,_,_,_,h⟩ := mk j (0,y) (by simpa [Prod.norm_def] using hy.le)
          exact ⟨h.differentiableAt (by simp),middle d hd hd1.le (A.boundaryAngle j) hρ s₂ (mk j) y hy⟩)
        (fun i y y₁ y₂ => neu u hu A hh hp hw hb hsep im size w a fro D hD j (hgap j) (mk j) (fun i => hhe i j) rings.1 i y y₁ y₂)
        hY (((halfFrame c (A.boundaryAngle j)).norm_map Y).symm.trans n)
      refine ((pos.image (halfFrame c (A.boundaryAngle j))).mono ?_).orthogonal hM
      rw [← eP']
      exact fun Z hZ => .inr (mem_iUnion.mpr ⟨.inr j,hZ⟩)

end SteklovLean.Realization.Finite.StackOuter
