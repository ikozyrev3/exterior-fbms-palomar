module

public import SteklovLean.Realization.Finite.StackCollarBound

@[expose] public section

/-!
# The tails and matching annuli of the constructed stacking

The hypotheses of `collar_source` hold on every side of every half bridge of the stacking.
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

variable {D : StackHalfBridge} {ρ d : ℝ}

/-- The scale function of the bridge on the graph of a side is the collar formula, also on the tail. -/
theorem collar_scale (hv : D.valid ρ) (hd : d = 1 ∨ d = -1) {θ : Real.Angle} {b p : ℝ}
    {s : ExteriorAmbient → ℝ} (hs : D.placedScale ρ θ b p s) {x : Plane} (hx : x ∈ tailPlane D.a ρ) :
    s (stackFrame θ b p (collarGraph D ρ d x)) = halfTailScale D.χ D.a D.k D.c ρ d x := by
  obtain ⟨_,_,core,col⟩ := hs
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hv' := hv
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv'
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  have r0 : 0 < flatRadius x := lt_of_lt_of_le (by positivity) hx.2.1
  have es : flatRadius x^2 = articlePregluingRadiusSq x := Real.sq_sqrt (Real.sqrt_pos.mp r0).le
  rcases le_total ρ (flatRadius x) with h | h
  · exact col d hd x ⟨hx.1,by rw [← es]; exact pow_le_pow_left₀ hρ.le h 2,
      by rw [← es]; exact pow_le_pow_left₀ r0.le hx.2.2 2⟩
  · obtain ⟨w,h₁,h₂,h₃,h₄,h₅⟩ := collar_on_core hv hd' hx h
    have e := (core w ⟨h₁,h₃.le.trans h⟩).2
    change s (stackFrame θ b p (coreChart D w)) = _ at e
    rw [h₅,e,halfTailScale_inner hρ (by rw [← es]; exact pow_le_pow_left₀ r0.le h 2)]
    congr 1
    obtain ⟨_,_,u⟩ := tailParam_spec c1 c2 c3 c4 c5 d1 d2 d3 hx.2.1 hd' h₁
    have e₁ : tailParam D.χ D.a D.k D.c d (flatRadius x) w.2 = w.1 := (u w.1 (by linarith) h₃).symm
    have e₂ : articlePregluingHalfAngle x = w.2 := by
      have := ray_half_angle r0 h₁
      rwa [← h₄] at this
    have e₃ : (tailCoordinates D.χ D.a D.k D.c d x).1 = d*w.1 := by
      change d*tailParam D.χ D.a D.k D.c d (flatRadius x) (articlePregluingHalfAngle x) = _
      rw [e₂,e₁]
    rw [e₃]
    rcases hd with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul,Real.cosh_neg]

theorem collar_patch (hv : D.valid ρ) (hd : d = 1 ∨ d = -1) {x : Plane} (hx : x ∈ tailPlane D.a ρ) :
    collarGraph D ρ d x ∈ extendedPatch D.χ D.a D.k D.c ρ D.B D.gap D.outer := by
  have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hv' := hv
  obtain ⟨_,⟨d1,_,_,d4⟩,_,_⟩ := hv'
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  have r0 : 0 < flatRadius x := lt_of_lt_of_le (by positivity) hx.2.1
  have es : flatRadius x^2 = articlePregluingRadiusSq x := Real.sq_sqrt (Real.sqrt_pos.mp r0).le
  rcases le_total ρ (flatRadius x) with h | h
  · have m : x ∈ halfCollar ρ := ⟨hx.1,by rw [← es]; exact pow_le_pow_left₀ hρ.le h 2,
      by rw [← es]; exact pow_le_pow_left₀ r0.le hx.2.2 2⟩
    rcases hd with rfl | rfl
    · exact .inl (.inr ⟨x,m,rfl⟩)
    · exact .inr ⟨x,m,rfl⟩
  · obtain ⟨w,h₁,_,h₃,_,h₅⟩ := collar_on_core hv hd' hx h
    refine .inl (.inl ?_)
    rw [← coreMap_range,h₅]
    exact ⟨⟨w,h₁,h₃.le.trans h⟩,rfl⟩

/-- The estimates of the bridge and of the two matching annuli are the ring data of one side. -/
theorem collar_rings (hv : D.valid ρ) (hd : |d| = 1) {τ α S ε E : ℝ} (hρ : ρ = Real.sqrt τ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/16)
    (err : bridgeError true D.χ D.a D.k 0 D.c α τ S ε E (Function.uncurry D.B))
    (inn : ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
      BridgeTail.RingBound true α ρ E (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
      ∀ x ∈ BridgeTail.ringP true ρ, ‖x‖ ≤ 3*ρ →
        interpolant D.χ D.a D.k D.c ρ D.B D.gap D.outer d (x.re,x.im) = g x)
    (out : ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
      BridgeTail.RingBound true α ρ E (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
      ∀ x ∈ BridgeTail.ringP true ρ, 2*ρ ≤ ‖x‖ →
        interpolant D.χ D.a D.k D.c ρ D.B D.gap D.outer d (x.re,x.im) = g x) :
    D.a*(Real.cosh 1+1) < D.a/ε ∧ CollarRings D ρ d (D.a/ε) α E := by
  have hv' := hv
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv'
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  have ch : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have h₁ := Real.exp_one_lt_d9
    have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have lo : D.a*(Real.cosh 1+1) < D.a/ε := by
    rw [lt_div_iff₀ hε]
    have h₁ : (Real.cosh 1+1)*ε ≤ 4*(1/16) := mul_le_mul (by linarith) hε1 hε.le (by norm_num)
    calc D.a*(Real.cosh 1+1)*ε = D.a*((Real.cosh 1+1)*ε) := by ring
      _ ≤ D.a*(4*(1/16)) := mul_le_mul_of_nonneg_left h₁ d1.le
      _ < D.a := by linarith
  have pr (y : Plane) : ((planeC y).re,(planeC y).im) = y := by rw [planeC_apply]
  refine ⟨lo,?_,?_,?_⟩
  · obtain ⟨f,h₁,h₂⟩ := err.2.1 d hd
    refine ⟨f,fun y hy k₁ k₂ => ?_,fun R k₁ k₂ => h₂ R k₁ (by rwa [← hρ])⟩
    have r0 : 0 < flatRadius y := lt_of_lt_of_le (by positivity) k₁
    have en := planeC_norm y
    have hre : (planeC y).re = y.1 := by rw [planeC_apply]
    obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := h₁ (planeC y) (by rwa [en]) (by rw [en,← hρ]; linarith)
      (fun _ => by rw [hre]; exact hy)
    have hφ : |(planeC y).arg| ≤ Real.pi/2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [hre]; exact hy)
    have eray : y = ray (planeC y).arg (flatRadius y) := by
      unfold ray
      rw [← en,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,pr]
    have ang : articlePregluingHalfAngle y = (planeC y).arg := by
      have := ray_half_angle r0 hφ
      rwa [← eray] at this
    obtain ⟨u₁,u₂,_⟩ := tailParam_spec c1 c2 c3 c4 c5 d1 d2 d3 (lo.le.trans k₁) hd hφ
    have eσ : tailParam D.χ D.a D.k D.c d (flatRadius y) (planeC y).arg = σ :=
      s₃ _ (by linarith) (by rw [en]; exact u₂)
    rw [collar_tail hρ0 k₂]
    unfold tailHeight
    rw [ang]
    change forcedHalf D.χ D.a D.k D.c D.B
      (tailParam D.χ D.a D.k D.c d (flatRadius y) (planeC y).arg) (planeC y).arg 2 = _
    rw [eσ]
    exact s₄
  · obtain ⟨g,h₁,h₂,h₃⟩ := inn
    refine ⟨g,h₁,h₂,fun y hy k => ?_⟩
    have := h₃ (planeC y) hy (by rwa [planeC_norm])
    rwa [pr] at this
  · obtain ⟨g,h₁,h₂,h₃⟩ := out
    refine ⟨g,h₁,h₂,fun y hy k => ?_⟩
    have := h₃ (planeC y) hy (by rwa [planeC_norm])
    rwa [pr] at this

/-- **The tails and matching annuli of the constructed stacking.** At every point of a side of a half bridge with
radius between `2 lo` and `7√τ/2` the normalized curvature `Ω R² H` is bounded in the scaled Hölder norm by a
multiple of the bound of the ring data. -/
theorem stacking_collar_points (N : ℕ → ℕ) (M : ℕ) {q C d A α : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (ha : 0 < α) (ha1 : α < 1) :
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
          (R : ExteriorAmbient → ℝ) (δ : ℝ),
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) →
        stackingScale a o p (M+2) ρ δ u D sc R →
        let W := stackSurface a o p (M+2) ρ u D
        ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ), unitNormalOn W ν →
          (∀ X ∈ W, curvatureAt W (ν X) X (H X)) →
        ∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∀ e lo E : ℝ, e = 1 ∨ e = -1 → 0 < lo → lo ≤ ρ →
          (D i j).a*(Real.cosh 1+1) < lo → CollarRings (D i j) ρ e lo α E →
          ∀ x ∈ halfPlane, 2*lo ≤ flatRadius x → flatRadius x ≤ 7/2*ρ →
            let X := stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e x)
            X ∈ W ∧ R X = halfTailScale (D i j).χ (D i j).a (D i j).k (D i j).c ρ e x ∧
              sourceBoundAt W (R X) α κ (C₁*E) (fun X => Ω X*(R X^2*H X)) X := by
  obtain ⟨Λ,hΛ,lip⟩ := halfTailScale_lipschitz
  obtain ⟨C₁,κ,hC₁,hκ,_,main⟩ := collar_source (α := α) (c := 2) (Λ := Λ) ha ha1 (by norm_num) hΛ.le
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨κ,C₁,hκ,hC₁,?_⟩
  filter_upwards [stack_sheet_setting N M hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stack_patches_disjoint N M hq hq1 hC hd hA,self_mem_nhdsWithin,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/400)] with τ set disj ht hρ
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G sc R δ hsc hR W ν H hν hH i hi j e lo E he hlo hloρ hlo' rings x hx x₁ x₂
  have set := set w z hz sep data D V T G
  have pd := disj w z hz sep data D T
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/400 at hρ
  have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  let L := stackFrame (a i j) (o i j) (p i j)
  have hv := V i hi j
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := V i hi j
  obtain ⟨cont,mem,nh,_⟩ := collar_graph hv (by linarith) he'
  have sub : (D i j).patch ρ (a i j) (o i j) (p i j) ⊆ W := fun X hX =>
    .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hX⟩⟩)
  have inP (y : Plane) (hy : y ∈ tailPlane (D i j).a ρ) :
      L (collarGraph (D i j) ρ e y) ∈ (D i j).patch ρ (a i j) (o i j) (p i j) :=
    mem_image_of_mem _ (mem y hy)
  have scale (y : Plane) (hy : y ∈ tailPlane (D i j).a ρ) : R (L (collarGraph (D i j) ρ e y)) =
      halfTailScale (D i j).χ (D i j).a (D i j).k (D i j).c ρ e y :=
    (hR.2.1 i hi j _ (inP y hy)).trans (collar_scale hv he (hsc i hi j) hy)
  have rad (y : Plane) (hy : y ∈ tailPlane (D i j).a ρ) :
      stackRadius (a i j) (o i j) (p i j) (L (collarGraph (D i j) ρ e y)) = flatRadius y := by
    unfold stackRadius
    rw [show (stackFrame (a i j) (o i j) (p i j)).symm (L (collarGraph (D i j) ρ e y)) =
      collarGraph (D i j) ρ e y from L.symm_apply_apply _,(plane_collar (by linarith) hy.2.2).1]
  have tx : x ∈ tailPlane (D i j).a ρ := ⟨hx,by linarith,by linarith⟩
  refine ⟨sub (inP x tx),scale x tx,?_⟩
  refine main hν hH L (D i j) ρ e lo E hρ0 (by linarith) hlo hloρ hlo' rings cont
    (fun y hy => ⟨sub (inP y hy),?_⟩) (fun y hy h₁ h₂ => ?_) (fun y hy => ?_) (fun y hy y' hy' => ?_) x hx x₁ x₂
  · -- the patch is small
    have small := half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 hρ0 (by linarith) hb
    exact (small (collar_patch hv he hy)).trans (by linarith)
  · have ty : y ∈ tailPlane (D i j).a ρ := ⟨hy,h₁.le,h₂.le⟩
    have nb := stack_patch_nhds hρ0 (by linarith) set pd hi j (inP y ty) (by rw [rad y ty]; exact h₂.ne)
    have e₂ : 𝓝[W] (L (collarGraph (D i j) ρ e y)) =
        𝓝[L '' range ((D i j).rectangle ρ)] (L (collarGraph (D i j) ρ e y)) :=
      le_antisymm (nhdsWithin_le_iff.mpr nb) (nhdsWithin_mono _ sub)
    rw [e₂,show (fun y => L (collarGraph (D i j) ρ e y)) = L ∘ collarGraph (D i j) ρ e from rfl,
      ← map_map,nh y hy h₁ h₂]
    exact L.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _
  · obtain ⟨_,h₁,h₂,h₃⟩ := (hsc i hi j).1 _ (inP y hy)
    rw [← hR.2.1 i hi j _ (inP y hy),rad y hy] at h₂ h₃
    exact ⟨h₂,h₃,by linarith [hy.2.2]⟩
  · rw [scale y hy,scale y' hy',dist_eq_norm]
    exact lip c1 c2 c3 c4 c5 d1 d2 d3 d4 he' y hy y' hy'

end SteklovLean.Realization.Finite.StackOuter
