module

public import SteklovLean.Realization.Finite.DoublingFreeBoundaryFamilies
public import SteklovLean.Realization.Finite.DoublingSlope

@[expose] public section

/-!
# The exterior condition on the two families of doublings

`matched_slope` (`γ ≥ 1`, uniformly on the force ball) and `genusZero_slope`: the constructed doublings lie in the closed
exterior of the ball, and at every point `X` the normals satisfy `|⟨X,N⟩| ≤ (C/τ)(|X|-1)`, with `C` chosen before `d`. With
`slope_exterior` the auxiliary normal graphs of height at most `cτ` stay in the exterior.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord ForceBallField
variable {U V : Type} [Fintype U] [Fintype V]

/-- The full bridges are far from the ball. -/
theorem full_cylinders_far (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V},
    0 < d → d < 1/2 → 24 ≤ realizationCriticalHeight d → fullShellControl A t d (1/2) →
    ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
      (h : fullGraphs A t d), h.ordered →
    ∀ (i : U) (α : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A t d α K i B gap →
    |((A.fullPole i).val.1 : ℝ) - realizationCriticalHeight d| ≤ 1 →
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ q, 2 ≤ ‖h.cylinder hu hu1 i B gap χ q‖ := by
  have lim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [fullGraphs.cylinder_bound (U := U) (V := V) K hK,
    lim.eventually_lt_const (show (0:ℝ) < 1/10 by norm_num)] with t H hs
  intro d A hd hd1 hh hctl hu hu1 h hord i α B gap hdata hp χ hc he ht hn hm q
  have hb := H (critical_neck_lower hd hd1) hctl hu hu1 h hord i α B gap hdata χ hc he ht hn hm q
  have hhigh := (fullShell_high hd hd1 hh (A.fullPole i).val (A.fullPole i).val hp (by simp)).2
  have e := norm_sub_norm_le (annulusCylinderPosition _ (A.fullPole i).val) (h.cylinder hu hu1 i B gap χ q)
  rw [norm_sub_rev,← dist_eq_norm] at e
  linarith only [e,hb,hhigh,hs]

/-- **The doublings with `γ ≥ 1`**, for all forces of the ball `‖F‖ ≤ d²`. -/
theorem matched_slope (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (hδ1 : 2*δ ≤ 1/8192) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        ∀ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered → (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) →
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            let Q := fun e => range (mixedBridge G (D.patch a) e)
            D.valid a L → (∀ i, h.attached hu hu1 i (G i)) →
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) →
            mixedAttachment A τ d G (D.patch a) → centresApart A δ →
            ∀ (s : ZMod γ ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ), doublingScale A τ d δ Q s R →
              (∀ X ∈ doublingSurface A τ d Q, 1 ≤ ‖X‖) ∧
                ∀ X ∈ doublingSurface A τ d Q, slopeAt (doublingSurface A τ d Q) X (C/τ) := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨δ₁,κ,hδ₁,hκ,gr⟩ := window_collarGraphs (U := ZMod γ) (V := ZMod b) (η := 1) gp one_pos
  obtain ⟨M,hM,win⟩ := matched_normal_window γ b hδ₁ hκ
  obtain ⟨_,_,_,rfl,_,_,_,pole⟩ := forceBall_boundaryWaist_log_scale γ b
  obtain ⟨C,hC,main⟩ := window_slope (U := ZMod γ) (V := ZMod b) (S := S) gp hL hL₁ hS.le hε hε1 hδ hδ1
  refine ⟨C,hC,?_⟩
  filter_upwards [set,half,win,gr,matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,main,
    window_collar_height (U := ZMod γ) (V := ZMod b) gp,matched_sheet_bands γ b,
    window_exactHalfFrontier (U := ZMod γ) (V := ZMod b) gp hr,matched_sheet_exterior γ b,
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),pole,reference_weights γ b,
    criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually gp (full_cylinders_far (U := ZMod γ) (V := ZMod b) K hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half win gr cur main size bands fro ext ctl pole wt hhi cyl hd hd1 F hF z hz A τ h a B gap P v ho hB hP
      hu hu1 G D Q hD hg hq hatt apart s R hR
  obtain ⟨hv,_,_,_,hp,hh,hsq,sm,sm',cut,cb,hsep,_,_⟩ := win F hF z hz
  obtain ⟨hmass,_,N,set⟩ := set F hF z hz
  obtain ⟨z₁,h₁,_,bands⟩ := bands F hF
  obtain ⟨z₂,h₂,_,ext⟩ := ext F hF
  obtain ⟨z₃,h₃,_,ctl⟩ := ctl F hF
  obtain ⟨z₄,h₄,_,_,_,hhigh,_⟩ := pole F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  have e₃ : z₃ = z := Subtype.ext (h₃.trans hz.symm)
  have e₄ : z₄ = z := Subtype.ext (h₄.trans hz.symm)
  subst z₁ z₂ z₃ z₄
  obtain ⟨_,W⟩ := gr _ hv A hh hsq sm cut r a
  have br := (cur F hF z hz h a B gap P v ho hB hP hu hu1 hD hg hq hatt apart).1
  refine main _ hv A hmass hp hhigh sm' cb hsep ext (size _ hv A hh sm') (P := Q) (set h a hu hu1 hg hq hatt) N
    ?_ ?_ hR (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a (fro _ hv A hh sm' cut bands hsep a) D hD
    (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.2) (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.1.1.2)
    (fun i j => ⟨(W i j).2.1,fun y hy => by simpa only [one_mul] using ((W i j).2.2 y hy).1⟩)
    (fun j => ⟨rfl,half F hF z hz a P v hP hD j⟩) (fun j => by
      have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
      change τ/4 ≤ τ*A.boundaryWeight j
      nlinarith [((wt F hF z hz).2 j).1])
  · rintro (k | j)
    · exact (br.full_seam k).charted
    · exact (br.half_seam j).charted
  · rintro k _ ⟨q,rfl⟩
    exact cyl _ hv hd hd1 hhi ctl hu hu1 h ho k α (B k) (gap k) (hB k) (hhigh k) χ hc he hs hn hm q

/-- **The doublings of genus zero.** -/
theorem genusZero_slope (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
        polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
        let F := D.patch a
        let Q : Fin 0 ⊕ ZMod b → Set ExteriorAmbient := Sum.elim (fun k => Fin.elim0 k) fun j => range (F j)
        D.valid a K → IsClosedEmbedding (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) →
        (∀ j, startEdge (F j) = a.arc 0 j ∧ endEdge (F j) = a.arc 1 j) →
        realizesAttachment (retainedSheets A τ d) (⋃ j, range (F j))
          (fun p : Σ _ : ZMod b, ↥coreAngles => startEdge (F p.1) p.2)
          (fun p : Σ _ : ZMod b, ↥coreAngles => endEdge (F p.1) p.2)
          (bridgeFamilyMap (A := fun _ : ZMod b => ↥coreAngles) F) → centresApart A δ →
        ∀ (s : Fin 0 ⊕ ZMod b → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ), doublingScale A τ d δ Q s R →
          (∀ X ∈ doublingSurface A τ d Q, 1 ≤ ‖X‖) ∧
            ∀ X ∈ doublingSurface A τ d Q, slopeAt (doublingSurface A τ d Q) X (C/τ) := by
  have gp := genusZeroGamma_pos b
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨δ₁,κ,hδ₁,hκ,gr⟩ := window_collarGraphs (U := Fin 0) (V := ZMod b) (η := 1) gp one_pos
  obtain ⟨C,hC,main⟩ := window_slope (U := Fin 0) (V := ZMod b) (S := S) gp hK hL₁ hS.le hε hε1 hδ hδ1
  refine ⟨C,hC,?_⟩
  filter_upwards [set,half,gr,genusZero_curvature_exists b hc he hs hn hm hr hK hδ ha ha1,main,
    window_collar_height (U := Fin 0) (V := ZMod b) gp,genusZero_sheet_bands b,
    window_exactHalfFrontier (U := Fin 0) (V := ZMod b) gp hr,genusZero_sheet_exterior b,
    genusZero_window_height b hδ₁ hκ,genusZero_window_height b one_pos one_pos,
    genusZero_proper_cuts b,genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half gr cur main size bands fro ext w w1 p cb rim hd hd1 A τ a B v hf hk D F Q hD emb hq hatt apart s R hR
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hmass,N,set⟩ := set
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  have hh : ∀ k : Fin 0, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := fun k => Fin.elim0 k
  obtain ⟨_,W⟩ := gr _ le_rfl A hh w.1 w.2.2 p.2 r a
  have br := (cur a B v hf hk hD emb hq hatt apart).1 hu.1 hu.2 h
  refine main _ le_rfl A hmass (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) w1.2.2 cb rim.1
    ext (size _ le_rfl A hh w1.2.2) (P := Q) (set a emb hq hatt) N ?_ (fun k => Fin.elim0 k) hR
    (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a (fro _ le_rfl A hh w1.2.2 p.2 bands rim.1 a) D hD
    (fun j => hf.2 j) (fun j => ?_)
    (fun i j => ⟨(W i j).2.1,fun y hy => by simpa only [one_mul] using ((W i j).2.2 y hy).1⟩)
    (fun j => ⟨rfl,half a B v hf hk hD j⟩) (fun j => by
      have t0 : 0 < τ := genusZeroWaist_pos b d
      change τ/4 ≤ τ
      linarith)
  · rintro (k | j)
    · exact Fin.elim0 k
    · exact (br.half_seam j).charted
  · exact (hk j).2.1

end SteklovLean.Realization.Finite.StackOuter
