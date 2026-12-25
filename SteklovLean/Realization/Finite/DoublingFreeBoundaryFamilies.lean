module

public import SteklovLean.Realization.Finite.ArticleMixedExterior
public import SteklovLean.Realization.Finite.DoublingFinal
public import SteklovLean.Realization.Finite.DoublingFreeBoundary

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The free boundary of the two families of doublings

`matched_free_boundary` (`γ ≥ 1`, uniformly on the force ball) and `genusZero_free_boundary`: the surfaces of
`doubling_initial_error` and `genusZero_initial_error` meet the unit sphere orthogonally.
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

/-- The sheets have height at most `√τ` on the collars of the inner boundary. -/
theorem window_collar_height {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) → smallWindow d τ 1 A →
      ∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ := by
  filter_upwards [baseAway_separated (U := U) (V := V) hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d sep hd hd1 u hu τ A hh hw i q hq
  change 0 < d at hd
  have ht : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
    rw [realizationCriticalHeight]
    linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  have h := hw q ht (sep u hu A hh q hq.1)
  unfold doublingSheets
  split <;> simpa only [abs_neg,one_mul] using h

/-- **The free boundary of the doublings with `γ ≥ 1`**, for all forces of the ball `‖F‖ ≤ d²`. -/
theorem matched_free_boundary (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K L δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hL : 0 < L) (hδ : 0 < δ)
    (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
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
            mixedAttachment A τ d G (D.patch a) → centresApart A δ → freeBoundary (doublingSurface A τ d Q) := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨_,_,set⟩ := matched_sheet_setting γ b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨δ₁,κ,hδ₁,hκ,gr⟩ := window_collarGraphs (U := ZMod γ) (V := ZMod b) (η := 1) gp one_pos
  obtain ⟨M,hM,win⟩ := matched_normal_window γ b hδ₁ hκ
  obtain ⟨_,_,_,rfl,_,_,_,pole⟩ := forceBall_boundaryWaist_log_scale γ b
  filter_upwards [set,half,win,gr,matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,
    window_free_boundary (U := ZMod γ) (V := ZMod b) (S := S) gp hL hM hS.le hε hε1,
    window_collar_height (U := ZMod γ) (V := ZMod b) gp,matched_sheet_bands γ b,
    window_exactHalfFrontier (U := ZMod γ) (V := ZMod b) gp hr,matched_sheet_exterior γ b,
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),pole,
    criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually gp (fullGraphs.high_cylinders (U := ZMod γ) (V := ZMod b) K hK),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half win gr cur main size bands fro ext ctl pole hhi cyl hd hd1 F hF z hz A τ h a B gap P v ho hB hP
      hu hu1 G D Q hD hg hq hatt apart
  obtain ⟨hv,hbg,hbw,hfw,hp,hh,hsq,sm,sm',cut,cb,hsep,_,_⟩ := win F hF z hz
  obtain ⟨_,_,N,set⟩ := set F hF z hz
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
  refine main _ hv A hbg hbw hfw hp hh sm' cb hsep ext (size _ hv A hh sm') (P := Q) (set h a hu hu1 hg hq hatt) N
    ?_ ?_ (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a (fro _ hv A hh sm' cut bands hsep a) D hD
    (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.2) (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.1.1.2)
    (fun i j => ⟨(W i j).2.1,fun y hy => by simpa only [one_mul] using ((W i j).2.2 y hy).1⟩)
    (fun j => ⟨rfl,half F hF z hz a P v hP hD j⟩)
  · rintro (k | j)
    · exact (br.full_seam k).charted
    · exact (br.half_seam j).charted
  · rintro k _ ⟨q,rfl⟩
    exact cyl _ hv hd hd1 hhi ctl hu hu1 h ho k α (B k) (gap k) (hB k) (hhigh k) χ hc he hs hn hm q

/-- **The free boundary of the doublings of genus zero.** -/
theorem genusZero_free_boundary (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K δ : ℝ} (hr : 0 < r) (hK : 0 < K) (hδ : 0 < δ) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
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
        freeBoundary (doublingSurface A τ d Q) := by
  have gp := genusZeroGamma_pos b
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  obtain ⟨_,_,set⟩ := genusZero_sheet_setting b
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨δ₁,κ,hδ₁,hκ,gr⟩ := window_collarGraphs (U := Fin 0) (V := ZMod b) (η := 1) gp one_pos
  filter_upwards [set,half,gr,hlim,genusZero_curvature_exists b hc he hs hn hm hr hK hδ ha ha1,
    window_free_boundary (U := Fin 0) (V := ZMod b) (S := S) gp hK hl hS.le hε hε1,
    window_collar_height (U := Fin 0) (V := ZMod b) gp,genusZero_sheet_bands b,
    window_exactHalfFrontier (U := Fin 0) (V := ZMod b) gp hr,genusZero_sheet_exterior b,
    genusZero_window_height b hδ₁ hκ,genusZero_window_height b one_pos one_pos,
    genusZero_proper_cuts b,genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set half gr hbg cur main size bands fro ext w w1 p cb rim hd hd1 A τ a B v hf hk D F Q hD emb hq hatt apart
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨_,N,set⟩ := set
  have h : fullGraphs A τ d := fun _ _ _ k => Fin.elim0 k
  have hh : ∀ k : Fin 0, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := fun k => Fin.elim0 k
  obtain ⟨_,W⟩ := gr _ le_rfl A hh w.1 w.2.2 p.2 r a
  have br := (cur a B v hf hk hD emb hq hatt apart).1 hu.1 hu.2 h
  refine main _ le_rfl A hbg.le ?_ (by simpa [A,genusZeroNativeData] using hl.le) (fun k => Fin.elim0 k) hh w1.2.2 cb rim.1
    ext (size _ le_rfl A hh w1.2.2) (P := Q) (set a emb hq hatt) N ?_ (fun k => Fin.elim0 k)
    (α := α) (E := C₁*(τ^2*|Real.log τ|^2)) a (fro _ le_rfl A hh w1.2.2 p.2 bands rim.1 a) D hD
    (fun j => hf.2 j) (fun j => ?_)
    (fun i j => ⟨(W i j).2.1,fun y hy => by simpa only [one_mul] using ((W i j).2.2 y hy).1⟩)
    (fun j => ⟨rfl,half a B v hf hk hD j⟩)
  · simp [A,genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  · rintro (k | j)
    · exact Fin.elim0 k
    · exact (br.half_seam j).charted
  · exact (hk j).2.1

end SteklovLean.Realization.Finite.StackOuter
