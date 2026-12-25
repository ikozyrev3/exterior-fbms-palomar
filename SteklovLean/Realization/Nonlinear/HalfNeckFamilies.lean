module

public import SteklovLean.Realization.Analytic.StackingGlued
public import SteklovLean.Realization.Nonlinear.EdgeChart

@[expose] public section

/-! **lem:nonlinear, first assertion: the half necks of the constructed surfaces.** `HalfEdgeData`: the regularity and the Neumann conditions of one half bridge. `matched_half_edgeData`, `genusZero_half_edgeData`: they hold for both doublings.
`half_necks_edgeChart_family` (every family of doublings) and `stacking_necks_edgeChart`: under these conditions the half necks are charts with edge of every surface containing the placed half bridges. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The regularity and the Neumann conditions of one half bridge. -/
structure HalfEdgeData (D : StackHalfBridge) (ρ : ℝ) : Prop where
  valid : D.valid ρ
  regular : heightsRegular D ρ
  middleNeumann : ∀ y, |y| < 4 * ρ → DifferentiableAt ℝ (uncurry D.B) (0, y) ∧ fderiv ℝ (uncurry D.B) (0, y) (1, 0) = 0
  collarNeumann : ∀ (i : Fin 2) (y : ℝ), D.a * (Real.cosh 1 + 1) < |y| → |y| < 4 * ρ → edgeNeumann (D.collar ρ (sheetSign i)) y

theorem HalfEdgeData.neumann {D : StackHalfBridge} {ρ : ℝ} (h : HalfEdgeData D ρ) (d y : ℝ) (hd : |d| = 1) (h1 : D.a * (Real.cosh 1 + 1) < |y|) (h2 : |y| < 4 * ρ) : edgeNeumann (D.collar ρ d) y := by
  rcases (abs_eq zero_le_one).mp hd with rfl | rfl
  · simpa [sheetSign] using h.collarNeumann 1 y h1 h2
  · simpa [sheetSign] using h.collarNeumann 0 y h1 h2

/-- **The half necks of every family of doublings are charts with edge.** -/
theorem half_necks_edgeChart_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K' : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        let D := halfBridgeOf χ a c B v outer
        HalfEdgeData D (Real.sqrt τ) → ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (N : Set ExteriorAmbient), Q '' range (D.rectangle (Real.sqrt τ)) ⊆ N → ∀ x ∈ halfBox S,
          EdgeChart N (halfBox S) (0, 1) (a * Real.cosh x.1 / 2) (fun x => Q (neckPiece true χ ψ S a k 0 c (uncurry B) (fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) x)) x := by
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, half⟩ := doubling_half_data ha ha1
  let N₀ := max 1 (max K₂ K')
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n3 : K₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n4' : K' ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n4 := n4'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  have bh := half_neck_edgeChart hc he hs hn hm hψ h0 h1 hM hN hr₂ ha ha1
  have idh := half_interpolant_eq hc he hs hn hm (α := α) hN hr₂
  have gp := DF.pos
  filter_upwards [DF.waist, DF.above, waist_eventually gp (bh.and idh), waist_eventually gp (root_log_small he₂),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d waist above bh small hd hd1 A v₀ hA u τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have sm := (small _ hv).1
  have big (a : ℝ) (hp : 0 < a) : 0 ≤ a * |Real.log τ| ^ 2 * τ := by positivity
  intro j B v hdata outer a k c D E S hS hcut Q M' hQ x hx
  obtain ⟨B', k', eB, mid, _⟩ := half d hd hd1.le τ ht sm A hp K' j B v hdata
  obtain ⟨hp', hτa, haτ, hβ', _, _, _, _, _, hgap, _⟩ := hdata
  have ek : k = k' := traceFree_eq (by positivity) eB mid
  have hK0 : 0 ≤ N₀ := by linarith
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht hK0 hp' ha ha1 (halfGapEstimate_mono n4' hp' hgap)
  have hat := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact hβ'.trans (mul_le_mul_of_nonneg_right n4 hp'.le)
  have mid' := middleGraph_mono n3 mid
  rw [← ek] at mid'
  exact (bh _ hv).1 D 0 _ S B' v
    { cutoff := rfl, valid := E.valid, regular := E.regular, middleNeumann := E.middleNeumann, collarNeumann := E.neumann, waist := hat, slope := hbc, middle := eB, graph := mid', gapMem := mQ
      gapNorm := nQ.trans (mul_le_mul_of_nonneg_right (by simp only [N]; linarith) (big a hp'))
      collar := fun sign hsg F T T2 x x1 x2 x3 => (bh _ hv).2 a c k 0 _ B B' v F hp' hat hbc eB mid' sign hsg outer T T2 x x1 x2 (x3 rfl)
      pos := hS, cut := hcut } Q M' hQ x hx

/-- **The half necks of the stacking are charts with edge.** -/
theorem stacking_necks_edgeChart {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α A r : ℝ} (hr : 0 < r) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfInnerData A r τ a c α B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      let D := halfBridgeOf χ a c B v outer
      HalfEdgeData D (Real.sqrt τ) → ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (N : Set ExteriorAmbient), Q '' range (D.rectangle (Real.sqrt τ)) ⊆ N → ∀ x ∈ halfBox S,
        EdgeChart N (halfBox S) (0, 1) (a * Real.cosh x.1 / 2) (fun x => Q (stackingHalfNeck τ χ ψ S a c B v outer x)) x := by
  let N₀ := max 1 A
  let N := 28 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n2' : A ≤ N₀ := le_max_right _ _
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  filter_upwards [half_neck_edgeChart hc he hs hn hm hψ h0 h1 hM hN hr ha ha1, half_interpolant_eq hc he hs hn hm (α := α) hN hr, self_mem_nhdsWithin] with τ main ident ht
  change 0 < τ at ht
  intro a c B v ⟨⟨k, t, mid⟩, hp, _, h2, h3, hgap, _⟩ outer D E S hS hcut Q M' hQ x hx
  have mid := mid α ha ha1
  have ek : articleBridgeMiddleGraphTraceFreeCoefficient B = k := traceFree_eq (ρ := 1) one_pos (fun _ _ => rfl) mid
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht (by linarith : 0 ≤ N₀) hp ha ha1 (halfGapEstimate_mono n2' hp hgap)
  have hat := h2.trans (mul_le_mul_of_nonneg_right n2 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right n2 hp.le)
  have mid' := middleGraph_mono n2 mid
  rw [← ek] at mid'
  exact main D t _ S (uncurry B) v
    { cutoff := rfl, valid := E.valid, regular := E.regular, middleNeumann := E.middleNeumann, collarNeumann := E.neumann, waist := hat, slope := hbc, middle := fun _ _ => rfl, graph := mid', gapMem := mQ, gapNorm := nQ
      collar := fun sign hsg F T T2 x x1 x2 x3 => ident a c _ t _ B (uncurry B) v F hp hat hbc (fun _ _ => rfl) mid' sign hsg outer T T2 x x1 x2 (x3 rfl)
      pos := hS, cut := hcut } Q M' hQ x hx

section Window
variable {U V : Type} [Fintype U] [Fintype V]

/-- The edge conditions of the half bridges, in the window of the doubling parameters. -/
theorem window_half_edgeData {G K L : ℝ} (hg : 0 < G) (hK : 0 < K) (hL : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      (∀ k, Real.artanh (realizationCriticalParameter d) + 1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ →
      (∀ i, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A i q| ≤ Real.sqrt τ) →
      ∀ {r : ℝ} (a : collarAtlas A τ d r) (_ : exactHalfFrontier A τ d r) (D : HalfInputs V), D.valid a K →
      (∀ j, collarGapField A τ d j (Function.uncurry (D.B j)) (D.v j)) →
      (∀ j, markedGraph (realizationCriticalParameter d) (Real.Angle.toReal (A.boundaryAngle j)) (Real.sqrt τ)
        (Function.uncurry (D.B j))) →
      (∀ i j, ContinuousOn (a.height i j) (BridgeScale.halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ BridgeScale.halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      ∀ j, (D.chartBridge a j).valid (Real.sqrt τ) → HalfEdgeData (D.chartBridge a j) (Real.sqrt τ) := by
  obtain ⟨r',_,local_⟩ := window_half_local (U := U) (V := V) hg
  obtain ⟨ε₂,hε₂,middle⟩ := markedGraph_neumann
  filter_upwards [local_,window_half_heights (U := U) (V := V) hg hK,window_half_neumann (U := U) (V := V) hg hK,
    doubling_sheets_immersed (U := U) (V := V) hg hL,waist_eventually_small hg hε₂,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d lo heights neu imm hs hd hd1 u hu τ A hbg hbw hfw hp hh hw hb hsep size r a fro D hD hgap mk hhe j hv
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have im := imm u hu A hbg hbw hfw hp
  obtain ⟨w,_⟩ := lo u hu A hh hw hb hsep
  refine ⟨hv, heights u hu A hh hp hw hb hsep im w a D hD j (hgap j) (fun i => hhe i j), fun y hy => ?_,
    fun i y y₁ y₂ => neu u hu A hh hp hw hb hsep im size w a fro D hD j (hgap j) (mk j) (fun i => hhe i j) hv i y y₁ y₂⟩
  obtain ⟨_,_,_,_,h⟩ := mk j (0,y) (by simpa [Prod.norm_def] using hy.le)
  exact ⟨h.differentiableAt (by simp),middle d hd hd1.le (A.boundaryAngle j) hρ (hs u hu) (mk j) y hy⟩
end Window

/-- **The edge conditions for the doublings with `γ, b ≥ 1`.** -/
theorem matched_half_edgeData (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r L : ℝ} (hr : 0 < r) (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        let A := referenceData γ b d z
        let τ := referenceWaist γ b d
        ∀ (a : collarAtlas A τ d r) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), (∀ j, forcedHalfData A τ d α L j (P j) (v j)) →
            let D := forcedHalfInputs A τ d α P v χ
            D.valid a L → ∀ j, HalfEdgeData (D.chartBridge a j) (Real.sqrt τ) := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := matched_half_rings γ b hc he hs hn hm hL ha ha1 hr
  obtain ⟨δ₁,κ,hδ₁,hκ,gr⟩ := window_collarGraphs (U := ZMod γ) (V := ZMod b) (η := 1) gp one_pos
  obtain ⟨M,hM,win⟩ := matched_normal_window γ b hδ₁ hκ
  filter_upwards [half,win,gr,window_half_edgeData (U := ZMod γ) (V := ZMod b) gp hL hM,
    window_collar_height (U := ZMod γ) (V := ZMod b) gp,matched_sheet_bands γ b,window_exactHalfFrontier (U := ZMod γ) (V := ZMod b) gp hr]
    with d half win gr main size bands fro F hF z hz A τ a P v hP D hD j
  obtain ⟨hv,hbg,hbw,hfw,hp,hh,hsq,sm,sm',cut,cb,hsep,_,_⟩ := win F hF z hz
  obtain ⟨z₁,h₁,_,bands⟩ := bands F hF
  have e₁ : z₁ = z := Subtype.ext (h₁.trans hz.symm)
  subst z₁
  obtain ⟨_,W⟩ := gr _ hv A hh hsq sm cut r a
  exact main _ hv A hbg hbw hfw hp hh sm' cb hsep (size _ hv A hh sm') a (fro _ hv A hh sm' cut bands hsep a) D hD
    (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.2) (fun j => (hP j).2.2.2.2.2.2.2.2.2.2.1.1.2)
    (fun i j => ⟨(W i j).2.1,fun y hy => by simpa only [one_mul] using ((W i j).2.2 y hy).1⟩) j (half F hF z hz a P v hP hD j).1

/-- **The edge conditions for the doublings of genus zero.** -/
theorem genusZero_half_edgeData (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α r K : ℝ} (hr : 0 < r) (hK : 0 < K) (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
        D.valid a K → ∀ j, HalfEdgeData (D.chartBridge a j) (Real.sqrt τ) := by
  have gp := genusZeroGamma_pos b
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,_,half⟩ := genusZero_half_rings b hc he hs hn hm hK ha ha1 hr
  obtain ⟨δ₁,κ,hδ₁,hκ,gr⟩ := window_collarGraphs (U := Fin 0) (V := ZMod b) (η := 1) gp one_pos
  filter_upwards [half,gr,hlim,window_half_edgeData (U := Fin 0) (V := ZMod b) gp hK hl,
    window_collar_height (U := Fin 0) (V := ZMod b) gp,genusZero_sheet_bands b,
    window_exactHalfFrontier (U := Fin 0) (V := ZMod b) gp hr,
    genusZero_window_height b hδ₁ hκ,genusZero_window_height b one_pos one_pos,
    genusZero_proper_cuts b,genusZero_collarBound b (half_pos one_pos),genusZero_rimIncidence b]
    with d half gr hbg main size bands fro w w1 p cb rim A τ a B v hf hk D hD j
  have hh : ∀ k : Fin 0, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := fun k => Fin.elim0 k
  obtain ⟨_,W⟩ := gr _ le_rfl A hh w.1 w.2.2 p.2 r a
  refine main _ le_rfl A hbg.le ?_ (by simpa [A,genusZeroNativeData] using hl.le) (fun k => Fin.elim0 k) hh w1.2.2 cb rim.1
    (size _ le_rfl A hh w1.2.2) a (fro _ le_rfl A hh w1.2.2 p.2 bands rim.1 a) D hD
    (fun j => hf.2 j) (fun j => (hk j).2.1)
    (fun i j => ⟨(W i j).2.1,fun y hy => by simpa only [one_mul] using ((W i j).2.2 y hy).1⟩) j (half a B v hf hk hD j).1
  simp [A,genusZeroNativeData,ZMod.card]
  unfold L
  linarith [abs_nonneg (-genusZeroGamma b)]


end Steklov.Realization.Nonlinear
