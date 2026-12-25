module

public import SteklovLean.Realization.Assembly.FullCutReads
public import SteklovLean.Realization.Assembly.HalfCutReads
public import SteklovLean.Realization.Assembly.HeightOnPieces

@[expose] public section

/-! **An element of `X_M` is a height on `M` in the sense of `heightOn`.** `exists_global_height`: for every surface with placed cuts, charts with edge and known pieces, and every `x` with matching jets, there is one function `w` on `M` which has the values of the pieces of `x` and satisfies `heightOn M s μ w`. No equation is assumed. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_294c268a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


/-- Comparison of the scale `s` with the conformal factors of the pieces, for heights of norm less than `B`. -/
structure ScaleCompared (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R m B μ : ℝ) (s : ExteriorAmbient → ℝ) : Prop where
  neckF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → 2 * B / (m * (G.aF e * Real.cosh q.1)) ≤ μ / s (G.pF e + G.qF e (G.YF e q))
  neckH : ∀ e, ∀ q ∈ halfBox (SH e), 2 * B / (m * (G.aH e * Real.cosh q.1)) ≤ μ / s (0 + G.qH e (G.YH e q))
  sheet : ∀ i, ∀ q ∈ closedOutside (T i) R, SlopeBound (T i) B (m * filledDoublingScale (T i).d q.1) (μ / s (G.X i q)) q

/-- The conclusion of `Wide.halfCut_link`. -/
def HalfCutLinks (e₀ R₀ : ℝ) : Prop :=
  ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (a S s R : ℝ), Wide.IsHalfCut T N X Z j θ L a S s R e₀ R₀ →
    ∀ M : Set ExteriorAmbient, (∀ Y ∈ M, 1 ≤ ‖Y‖) → (∀ Y ∈ M, ∃ Φ D y, SteklovLean.Realization.Finite.InitialError.surfaceChart M Φ D y ∧ Φ y = Y) → ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → (∃ r, 0 < r ∧ EdgeChart M (halfBox S) (0, 1) r N (s * S, φ)) →
      (∀ q ∈ closedOutside T R, ∃ r, 0 < r ∧ EdgeChart M {q | filledDoublingA T.d ≤ q.1} (1, 0) r X q) →
      CutLink M N X (cutChart R Z) (cutChange L a s R Z) (cutPoint (filledDoublingC T.d) (T.θH j) R) (halfBox S) (closedOutside T R) {x | |x.2| ≤ Real.pi / 2} (0, φ)

/-- The points of the full cuts, for `x ∈ X_M`. -/
theorem PiecesOn.global_full_reads {e₁ R₁ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (r1 : R₁ ≤ 1 / 4) (he1 : e₀ ≤ e₁) (hr1 : R₀ ≤ R₁) {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (hα : 0 < (α : ℝ)) (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) {m : ℝ} (hm : 0 < m) (edge : G.AreEdgeCharts SF SH R m M)
    {x : BrokenHeights hF hH T hR α δ} (hx : G.IsGlobal hF hH hR δ eF eH x) {w : ExteriorAmbient → ℝ} {εF : EF → ℝ} {σ : I → ℝ} (p : EF × Bool) (oF : σ (eF p).1 * endSign p.2 = εF p.1) (hε : |εF p.1| = 1)
    (wF : ∀ q : Pl, |q.1| ≤ SF p.1 → w (G.pF p.1 + G.qF p.1 (G.YF p.1 q)) = εF p.1 * Jets.heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) 0 q)
    (wX : ∀ q ∈ closedOutside (T (eF p).1) R, w (G.X (eF p).1 q) = σ (eF p).1 * (SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1) q) (a0 : 0 < G.aF p.1) {φ : ℝ} (hφ : |φ| < 4) :
    ∃ Zc : Pl → ExteriorAmbient, Zc (0, φ) = G.pF p.1 + G.qF p.1 (G.YF p.1 (endSign p.2 * SF p.1, φ)) ∧ Zc (0, φ) = G.X (eF p).1 (cutCircle (T (eF p).1) R (.inl (eF p).2) φ) ∧
      ReadsHeight M w univ Zc (2 * ‖x.1.1 p.1‖ / (m * (G.aF p.1 * Real.cosh (SF p.1)))) (0, 1) (0, φ) := by
  obtain ⟨g, reg, C2⟩ := globalHeights_full_regular HF r1 he1 hr1 hα cuts hx p φ
  obtain ⟨-, Z, c, hc, hc1, -, k⟩ := cuts.full p
  have hs : 12 ≤ filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val := by rw [k.scale]; exact k.far
  have hR4 : R ≤ 1 / 4 := (k.small.trans hr1).trans r1
  have far := k.high
  have sm : 2 * R / filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val ≤ ((T (eF p).1).tF (eF p).2).val - filledDoublingA (T (eF p).1).d :=
    ((div_le_one (by linarith)).mpr (by linarith)).trans (by linarith)
  have K := h.full_reads hm edge p oF hε wF wX a0 (by linarith) sm (by linarith) hφ reg C2
  exact ⟨_, K.1, reg.sheet.self_of_nhds.symm, K.2⟩

/-- The points of the half cuts, for `x ∈ X_M`. -/
theorem PiecesOn.global_half_reads {e₂ R₂ e₃ R₃ K₀ e₀ R₀ : ℝ} (HL : HalfCutLinks e₂ R₂) (HH : Wide.HalfCutConstants K₀ e₃ R₃) (he2 : e₀ ≤ e₂) (hr2 : R₀ ≤ R₂) (he3 : e₀ ≤ e₃) (hr3 : R₀ ≤ R₃) {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (hα : 0 < (α : ℝ)) (hκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j)
    (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) {m : ℝ} (hm : 0 < m) (edge : G.AreEdgeCharts SF SH R m M) {x : BrokenHeights hF hH T hR α δ} (hx : G.IsGlobal hF hH hR δ eF eH x) {w : ExteriorAmbient → ℝ} {εH : EH → ℝ} {σ : I → ℝ} (p : EH × Bool) (oH : σ (eH p).1 * endSign p.2 = εH p.1) (hε : |εH p.1| = 1)
    (wH : ∀ q ∈ halfBox (SH p.1), w (0 + G.qH p.1 (G.YH p.1 q)) = εH p.1 * Jets.heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val 0 q)
    (wX : ∀ q ∈ closedOutside (T (eH p).1) R, w (G.X (eH p).1 q) = σ (eH p).1 * (SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1) q) (a0 : 0 < G.aH p.1) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    ∃ Zc : Pl → ExteriorAmbient, Zc (0, φ) = 0 + G.qH p.1 (G.YH p.1 (endSign p.2 * SH p.1, φ)) ∧ Zc (0, φ) = G.X (eH p).1 (cutCircle (T (eH p).1) R (.inr (eH p).2) φ) ∧
      ReadsHeight M w {x | |x.2| ≤ Real.pi / 2} Zc (2 * ‖(x.1.2.2.1 p.1).val‖ / (m * (G.aH p.1 * Real.cosh (SH p.1)))) (0, 1) (0, φ) := by
  have ab : |endSign p.2 * SH p.1| ≤ SH p.1 := by rw [abs_mul, abs_of_pos (h.posH p.1)]; cases p.2 <;> simp [endSign]
  obtain ⟨Z, θ, L, -, k⟩ := cuts.half p
  have link := HL _ _ _ Z _ θ L _ _ _ R (k.mono he2 hr2) M h.exterior h.charts φ hφ (h.edgeH p.1 (endSign p.2 * SH p.1, φ) ⟨ab, hφ⟩) (h.edgeX _)
  have cl := (HH _ _ _ Z _ θ L _ _ _ R (k.mono he3 hr3)).2.2
  have C2 := globalHeights_half_regular HH he3 hr3 hα hκ hx p k hφ
  have c0 : 0 < filledDoublingC (T (eH p).1).d := lt_of_lt_of_le (by norm_num) k.lower
  have K := h.half_reads hm edge p oH hε wH wX a0 c0 hφ link (fun ψ hψ => (cl ψ hψ).1) (cl φ hφ).2.1 C2
  refine ⟨_, K.1, ?_, K.2⟩
  rw [cutCircle_half]
  exact (link.sheet.self_of_nhdsWithin link.mem).symm

/-- `heightOn` for an element of `X_M`, with the constants of the cuts. -/
theorem PiecesOn.global_heightOn {e₁ R₁ e₂ R₂ e₃ R₃ K₀ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (r1 : R₁ ≤ 1 / 4) (he1 : e₀ ≤ e₁) (hr1 : R₀ ≤ R₁) (HL : HalfCutLinks e₂ R₂) (HH : Wide.HalfCutConstants K₀ e₃ R₃) (he2 : e₀ ≤ e₂) (hr2 : R₀ ≤ R₂) (he3 : e₀ ≤ e₃) (hr3 : R₀ ≤ R₃)
    {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (hM : IsPreconnected M) {m : ℝ} (hm : 0 < m) (hα : 0 < (α : ℝ)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) (edge : G.AreEdgeCharts SF SH R m M) (rad : ∀ i, SheetRadii (T i) R)
    {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} (σ1 : ∀ i, |σ i| = 1) (oF : ∀ p : EF × Bool, σ (eF p).1 * endSign p.2 = εF p.1) (oH : ∀ p : EH × Bool, σ (eH p).1 * endSign p.2 = εH p.1) {x : BrokenHeights hF hH T hR α δ} (hx : G.IsGlobal hF hH hR δ eF eH x) {w : ExteriorAmbient → ℝ}
    (wF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → w (G.pF e + G.qF e (G.YF e q)) = εF e * Jets.heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0 q)
    (wH : ∀ e, ∀ q ∈ halfBox (SH e), w (0 + G.qH e (G.YH e q)) = εH e * Jets.heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 q)
    (wX : ∀ i, ∀ q ∈ closedOutside (T i) R, w (G.X i q) = σ i * (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) q)
    {B μ : ℝ} {s : ExteriorAmbient → ℝ} (hB : ‖x‖ < B) (hμ : 2 * B ≤ μ) (sc : ScaleCompared G SF SH R m B μ s) : SteklovLean.Realization.Flux.heightOn M s μ w := by
  have se (b : Bool) : |endSign b| = 1 := by cases b <;> simp [endSign]
  have eF1 (e : EF) : |εF e| = 1 := by rw [← oF (e, true), abs_mul, σ1, se, one_mul]
  have eH1 (e : EH) : |εH e| = 1 := by rw [← oH (e, true), abs_mul, σ1, se, one_mul]
  have aF (e : EF) : 0 < G.aF e := by obtain ⟨-, Z, c, hc, hc1, -, k⟩ := cuts.full (e, true); exact k.waist
  have aH (e : EH) : 0 < G.aH e := by obtain ⟨Z, θ, L, -, k⟩ := cuts.half (e, true); exact k.waist
  have n1 (e : EF) : ‖x.1.1 e‖ ≤ B := ((norm_le_pi_norm x.1.1 e).trans ((norm_fst_le x.1).trans (norm_fst_le x))).trans hB.le
  have n2 (e : EH) : ‖(x.1.2.2.1 e).val‖ ≤ B := ((norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))))).trans hB.le
  refine h.heightOn_of_cuts hM hm edge hα hδ hδ1 rad aF aH eF1 eH1 σ1 wF wH wX hB hμ (fun e q hq => ?_) (fun e q hq => ?_) sc.sheet
    (fun p φ hφ => h.global_full_reads HF r1 he1 hr1 hα cuts hm edge hx p (oF p) (eF1 p.1) (wF p.1) (wX (eF p).1) (aF p.1) hφ)
    fun p φ hφ => h.global_half_reads HL HH he2 hr2 he3 hr3 hα (fun i j => (rad i).above j) cuts hm edge hx p (oH p) (eH1 p.1) (wH p.1) (wX (eH p).1) (aH p.1) hφ
  · exact (div_le_div_of_nonneg_right (by linarith [n1 e]) (mul_pos hm (mul_pos (aF e) (Real.cosh_pos q.1))).le).trans (sc.neckF e q hq)
  · exact (div_le_div_of_nonneg_right (by linarith [n2 e]) (mul_pos hm (mul_pos (aH e) (Real.cosh_pos q.1))).le).trans (sc.neckH e q hq)

/-- `w` is the height `x` on `M`: it has the values of the pieces, with the signs of the normals, and satisfies `heightOn` for every compared scale. -/
structure IsHeightOf (G : SurfaceCharts EF EH I T) (M : Set ExteriorAmbient) (m : ℝ) (εF : EF → ℝ) (εH : EH → ℝ) (σ : I → ℝ) (x : BrokenHeights hF hH T hR α δ) (w : ExteriorAmbient → ℝ) : Prop where
  neckF : ∀ e, ∀ q : Pl, |q.1| ≤ SF e → w (G.pF e + G.qF e (G.YF e q)) = εF e * Jets.heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0 q
  neckH : ∀ e, ∀ q ∈ halfBox (SH e), w (0 + G.qH e (G.YH e q)) = εH e * Jets.heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 q
  sheet : ∀ i, ∀ q ∈ closedOutside (T i) R, w (G.X i q) = σ i * (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) q
  height : ∀ {B μ : ℝ} {s : ExteriorAmbient → ℝ}, ‖x‖ < B → 2 * B ≤ μ → ScaleCompared G SF SH R m B μ s → SteklovLean.Realization.Flux.heightOn M s μ w

/-- **Every element of `X_M` is one height on `M`.** -/
theorem PiecesOn.exists_isHeightOf {e₁ R₁ e₂ R₂ e₃ R₃ K₀ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (r1 : R₁ ≤ 1 / 4) (he1 : e₀ ≤ e₁) (hr1 : R₀ ≤ R₁) (HL : HalfCutLinks e₂ R₂) (HH : Wide.HalfCutConstants K₀ e₃ R₃) (he2 : e₀ ≤ e₂) (hr2 : R₀ ≤ R₂) (he3 : e₀ ≤ e₃) (hr3 : R₀ ≤ R₃)
    {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) (hM : IsPreconnected M) {m : ℝ} (hm : 0 < m) (hα : 0 < (α : ℝ)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) (edge : G.AreEdgeCharts SF SH R m M) (rad : ∀ i, SheetRadii (T i) R)
    {εF : EF → ℝ} {εH : EH → ℝ} {σ : I → ℝ} (σ1 : ∀ i, |σ i| = 1) (oF : ∀ p : EF × Bool, σ (eF p).1 * endSign p.2 = εF p.1) (oH : ∀ p : EH × Bool, σ (eH p).1 * endSign p.2 = εH p.1) {x : BrokenHeights hF hH T hR α δ} (hx : x ∈ G.globalHeights hF hH hR δ eF eH) :
    ∃ w, IsHeightOf G M m εF εH σ x w := by
  have e := h.exists_height hM (fun i j => (rad i).above j) oF oH hx
  refine e.imp fun w k => ?_
  exact ⟨k.1, k.2.1, k.2.2, fun hB hμ sc => h.global_heightOn HF r1 he1 hr1 HL HH he2 hr2 he3 hr3 hM hm hα hδ hδ1 cuts edge rad σ1 oF oH hx k.1 k.2.1 k.2.2 hB hμ sc⟩

/-- The statement of `PiecesOn.exists_isHeightOf`, for cuts with the constants `e₀`, `R₀`. -/
def GlobalHeightConstants (e₀ R₀ : ℝ) : Prop :=
  ∀ (EF EH I : Type) [Fintype EF] [Fintype EH] [Fintype I] (SF : EF → ℝ) (SH : EH → ℝ) (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (T : I → ReferenceSheet) (R : ℝ) (hR : 0 < R) (α : ℝ≥0) (δ : ℝ)
    (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (G : SurfaceCharts EF EH I T) (M : Set ExteriorAmbient) (m : ℝ), 0 < m → 0 < (α : ℝ) → 0 ≤ δ → δ ≤ 1 →
    PiecesOn G SF SH R eF eH M → IsPreconnected M → CutsPlaced G SF SH R eF eH e₀ R₀ → G.AreEdgeCharts SF SH R m M → (∀ i, SheetRadii (T i) R) →
    ∀ (εF : EF → ℝ) (εH : EH → ℝ) (σ : I → ℝ), (∀ i, |σ i| = 1) → (∀ p : EF × Bool, σ (eF p).1 * endSign p.2 = εF p.1) → (∀ p : EH × Bool, σ (eH p).1 * endSign p.2 = εH p.1) →
    ∀ x : BrokenHeights hF hH T hR α δ, x ∈ G.globalHeights hF hH hR δ eF eH → ∃ w, IsHeightOf G M m εF εH σ x w

theorem exists_global_height : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ GlobalHeightConstants e₀ R₀ := by
  obtain ⟨e₁, R₁, h1, h2, r1, HF⟩ := fullCut_constants
  obtain ⟨e₂, R₂, h3, h4, HL⟩ := Wide.halfCut_link
  obtain ⟨K₀, e₃, R₃, -, h5, h6, HH⟩ := Wide.halfCut_constants
  refine ⟨min e₁ (min e₂ e₃), min R₁ (min R₂ R₃), lt_min h1 (lt_min h3 h5), lt_min h2 (lt_min h4 h6), ?_⟩
  intro EF EH I _ _ _ SF SH hF hH T R hR α δ eF eH G M m hm hα hδ hδ1 h hM cuts edge rad εF εH σ σ1 oF oH x hx
  exact h.exists_isHeightOf HF r1 (min_le_left _ _) (min_le_left _ _) HL HH ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hM hm hα hδ hδ1 cuts edge rad σ1 oF oH hx


end Steklov.Realization.Nonlinear
