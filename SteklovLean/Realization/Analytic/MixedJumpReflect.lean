module

public import SteklovLean.Realization.Analytic.GluedNeckOperators
public import SteklovLean.Realization.Analytic.MixedProjectedReflect
public import SteklovLean.Realization.Nonlinear.MirrorJumps

@[expose] public section

/-! **A height without jumps is reflected to a height without jumps, also when there are full cuts** (`gluedImage_mixedReflect`). The heights of the sheets agree next to the cuts, and by continuity at the cuts, so no hypothesis on the jumps is needed for the corrections (`jump_mixedReflect`). -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.BridgeTail
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_43cb8b63_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Circ" => AddCircle (2 * Real.pi)
local notation "E3" => ExteriorAmbient

/-- Two functions with one-sided derivatives at `0` that agree on the right of `0` agree at `0`. -/
theorem eq_at_cut {f g : ℝ → ℝ} {P Q : ℝ} (hf : HasDerivWithinAt f P (Ici 0) 0) (hg : HasDerivWithinAt g Q (Ici 0) 0) (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), f ρ = g ρ) : f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt.mono Ioi_subset_Ici_self) (hg.continuousWithinAt.mono Ioi_subset_Ici_self) h

/-- The heights of the sheet in the charts of two reflected full cuts. -/
theorem centreHeight_reflect {t l R θ θ' : ℝ} {u u' : Pl → ℝ} (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (hθ : (θ' : Circ) = ((0 - θ : ℝ) : Circ)) (ρ φ : ℝ)
    (h : u' (centreMark t θ l ((R : ℂ) * Complex.exp (Jets.planeC (ρ, φ)))) = u (sheetReflect 0 (centreMark t θ l ((R : ℂ) * Complex.exp (Jets.planeC (ρ, φ)))))) :
    centreHeight t θ l R u' (ρ, φ) = centreHeight t θ' l R u (ρ, -φ) := by
  refine Eq.trans h ?_
  have e : (R : ℂ) * Complex.exp (Jets.planeC (ρ, -φ)) = (starRingEnd ℂ) ((R : ℂ) * Complex.exp (Jets.planeC (ρ, φ))) := by
    have e1 : Jets.planeC (ρ, -φ) = (starRingEnd ℂ) (Jets.planeC (ρ, φ)) := Complex.ext rfl rfl
    rw [e1, map_mul, Complex.conj_ofReal, Complex.exp_conj]
  unfold centreHeight
  rw [e]
  set z := (R : ℂ) * Complex.exp (Jets.planeC (ρ, φ))
  refine eq_of_coe_eq hper _ ?_
  change ((0 - (θ + z.im / l) : ℝ) : Circ) = ((θ' + -z.im / l : ℝ) : Circ)
  rw [AddCircle.coe_add (p := 2 * Real.pi) θ', hθ, ← AddCircle.coe_add]
  exact congrArg _ (by ring)

/-- **The points of the sheet next to a full cut are outside all holes.** -/
theorem centrePoint_outside {T : ReferenceSheet} {R : ℝ} (hR : 0 < R) (apart : CentresApart R (sheetTau T.tF) (mixAngle T.θF T.θH) fun j => filledDoublingScale T.d (sheetTau T.tF j)) (j : Fin T.γ)
    (hRc : 37 / 20 * R ≤ filledDoublingScale T.d (T.tF j).val * Real.pi) (low : 37 / 20 * R ≤ filledDoublingScale T.d (T.tF j).val * ((T.tF j).val - filledDoublingA T.d)) {x : Pl} (h0 : 0 < x.1) (h1 : Real.exp x.1 < 37 / 20) :
    T.outside R (centreMark (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) ((R : ℂ) * Complex.exp (Jets.planeC x))) := by
  have hl : 0 < filledDoublingScale T.d (T.tF j).val := filledDoublingScale_pos_all T.pole.le T.le_half _
  have nz := norm_cutPoint hR x
  have ex := Real.one_lt_exp_iff.mpr h0
  set z := (R : ℂ) * Complex.exp (Jets.planeC x)
  set l := filledDoublingScale T.d (T.tF j).val
  have nz1 : ‖z‖ < 37 / 20 * R := by rw [nz]; nlinarith
  have e : centreCoord (sheetTau (β := T.β) T.tF (.inl j)) (mixAngle T.θF T.θH (.inl j)) (filledDoublingScale T.d (sheetTau (β := T.β) T.tF (.inl j))) (centreMark (T.tF j).val (T.θF j) l z) = z :=
    centreCoord_centreMark (t := (T.tF j).val) (θ := T.θF j) hl (by linarith)
  refine ⟨?_, fun k => ?_⟩
  · change filledDoublingA T.d ≤ (T.tF j).val + z.re / l
    have h2 := (abs_le.mp (Complex.abs_re_le_norm z)).1
    have h3 : -((T.tF j).val - filledDoublingA T.d) ≤ z.re / l := by
      rw [le_div_iff₀ hl]
      nlinarith
    linarith
  · have pk := filledDoublingScale_pos_all T.pole.le T.le_half (sheetTau T.tF k)
    change R / filledDoublingScale T.d (sheetTau T.tF k) < _
    rw [div_lt_iff₀ pk, mul_comm, ← norm_centreCoord pk]
    by_cases hk : k = .inl j
    · rw [hk, e, nz]
      nlinarith
    · have := (apart (centreMark (T.tF j).val (T.θF j) l z) (.inl j) k (Ne.symm hk) (by rw [e]; exact nz1)).1
      linarith

/-- The difference of the conormal derivatives at a full hole, for a reflected height. -/
theorem fullHole_reflect {H : SheetHeightData} {t t' l l' R θ θ' : ℝ} (ht : t' = t) (hl : l' = l) {S : E3 ≃ₗᵢ[ℝ] E3} {Z Z' : Pl → E3} {L L' : H.Space →L[ℝ] CircleC1Jet H.α} (hL : IsFullFlatDifference H t θ l R Z L) (hL' : IsFullFlatDifference H t' θ' l' R Z' L')
    (mir : ∀ φ : ℝ, ∀ᶠ q in 𝓝 ((0, φ) : Pl), Z q = S (Z' (sheetReflect 0 q))) {v v' : H.Space}
    (rad : ∀ φ : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), centreHeight t θ l R (H.toFun v') (ρ, φ) = centreHeight t θ' l R (H.toFun v) (ρ, -φ))
    (der' : ∀ φ : ℝ, ∃ P : ℝ, HasDerivWithinAt (fun ρ => centreHeight t θ l R (H.toFun v') (ρ, φ)) P (Ici 0) 0)
    (der : ∀ φ : ℝ, ∃ P Q : ℝ, HasDerivWithinAt (fun ρ => centreHeight t' θ' l' R (H.toFun v) (ρ, φ)) P (Ici 0) 0 ∧ HasDerivAt (fun φ => centreHeight t' θ' l' R (H.toFun v) (0, φ)) Q φ) :
    L v' = circleC1NegCLM H.α (L' v) := by
  subst ht hl
  refine circleC1Jet_ext fun φ => ?_
  have val (φ : ℝ) : centreHeight t' θ l' R (H.toFun v') (0, φ) = centreHeight t' θ' l' R (H.toFun v) (0, -φ) := by
    obtain ⟨P', h1⟩ := der' φ
    obtain ⟨P, Q, h2, -⟩ := der (-φ)
    exact eq_at_cut h1 h2 (rad φ)
  obtain ⟨P, Q, hP, hQ⟩ := der (-φ)
  have ev : (fun ρ => centreHeight t' θ l' R (H.toFun v') (ρ, φ)) =ᶠ[𝓝[≥] 0] fun ρ => centreHeight t' θ' l' R (H.toFun v) (ρ, -φ) := by
    rw [← Ioi_insert, nhdsWithin_insert]
    exact Filter.eventually_sup.mpr ⟨Filter.eventually_pure.mpr (val φ), rad φ⟩
  have hP' := hP.congr_of_eventuallyEq ev (val φ)
  have hQ' : HasDerivAt (fun φ => centreHeight t' θ l' R (H.toFun v') (0, φ)) (-Q) φ := by
    have c := HasDerivAt.comp φ hQ (hasDerivAt_neg φ)
    exact (c.congr_deriv (mul_neg_one Q)).congr_of_eventuallyEq (Eventually.of_forall val)
  have k1 := hL v' φ P (-Q) hP' hQ'
  have k2 := hL' v (-φ) P Q hP hQ
  obtain ⟨a1, a2⟩ := chartEntries_reflect (mir φ)
  have ep : sheetReflect 0 ((0, φ) : Pl) = (0, -φ) := Prod.ext rfl (zero_sub _)
  rw [ep] at a1 a2
  rw [a1, a2] at k1
  have k3 : values (circleC1NegCLM H.α (L' v)).val.1 (φ : Circ) = values (L' v).val.1 ((-φ : ℝ) : Circ) := congrArg (values (L' v).val.1) (AddCircle.coe_neg (p := 2 * Real.pi) (x := φ)).symm
  refine k1.trans (Eq.trans ?_ (k3.trans k2).symm)
  ring

/-- What `PieceDifferences.Reads` says at an end of a full neck. -/
def FullEndReads {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (a : ℝ) (p : E3) (Q : E3 ≃ₗᵢ[ℝ] E3) (Y : Pl → E3) (r : Bool) (E : NeckC2HolderJet hS.le α →L[ℝ] CircleC1Jet α) : Prop :=
  ∀ U, ∀ φ : ℝ, values ((neckC2RadialTraceCLM hS.le α (cylinderEndpoint hS r) + E) U).val.1 (φ : Circ) =
    a * Real.cosh (cylinderEndpoint hS r).1 * (articleAuxiliaryRadialOmegaAmbient (p + Q (bridgeCentre false)) / articleAuxiliaryRadialOmegaAmbient (p + Q (Y ((cylinderEndpoint hS r).1, φ))) *
      conormal (entries (jetOf Y) (neckFactor p Q Y) ((cylinderEndpoint hS r).1, φ)) fun m => heightJet hS.le U m ((cylinderEndpoint hS r).1, φ))

theorem fullEnd_algebra {L1 L2 t1 t2 e1 e2 m A1 A2 B1 B2 u1 u2 U1 U2 : ℝ} (a1 : L1 = t1 + e1) (k1 : L1 = m * (A1 * u1 + A2 * u2)) (c1 : A1 = B1) (c2 : A2 = -B2) (d1 : u1 = 1 * U1) (d2 : u2 = -1 * U2) (k2 : L2 = m * (B1 * U1 + B2 * U2)) (a2 : L2 = t2 + e2) (b2 : t1 = t2) : e1 = e2 := by
  subst c1 c2 d1 d2
  have : L1 = L2 := by rw [k1, k2]; ring
  linarith

set_option maxHeartbeats 4000000 in
/-- The difference of the conormal derivatives at an end of a reflected full neck. -/
theorem FullEndReads.reflect {S S' : ℝ} (h : S' = S) (hS' : 0 < S') (hS : 0 < S) {α : ℝ≥0} {a a' : ℝ} (ha : a' = a) {p p' : E3} (hp : ‖p'‖ = ‖p‖) {Q Q' O : E3 ≃ₗᵢ[ℝ] E3} {Y Y' : Pl → E3} {r : Bool}
    (mir : ∀ x : Pl, |x.1| ≤ S → ∀ᶠ q in 𝓝 x, p + Q (Y q) = O (p' + Q' (Y' (sheetReflect 0 q)))) {E : NeckC2HolderJet hS.le α →L[ℝ] CircleC1Jet α} {E' : NeckC2HolderJet hS'.le α →L[ℝ] CircleC1Jet α}
    (k : FullEndReads hS a p Q Y r E) (k' : FullEndReads hS' a' p' Q' Y' r E') (U : NeckC2HolderJet hS'.le α) : E (fullHeightTo h hS'.le hS.le α U) = circleC1NegCLM α (E' U) := by
  subst h ha
  refine circleC1Jet_ext fun φ => ?_
  have k1 := (k (fullHeightTo rfl hS'.le hS'.le α U) φ).trans (aux_rigid p Q Y _ _ _ _)
  have k2 := (k' U (0 - φ)).trans (aux_rigid p' Q' Y' _ _ _ _)
  have co : ((0 - φ : ℝ) : Circ) = -(φ : Circ) := by rw [zero_sub, AddCircle.coe_neg]
  have w : articleAuxiliaryRadialOmegaAmbient (p + Q (bridgeCentre false)) = articleAuxiliaryRadialOmegaAmbient (p' + Q' (bridgeCentre false)) := by
    have z : bridgeCentre false = 0 := rfl
    refine congrArg articleAuxiliaryRadialOmegaProfile ?_
    rw [z, map_zero, map_zero, add_zero, add_zero, hp]
  rw [w] at k1
  have bd : |(cylinderEndpoint hS' r).1| ≤ S' := by
    rw [cylinderEndpoint_val]
    cases r <;> simp [endSign, abs_of_pos hS']
  obtain ⟨c1, c2⟩ := chartEntries_reflect (Z' := fun q => p' + Q' (Y' q)) (mir ((cylinderEndpoint hS' r).1, φ) bd)
  have a1 : values ((neckC2RadialTraceCLM hS'.le α (cylinderEndpoint hS' r) + E) (fullHeightTo rfl hS'.le hS'.le α U)).val.1 (φ : Circ) =
    values (neckC2RadialTraceCLM hS'.le α (cylinderEndpoint hS' r) (fullHeightTo rfl hS'.le hS'.le α U)).val.1 (φ : Circ) + values (E (fullHeightTo rfl hS'.le hS'.le α U)).val.1 (φ : Circ) := rfl
  have a2 : values ((neckC2RadialTraceCLM hS'.le α (cylinderEndpoint hS' r) + E') U).val.1 ((0 - φ : ℝ) : Circ) =
    values (neckC2RadialTraceCLM hS'.le α (cylinderEndpoint hS' r) U).val.1 ((0 - φ : ℝ) : Circ) + values (E' U).val.1 ((0 - φ : ℝ) : Circ) := rfl
  have a3 : values (neckC2RadialTraceCLM hS'.le α (cylinderEndpoint hS' r) (fullHeightTo rfl hS'.le hS'.le α U)).val.1 (φ : Circ) = values (neckC2RadialTraceCLM hS'.le α (cylinderEndpoint hS' r) U).val.1 ((0 - φ : ℝ) : Circ) := by
    rw [co]
    exact congrArg (fun q : CircleC1Jet α => values q.val.1 (φ : Circ)) (neckC2RadialTrace_neg hS'.le α (cylinderEndpoint hS' r) U)
  have f := fullEnd_algebra a1 k1 c1 c2 (heightJet_fullHeightTo rfl hS'.le hS'.le U 1 _) (heightJet_fullHeightTo rfl hS'.le hS'.le U 2 _) k2 a2 a3
  rw [co] at f
  exact f

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {πF : EF → EF} {πH : EH → EH} {ςF : ∀ i, Fin (T i).γ → Fin (T i).γ} {ςH : ∀ i, Fin (T i).β → Fin (T i).β}

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem centre_compatF (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH) (p : EF × Bool) : eF (endPerm πF p) = ⟨(eF p).1, ςF (eF p).1 (eF p).2⟩ := by
  have h := hr.compatF (eF p).1 (eF p).2
  have e : eF.symm ⟨(eF p).1, (eF p).2⟩ = p := eF.symm_apply_apply p
  rw [e] at h
  rw [← h, eF.apply_symm_apply]

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem centre_compatH (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH) (p : EH × Bool) : eH (endPerm πH p) = ⟨(eH p).1, ςH (eH p).1 (eH p).2⟩ := by
  have h := hr.compatH (eH p).1 (eH p).2
  have e : eH.symm ⟨(eH p).1, (eH p).2⟩ = p := eH.symm_apply_apply p
  rw [e] at h
  rw [← h, eH.apply_symm_apply]

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The corrections at the full holes are reflected.** -/
theorem holeF_mixedReflect {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {S : E3 ≃ₗᵢ[ℝ] E3} (inv : ∀ v, S (S v) = v) (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH)
    (mir : G.IsAxisMirror SF SH R S πF πH ςF ςH) (far : CutsApart T R) {x x' : BrokenHeights hF hH T hR α δ} (h : IsMixedReflectedHeight hr x x') {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y') (i : I) (j : Fin (T i).γ) :
    D.holeF i j (x'.2 i) = circleC1NegCLM α (D.holeF i (ςF i j) (x.2 i)) := by
  have per := ((SheetHeightData.mk (T i) R hR α δ).isHeight (x.2 i)).periodic
  have ht : ((T i).tF (ςF i j)).val = ((T i).tF j).val := congrArg Subtype.val ((hr.sheet i).height j)
  have tr := (hx.sheet i).traces
  have tr' := (hx'.sheet i).traces
  refine fullHole_reflect (S := S) ht (congrArg (filledDoublingScale (T i).d) ht) (hD.holeF i j) (hD.holeF i (ςF i j)) (fun φ => (mir.holeF i j φ).mono fun q hq => ?_) (fun φ => ?_) (fun φ => ⟨_, tr'.full_radial hR j φ⟩) fun φ => ⟨_, _, tr.full_radial hR (ςF i j) φ, tr.full_angular (ςF i j) φ⟩
  · rw [flp_eq] at hq
    rw [hq, inv]
  · have s1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, Real.exp ρ < 37 / 20 := nhdsWithin_le_nhds (Real.continuous_exp.continuousAt.eventually (gt_mem_nhds (by rw [Real.exp_zero]; norm_num)))
    filter_upwards [s1, self_mem_nhdsWithin] with ρ s1 (s2 : 0 < ρ)
    exact centreHeight_reflect per ((hr.sheet i).angleF j) ρ φ (h.sheet i _ (centrePoint_outside hR (far.apart i) j (far.full i j) (far.low i j) (x := (ρ, φ)) s2 s1))

/-- **The corrections at the half holes are reflected.** -/
theorem holeH_mixedReflect {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {S : E3 ≃ₗᵢ[ℝ] E3} (inv : ∀ v, S (S v) = v) (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH)
    (mir : G.IsAxisMirror SF SH R S πF πH ςF ςH) (far : CutsApart T R) {x x' : BrokenHeights hF hH T hR α δ} (h : IsMixedReflectedHeight hr x x') {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y') (v0 : y.2.2.1 = 0) (v0' : y'.2.2.1 = 0) (p : EH × Bool) :
    D.holeH (eH p).1 (eH p).2 (x'.2 (eH p).1) = halfC1NegCLM α (D.holeH (eH p).1 (ςH (eH p).1 (eH p).2) (x.2 (eH p).1)) := by
  have per := ((SheetHeightData.mk (T (eH p).1) R hR α δ).isHeight (x.2 (eH p).1)).periodic
  have ang := (hr.sheet (eH p).1).angleH (eH p).2
  refine hole_reflect (S := S) (hD.holeH (eH p).1 (eH p).2) (hD.holeH (eH p).1 (ςH (eH p).1 (eH p).2)) (fun φ hφ => (mir.holeH (eH p).1 (eH p).2 φ hφ).mono fun q hq => ?_) (fun φ hφ => ?_) (fun φ hφ => ?_) fun φ => ?_
  · rw [flp_eq] at hq
    rw [hq, inv]
  · have s1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, Real.exp ρ < 37 / 20 := nhdsWithin_le_nhds (Real.continuous_exp.continuousAt.eventually (gt_mem_nhds (by rw [Real.exp_zero]; norm_num)))
    filter_upwards [s1, self_mem_nhdsWithin] with ρ s1 (s2 : 0 < ρ)
    have o := cutPoint_outside hR (far.half (eH p).1) (far.apart (eH p).1) (eH p).2 (x := (ρ, φ)) s2 s1 hφ
    have k := chartHeight_reflect per ang (ρ, φ) (h.sheet (eH p).1 _ o.2)
    have e : sheetReflect 0 ((ρ, φ) : Pl) = (ρ, -φ) := Prod.ext rfl (zero_sub _)
    rw [e] at k
    exact k
  · have k1 := value_cut hx' v0' p ⟨φ, hφ⟩
    have k2 := value_cut_at hx v0 (endPerm πH p) _ (centre_compatH hr p) (halfAngleNeg ⟨φ, hφ⟩)
    refine k1.trans (Eq.trans ?_ k2.symm)
    have e1 := congrArg (fun U : neckAngularInvariantJetSubmodule (neckDN_pos (hH p.1)).le α => heightJet (neckDN_pos (hH p.1)).le U.val 0 ((cylinderEndpoint (neckDN_pos (hH p.1)) p.2).1, φ)) (h.half p.1)
    exact congrArg (endSign p.2 * ·) (e1.trans (end_value (hr.lengthH p.1) (neckDN_pos (hH (πH p.1))) (neckDN_pos (hH p.1)) (x.1.2.2.1 (πH p.1)) p.2 ⟨φ, hφ⟩))
  · have tr := (hx.sheet (eH p).1).traces
    exact ⟨_, _, tr.chart_radial hR (ςH (eH p).1 (eH p).2) φ, tr.chart_angular (ςH (eH p).1 (eH p).2) φ⟩

/-- **The corrections of the jumps are reflected**, with full necks. -/
theorem jump_mixedReflect {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {S : E3 ≃ₗᵢ[ℝ] E3} (inv : ∀ v, S (S v) = v) (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH)
    (mir : G.IsAxisMirror SF SH R S πF πH ςF ςH) (cen : ∀ e, ‖G.pF (πF e)‖ = ‖G.pF e‖) (far : CutsApart T R) {x x' : BrokenHeights hF hH T hR α δ} (h : IsMixedReflectedHeight hr x x') {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH}
    (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y) (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y') (v0 : y.2.2.1 = 0) (v0' : y'.2.2.1 = 0) : D.jump eF eH x' = mixReflectT α (endPerm πF) (endPerm πH) (D.jump eF eH x) := by
  have turn {a b : E3} (k : a = S b) : b = S a := by rw [k, inv]
  funext j
  match j with
  | .inl p =>
    have a1 := (congrArg (D.endF p.1 p.2) (h.full p.1)).trans (FullEndReads.reflect (hr.lengthF p.1) (neckDN_pos (hF (πF p.1))) (neckDN_pos (hF p.1)) (mir.waistF p.1) (cen p.1)
      (fun q hq => (mir.full p.1 q hq).mono fun w hw => by rw [flp_eq] at hw; exact turn hw) (hD.endF p.1 p.2) (hD.endF (πF p.1) p.2) (x.1.1 (πF p.1)))
    have a2 := holeF_mixedReflect hD inv hr mir far h hx hx' (eF p).1 (eF p).2
    have a3 := congrArg (fun s : Σ i, Fin (T i).γ => D.holeF s.1 s.2 (x.2 s.1)) (centre_compatF hr p)
    have a4 := (map_sub (circleC1NegCLM α) (D.endF (πF p.1) p.2 (x.1.1 (πF p.1))) (D.holeF (eF (endPerm πF p)).1 (eF (endPerm πF p)).2 (x.2 (eF (endPerm πF p)).1))).symm
    exact (congrArg₂ (fun a b : CircleC1Jet α => a - b) a1 (a2.trans (congrArg (circleC1NegCLM α) a3.symm))).trans a4
  | .inr p =>
    have a1 := (congrArg (D.endH p.1 p.2) (h.half p.1)).trans (EndReads.reflect (hr.lengthH p.1) (neckDN_pos (hH (πH p.1))) (neckDN_pos (hH p.1)) (mir.waistH p.1)
      (fun q hq hq2 => (mir.half p.1 q hq hq2).mono fun w hw => by rw [flp_eq] at hw; exact turn hw) (hD.endH p.1 p.2) (hD.endH (πH p.1) p.2) (x.1.2.2.1 (πH p.1)))
    have a2 := holeH_mixedReflect hD inv hr mir far h hx hx' v0 v0' p
    have a3 := congrArg (fun s : Σ i, Fin (T i).β => D.holeH s.1 s.2 (x.2 s.1)) (centre_compatH hr p)
    have a4 := (map_sub (halfC1NegCLM α) (D.endH (πH p.1) p.2 (x.1.2.2.1 (πH p.1))) (D.holeH (eH (endPerm πH p)).1 (eH (endPerm πH p)).2 (x.2 (eH (endPerm πH p)).1))).symm
    exact (congrArg₂ (fun a b : HalfNeumannC1Jet α => a - b) a1 (a2.trans (congrArg (halfC1NegCLM α) a3.symm))).trans a4

/-- **A height without jumps is reflected to a height without jumps**, with full necks. -/
theorem gluedImage_mixedReflect {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {S : E3 ≃ₗᵢ[ℝ] E3} (inv : ∀ v, S (S v) = v) (hr : IsMixedBrokenReflection SF SH T eF eH πF πH (fun _ => 0) ςF ςH)
    (hρ : ∀ i p, 𝔯 i (cylReflect 0 p) = 𝔯 i p) (mir : G.IsAxisMirror SF SH R S πF πH ςF ςH) (cen : ∀ e, ‖G.pF (πF e)‖ = ‖G.pF e‖) (far : CutsApart T R) {x x' : BrokenHeights hF hH T hR α δ} (h : IsMixedReflectedHeight hr x x')
    (comm : ∀ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y → IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataMixReflect hr hρ y))
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hy : D.IsGluedImage eF eH χ hα1 x y) (j0 : y.2.2 = 0) : ∃ y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x' y' ∧ y'.2.2 = 0 := by
  have hy1 : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x (y - D.fn eF eH x) := hy
  have hy2 := comm _ hy1
  have v0 : (y - D.fn eF eH x).2.2.1 = 0 := (sub_zero y.2.2.1).trans (congrArg Prod.fst j0)
  have t0 : (y - D.fn eF eH x).2.2.2 = -D.jump eF eH x := (congrArg (fun q : ∀ j, MixT (EF × Bool) (EH × Bool) α j => q - D.jump eF eH x) (congrArg Prod.snd j0)).trans (zero_sub _)
  have v1 : (dataMixReflect hr hρ (y - D.fn eF eH x)).2.2.1 = 0 := (congrArg (mixReflectVCLM α (endPerm πF) (endPerm πH)) v0).trans (map_zero _)
  have t1 : (dataMixReflect hr hρ (y - D.fn eF eH x)).2.2.2 = -mixReflectT α (endPerm πF) (endPerm πH) (D.jump eF eH x) := by
    refine (congrArg (mixReflectTCLM α (endPerm πF) (endPerm πH)) t0).trans ?_
    rw [map_neg, mixReflectTCLM_apply]
  have jr := jump_mixedReflect hD inv hr mir cen far h hy1 hy2 v0 v1
  refine ⟨dataMixReflect hr hρ (y - D.fn eF eH x) + D.fn eF eH x', ?_, Prod.ext ?_ ?_⟩
  · have e : dataMixReflect hr hρ (y - D.fn eF eH x) + D.fn eF eH x' - D.fn eF eH x' = dataMixReflect hr hρ (y - D.fn eF eH x) := add_sub_cancel_right _ _
    unfold PieceDifferences.IsGluedImage
    rw [e]
    exact hy2
  · exact (add_zero (dataMixReflect hr hρ (y - D.fn eF eH x)).2.2.1).trans v1
  · exact (congrArg₂ (fun a b : ∀ j, MixT (EF × Bool) (EH × Bool) α j => a + b) t1 jr).trans (neg_add_cancel _)


end Steklov.Realization.Nonlinear
