module

public import SteklovLean.Realization.Assembly.FarPoint
public import SteklovLean.Realization.Assembly.StackingCuts
public import SteklovLean.Realization.Assembly.StackingEnds

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! **The pieces of a stacking form the surface.** `stacking_piecesOn`: for small `τ` the charts of the necks and sheets satisfy all conditions `PiecesOn`, for the surface of every member of the family and all collar charts with the constants `CZ`, `C₁`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Nonlinear
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets Steklov.Realization.Analytic.Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_002072dd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
private abbrev Plane := ℝ × ℝ
private abbrev E3 := ExteriorAmbient


/-- The half necks have their edges on the unit sphere. -/
theorem stackingHalfNeck_rim (τ : ℝ) (χ ψ : ℝ → ℝ) (S a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → Plane → ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) {x : Plane} (hx : |x.2| = Real.pi / 2) : ‖0 + L (stackingHalfNeck τ χ ψ S a c B v outer x)‖ = 1 := by
  rw [zero_add, LinearIsometryEquiv.norm_map]
  unfold stackingHalfNeck
  exact neckPiece_rim _ _ _ _ _ _ _ _ hx

/-- The marks of a sheet are separated. -/
theorem stacking_marksApart {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {y : StackingNormalizedHeightInput n m} {d τ : ℝ} (sep : stackingPhaseMetricSeparated n m v y.2.1 d) (h : 12 * Real.sqrt τ ≤ d) (i : Fin (m + 2)) :
    MarksApart τ (markAngle (ell := m + 2) (k := i.val + 1) (stackingPhysicalAngle n m v y)) := by
  refine marksApart_of_dist (d := d) (θ := fun j : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) => stackingPhysicalAngle n m v y j.1.val.val j.2) ?_ h
  rintro ⟨⟨⟨i', hi⟩, i0, ik⟩, j⟩ ⟨⟨⟨r, hr'⟩, r0, rk⟩, l⟩ ne
  change i' = i.val + 1 - 1 ∨ i' = i.val + 1 at ik
  change r = i.val + 1 - 1 ∨ r = i.val + 1 at rk
  have near : r = i' ∨ r + 1 = i' ∨ r = i' + 1 := by omega
  refine marks_apart sep ⟨i0, hi⟩ ⟨r0, hr'⟩ near j l fun e => ne ?_
  obtain ⟨h1, h2⟩ := Sigma.mk.inj e
  subst h1
  rw [eq_of_heq h2]

/-- **The pieces of the stackings of the family.** -/
theorem stacking_piecesOn (gamma B m : ℕ) (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {W : Plane → Plane} {δ₀ : ℝ} (hW : marksInverse W δ₀) {q Ch d A A₁ r₀ δ K : ℝ} (hq : 0 < q) (hq1 : q < 1) (hCh : 0 < Ch) (hd : 0 < d)
    (hA : 0 < A) (hr₀ : 0 < r₀) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) (CZ C₁ : ℝ) (hCZ : 0 ≤ CZ) (hC₁ : 0 ≤ C₁) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y V O sc R, y.1 = 1 / |Real.log τ| → stackCase gamma B m v χ.χ W q Ch d A A₁ r₀ α δ K τ y V O sc R →
      let n := stackingPhaseCountExcess gamma B
      let h := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ := fun i j => stackGap W (m + 2) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h i j
      (∀ e : StackBridge n m, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) →
      ∀ Z : StackBridge n m × Bool → ℂ → ExteriorAmbient, IsStackingChartFamily v y q τ CZ V gap O Z →
        (∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v y (x.1.1.val + 1) x.1.2).toReal
            (stackingSheetField (m + 2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v q τ y) h ((endSheet x).val + 1)) (Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (Z x)) →
        ∀ κ₀ g₀,
        let T : Fin (m + 2) → ReferenceSheet := fun i => (stackingSheets hα hα1 hδ' hδ1' v y τ i).toSheet (κ₀ i) (g₀ i)
        (∀ i j, sheetHole (stackingRadius |Real.log τ|) (T i).tF j < κ₀ i j) →
        PiecesOn (T := T) (stackingCharts hα hα1 hδ' hδ1' v y q τ χ.χ ψ V gap O Z κ₀ g₀) (fun e => e.elim) (fun e => stackingCutLength |Real.log τ| (bridgeWeight v q τ y e)) (stackingRadius |Real.log τ|) (noFullEnds _) (stackEnds n m) (caseSurface gamma B m v χ.χ W q τ y V O) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨e₀, R₀, he₀, hR₀, build⟩ := exists_piecesOn_far
  obtain ⟨m₀, hm₀, cuts⟩ := stacking_cutsControlled gamma B m χ hψ h0 h1 hM hα hα1 hW (q := q) (Ch := Ch) (d := d) (A := A) (A₁ := A₁) (r₀ := r₀) (δ := δ) (K := K) hq hq1 hCh hd hA hr₀ hδ' hδ1' CZ C₁ hCZ hC₁
  obtain ⟨m₁, hm₁, edge⟩ := stacking_edgeCharts (stackingPhaseCountExcess gamma B) m χ hψ h0 h1 hM hα hα1 hδ' hδ1' hq hq1 hCh hd (A := A) (A₁ := A₁) (CZ := CZ) (C₁ := C₁) hA hr₀ hW
  obtain ⟨ζ, hζ, hζ1, rim⟩ := stacking_sheet_rim (stackingPhaseCountExcess gamma B) m (C := Ch) hd hq hq1.le
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [cuts e₀ R₀ he₀ hR₀, edge, rim, stack_sheet_setting (stackingPhaseCountExcess gamma B) m hq hq1.le hCh hd hA hζ, hrt.eventually_lt_const (show 0 < min (1 / 400) (d / 12) by positivity),
    SteklovLean.Realization.Flux.stacking_smooth_all gamma B m v χ.smooth χ.even χ.tsupport_subset χ.nonneg hm W A₁ δ K hq hq1.le hCh hd hA hr₀ hα hα1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ cuts edge rim sets hρ smooth (ht : 0 < τ) (ht1 : τ < 1) y V O sc R hy1 hcase n h gap hH Z zc zp κ₀ g₀ T hκ
  obtain ⟨r1, r2⟩ := lt_min_iff.mp hρ
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ext : ∀ Y ∈ caseSurface gamma B m v χ.χ W q τ y V O, 1 ≤ ‖Y‖ := fun Y hY => hcase.2.2.2.1.2.2.2.1 hY
  have cut := (cuts v y V O sc R hy1 hcase hH ext Z zc zp κ₀ g₀ hκ).placed
  have sm3 := smooth y V O sc R hcase
  obtain ⟨⟨hY, sep, data⟩, VV, TT, PP, -, -⟩ := hcase
  have ed := edge v y hy1 hY sep data hH V O VV TT ext Z zc zp κ₀ g₀
  have hRe : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  have hR : 0 < stackingRadius |Real.log τ| := by rw [hRe]; positivity
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s h
  have set := sets v y hY sep data (stackBridge n m v q τ y W χ.χ V O) (fun i hi j => (VV i hi j).1) (fun i hi j => (VV i hi j).2.1) fun i hi j => (TT i hi j).2
  have mem (i : Fin (m + 2)) : i.val + 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have apart := stacking_marksApart (τ := τ) sep (by linarith)
  have en (i : Fin (m + 2)) (k : Fin (stackHoles n m i)) : endSheet (holeEnd n m i k) = i := endSheet_stackEnds_symm (n := n) (m := m) ⟨i, k⟩
  let Zi (i : Fin (m + 2)) : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient := fun k => Z (holeEnd n m i ((holeMark n m i).symm k))
  have pc (i : Fin (m + 2)) (k) : CollarPiece (1 / 20) C₁ τ (markAngle (ell := m + 2) (k := i.val + 1) a k) (u (i.val + 1)) (Zi i k) := by
    obtain ⟨k, rfl⟩ := (holeMark n m i).surjective k
    have p := (zp (holeEnd n m i k)).1
    rw [en i k] at p
    simp only [Zi, Equiv.symm_apply_apply]
    exact p
  have far (i : Fin (m + 2)) (L : ℝ) : ∃ B : ℝ, ∀ x : Plane, B ≤ x.1 → stackChart τ (markAngle (ell := m + 2) (k := i.val + 1) a) (u (i.val + 1)) (Zi i) x = outerSheet (4 / 5) (u (i.val + 1)) (StackOuter.cylinderPoint T₀ x) ∧ L ≤ ‖stackChart τ (markAngle (ell := m + 2) (k := i.val + 1) a) (u (i.val + 1)) (Zi i) x‖ :=
    gluedChart_far (R := 5 / 2 * Real.sqrt τ) (t := fun _ => T₀) (l := fun _ => 4 / 5) (O := fun x => outerSheet (4 / 5) (u (i.val + 1)) (StackOuter.cylinderPoint T₀ x)) (Z := Zi i) (fun _ => by norm_num)
      (endSheet_far (by norm_num) (by norm_num) (SteklovLean.Realization.Flux.EndDecay.stack_endSheet (set _ (mem i)) hζ1 hs r1.le)) L
  refine build Empty (StackBridge n m) (Fin (m + 2)) T _ _ _ (stackingRadius |Real.log τ|) m₁ _ _ _ hm₁ hR cut ed ?_ ?_ ext ?_ ?_ ?_ ?_ ?_
  · exact fun e => e.elim
  · exact fun i x z => stackChart_periodic (τ := τ) (v := markAngle (ell := m + 2) (k := i.val + 1) a) (u := u (i.val + 1)) (Z := Zi i) x z
  · intro Y hY'
    obtain ⟨Φ, D, x, k1, k2, -⟩ := sm3 Y hY'
    exact ⟨Φ, D, x, k1, k2⟩
  · exact fun e x _ hx => stackingHalfNeck_rim τ χ.χ ψ _ _ _ _ _ _ _ hx
  · intro i x hx hx1
    have hx1' : x.1 = T₀ := hx1.trans filledDoublingA_stacking
    refine stackChart_rim ht (apart i) (pc i) hx1' (fun k => rim v y hY sep data _ _ (set _ (mem i)) x hx1' k) fun k => ?_
    obtain ⟨k, rfl⟩ := (holeMark n m i).surjective k
    have f := hx.2 (.inr k)
    change stackingRadius |Real.log τ| / filledDoublingScale (-(7 / 25)) (filledDoublingA (-(7 / 25))) ≤ holeDist (filledDoublingA (-(7 / 25))) (stackAngles v y.2.1 i k) x at f
    rw [filledDoublingScale_stacking, filledDoublingA_stacking, annulusRadius_side, hRe, stackAngles_holeMark, div_le_iff₀ (by norm_num)] at f
    rw [norm_markCoord]
    linarith
  · intro L
    choose b hb using fun i => far i L
    obtain ⟨B', hB⟩ := (finite_range b).bddAbove
    exact ⟨B', fun i x _ hx => (hb i x ((hB ⟨i, rfl⟩).trans hx)).2⟩
  · choose b hb using fun i => far i 0
    obtain ⟨B₁, hB⟩ := (finite_range b).bddAbove
    obtain ⟨B₂, inj⟩ := stack_sheets_apart hs set
    refine ⟨max B₁ B₂, fun i i' x x' hx hx' e => inj i i' x x' ((le_max_right _ _).trans hx) ((le_max_right _ _).trans hx') ?_⟩
    exact (hb i x ((hB ⟨i, rfl⟩).trans ((le_max_left _ _).trans hx))).1.symm.trans (Eq.trans e (hb i' x' ((hB ⟨i', rfl⟩).trans ((le_max_left _ _).trans hx'))).1)


end SteklovLean.Realization.Assembly
