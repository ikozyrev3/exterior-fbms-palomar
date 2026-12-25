module

public import SteklovLean.Realization.Analytic.CutScaleJet
public import SteklovLean.Realization.Analytic.SheetRadialTrace
public import SteklovLean.Realization.Analytic.SheetWithHoles

@[expose] public section

/-! **lem:sheet with the derivative trace of the article**, `𝒩 = -R ∂_r`, and with the trace spaces of the article: at a half cut the
derivative traces satisfy `f'(±π/2) = 0`. `SheetLemma` is the same conclusion for the conormal derivative of the induced metric, whose
traces at the half cuts do not satisfy this condition. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_647e6dc2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section defs
variable {κF κH : Type} {α : ℝ≥0}

/-- The derivative trace space `T¹`: no condition at a full cut, `f'(±π/2) = 0` at a half cut. -/
def MixNeumann : ∀ j : κF ⊕ κH, MixW κF κH α j → Prop
  | .inl _ => fun _ => True
  | .inr _ => fun W => (show HalfIntervalC1Jet α from W) ∈ halfNeumannC1Submodule α

theorem MixNeumann.sub {j : κF ⊕ κH} {V W : MixW κF κH α j} (hV : MixNeumann j V) (hW : MixNeumann j W) : MixNeumann j (V - W) := by
  match j with
  | .inl _ => trivial
  | .inr _ => exact (halfNeumannC1Submodule α).sub_mem hV hW

theorem mixNeumann_principal (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (c : ℝ) : ∀ (j : κF ⊕ κH) (f : MixX κF κH α j),
    MixNeumann j (c • mixOne j + mixP hα hα1 j f)
  | .inl _ => fun _ => trivial
  | .inr _ => fun f => by
    refine (halfNeumannC1Submodule α).add_mem ((halfNeumannC1Submodule α).smul_mem c ?_) ?_
    · exact (mem_halfNeumannC1Submodule_iff α _).mpr fun _ => rfl
    · have h := halfCircleC1Restriction_extension hα hα1.le (halfMeanZeroAbsDerivativeCLM hα hα1 f).val
      exact (congrArg (· ∈ halfNeumannC1Submodule α) h).mpr (halfMeanZeroAbsDerivativeCLM hα hα1 f).val.property
end defs

section parts
variable {γ β : ℕ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (δ : ℝ) {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (R : ℝ)
  (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ)

/-- Homogeneous part: every value trace `Y` is attained by a homogeneous field with
`-R ∂_r u = -𝒢⁻¹(means of Y) + |∂_φ|(zero-mean part) + N`, `N` in the trace space, `‖N‖ ≤ ε ‖Y‖`, height norm at most `H ‖Y‖`; it is the
only bounded homogeneous field with these values that is `C¹` up to the cuts. -/
def SheetRadialHomogeneousPart (κ : Fin γ ⊕ Fin β → ℝ) (Ginv : (Fin γ ⊕ Fin β → ℝ) → Fin γ ⊕ Fin β → ℝ) (ε H : ℝ) : Prop :=
  ∀ Y : ∀ j, MixV (Fin γ) (Fin β) α j, ∃ (u : ℝ × ℝ → ℝ) (N : ∀ j, MixW (Fin γ) (Fin β) α j),
    IsPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) u (fun _ => 0) ∧
    (∀ j x, u (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j)
      (mixArg j x) R) = mixV α j (Y j) x) ∧
    (∀ j x, RayDifferentiable d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u) ∧
    (∀ j x, rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u =
      -(Ginv (fun j => mixMean α j (Y j)) j) + mixW α j (mixP hα hα1 j (mixPr hα1.le j (Y j))) x + mixW α j (N j) x) ∧
    (∀ j, MixNeumann j (N j)) ∧ ‖N‖ ≤ ε * ‖Y‖ ∧
    (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (sheetTau tF j) (mixAngle θF θH j) σ (sheetHole R tF j) u) ∧
    SheetHeightBound α δ (filledDoublingA d) (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (filledDoublingT d + 12) u (H * ‖Y‖) ∧
    ∀ v : ℝ × ℝ → ℝ, IsBoundedPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) v →
      (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (sheetTau tF j) (mixAngle θF θH j) σ (sheetHole R tF j) v) →
      (∀ j x, v (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j)) (sheetTau tF j, mixAngle θF θH j)
        (mixArg j x) R) = mixV α j (Y j) x) →
      ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) → v p = u p

/-- The traces of a particular solution: values and `-R ∂_r` in the trace spaces, of norm at most `M`. -/
def MixRadialTraces (j : Fin γ ⊕ Fin β) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  (∃ F : MixV (Fin γ) (Fin β) α j, ‖F‖ ≤ M ∧ ∀ x, u (filledPhysicalRadialCurve (filledDoublingScale d (sheetTau tF j))
    (sheetTau tF j, mixAngle θF θH j) (mixArg j x) R) = mixV α j F x) ∧
  ∃ N : MixW (Fin γ) (Fin β) α j, MixNeumann j N ∧ ‖N‖ ≤ M ∧
    ∀ x, rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u = mixW α j N x

/-- Inhomogeneous part, as in `SheetParticularPart`. -/
def SheetRadialParticularPart (κ : Fin γ ⊕ Fin β → ℝ) (C Λ0 c0 Kmax H : ℝ) : Prop :=
  ∀ {r1 K M : ℝ}, r1 ≤ 1 → 1 ≤ K → K ≤ Kmax → 0 ≤ M → ∀ 𝔯 q : FilledCylinder (filledDoublingA d) → ℝ,
    IsPregluingSheetScale d (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) (filledDoublingT d + 12) C K r1 Λ0 𝔯 →
    IsMixNormalizedSource α δ (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) c0 M (fun p => 𝔯 p / filledDoublingScale d p.1.val) q →
    ∃ u : ℝ × ℝ → ℝ,
      IsPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) u
        (fun y => q (sheetJetPoint (filledDoublingA d) y) / (𝔯 (sheetJetPoint (filledDoublingA d) y) /
          filledDoublingScale d (sheetJetPoint (filledDoublingA d) y).1.val) ^ 2) ∧
      (∀ p : ℝ × ℝ, filledDoublingA d < p.1 → (∀ j, sheetHole R tF j < holeDist (sheetTau tF j) (mixAngle θF θH j) p) →
        𝔯 (sheetJetPoint (filledDoublingA d) p) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0.le hd u p =
          q (sheetJetPoint (filledDoublingA d) p)) ∧
      (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (sheetTau tF j) (mixAngle θF θH j) σ (sheetHole R tF j) u) ∧
      (∀ j x, RayDifferentiable d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u) ∧
      (∀ j, MixRadialTraces (α := α) R tF θF θH j u (H * M)) ∧
      SheetHeightBound α δ (filledDoublingA d) (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (filledDoublingT d + 12) u (H * M)

/-- **The conclusion of lem:sheet**, with `𝒩 = -R ∂_r` and the trace spaces of the article. -/
def SheetLemmaRadial (𝒢 : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ) (C K1 Λ0 c0 : ℝ) (N0 : ℕ) (B : ℝ) (n : ℕ) : Prop :=
  ∃ (G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)) (κ : Fin γ ⊕ Fin β → ℝ),
    (∀ b, G b = 𝒢.mulVec b) ∧ (∀ m, ‖G.symm m‖ ≤ B * ‖m‖) ∧ (∀ b, ‖G b‖ ≤ B * (1 + |Real.log R|) ^ n * ‖b‖) ∧
    SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (B * (1 + |Real.log R|) ^ n) ∧
    SheetRadialHomogeneousPart hα hα1 δ hd0 hd R tF θF θH κ G.symm (B * (R * (1 + |Real.log R|) ^ n)) (B * (1 + |Real.log R|) ^ n) ∧
    SheetRadialParticularPart (α := α) δ hd0 hd R tF θF θH κ C Λ0 c0 (K1 * (1 + |Real.log R|) ^ N0) (B * (1 + |Real.log R|) ^ n)

variable {hα hα1 δ hd0 hd R tF θF θH}

/-- The jet of the conormal trace, multiplied by the factor: it reads `-R ∂_r u` and lies in the trace space. -/
theorem exists_radial_trace {κ : Fin γ ⊕ Fin β → ℝ} {K M : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (h1 : (α : ℝ) < 1) {u g : ℝ × ℝ → ℝ}
    (hr : SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ K)
    (hu : IsPuncturedField hd0.le hd (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) u g)
    (hH : SheetHeightBound α δ (filledDoublingA d) (sheetTau tF) (mixAngle θF θH) (sheetHole R tF) κ (filledDoublingT d + 12) u M)
    (j : Fin γ ⊕ Fin β) (W : MixW (Fin γ) (Fin β) α j)
    (hW : ∀ x, rayConormal d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u = mixW α j W x) :
    ∃ W' : MixW (Fin γ) (Fin β) α j, MixNeumann j W' ∧ ‖W' - W‖ ≤ 72 * Real.exp 2 * R * ‖W‖ ∧
      ∀ x, rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u = mixW α j W' x := by
  have ht : filledDoublingA d ≤ sheetTau tF j := by
    match j with
    | .inl j => exact (tF j).property
    | .inr j => exact le_rfl
  obtain ⟨W', h2, h3⟩ := exists_cutScale_mul (κF := Fin γ) (κH := Fin β) h1.le hd0.le hd ht hR.le hR1 j W
  have h4 : ∀ x, rayRadial d (sheetTau tF j) (mixAngle θF θH j) R (mixArg j x) u = mixW α j W' x := fun x =>
    ((rayRadial_eq_factor hd0.le hd _ _ R _ u).trans (congrArg _ (hW x))).trans (h2 x).symm
  refine ⟨W', ?_, h3, h4⟩
  match j with
  | .inl _ => trivial
  | .inr j =>
    exact half_radial_trace_mem_neumann (τ := sheetTau tF) (c := mixAngle θF θH) (Sh := sheetHole R tF) (κ := κ)
      (filledDoublingScale_pos_all hd0.le hd _) hR hu.regular hu.neumann hr.above hr.le_one hr.disjoint (.inr j) rfl rfl (hH.1 (.inr j)) W' h4

set_option maxHeartbeats 1600000 in
/-- The two derivative traces differ by `O(R)`: the lemma for the conormal derivative gives the lemma for `-R ∂_r`. -/
theorem SheetLemma.radial {𝒢 : Matrix (Fin γ ⊕ Fin β) (Fin γ ⊕ Fin β) ℝ} {C K1 Λ0 c0 B : ℝ} {N0 n : ℕ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hB : 0 ≤ B) (h : SheetLemma hα hα1 δ hd0 hd R tF θF θH 𝒢 C K1 Λ0 c0 N0 B n) :
    SheetLemmaRadial hα hα1 δ hd0 hd R tF θF θH 𝒢 C K1 Λ0 c0 N0 (B + 72 * Real.exp 2 * (2 * B + 2 * mixPConstant hα hα1)) n := by
  obtain ⟨G, κ, hG, hGi, hGf, hr, hh, hp⟩ := h
  set Y0 := (1 + |Real.log R|) ^ n with hY0
  have hY1 : 1 ≤ Y0 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hY00 : 0 ≤ Y0 := zero_le_one.trans hY1
  set E := 72 * Real.exp 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hP0 := mixPConstant_nonneg hα hα1
  set Cp := mixPConstant hα hα1
  have hBB : B ≤ B + E * (2 * B + 2 * Cp) := le_add_of_nonneg_right (by positivity)
  have hBY : B * Y0 ≤ (B + E * (2 * B + 2 * Cp)) * Y0 := mul_le_mul_of_nonneg_right hBB hY00
  refine ⟨G, κ, hG, fun m => (hGi m).trans (mul_le_mul_of_nonneg_right hBB (norm_nonneg m)),
    fun b => (hGf b).trans (mul_le_mul_of_nonneg_right hBY (norm_nonneg b)),
    ⟨hr.above, hr.le_one, hr.disjoint, fun j => (hr.inv_le j).trans hBY⟩, fun Y => ?_, ?_⟩
  · obtain ⟨u, N, hs, hH, huniq⟩ := hh Y
    set m : Fin γ ⊕ Fin β → ℝ := fun j => mixMean α j (Y j) with hm
    have hY := norm_nonneg Y
    have hmn : ‖m‖ ≤ ‖Y‖ := (pi_norm_le_iff_of_nonneg hY).mpr fun j =>
      (((mixMean α j).le_opNorm (Y j)).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_mixMean_le j))).trans (norm_le_pi_norm Y j)
    let P : ∀ j, MixW (Fin γ) (Fin β) α j := fun j => (-(G.symm m j)) • mixOne j + mixP hα hα1 j (mixPr hα1.le j (Y j))
    have hPr (j) (x) : mixW α j (P j) x = -(G.symm m j) + mixW α j (mixP hα hα1 j (mixPr hα1.le j (Y j))) x := by
      simp only [P, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixOne_value, mul_one]
    have hPn (j) : ‖P j‖ ≤ (B + 2 * Cp) * ‖Y‖ := by
      have p1 : ‖(-(G.symm m j)) • (mixOne j : MixW (Fin γ) (Fin β) α j)‖ ≤ B * ‖Y‖ := by
        rw [norm_smul, norm_neg]
        exact ((mul_le_of_le_one_right (norm_nonneg _) (norm_mixOne_le j)).trans (norm_le_pi_norm (G.symm m) j)).trans
          ((hGi m).trans (mul_le_mul_of_nonneg_left hmn hB))
      have p2 : ‖mixPr hα1.le j (Y j)‖ ≤ 2 * ‖Y‖ := ((mixPr hα1.le j).le_opNorm (Y j)).trans
        (mul_le_mul (norm_mixPr_le hα1.le j) (norm_le_pi_norm Y j) (norm_nonneg _) zero_le_two)
      have p3 : ‖mixP hα hα1 j (mixPr hα1.le j (Y j))‖ ≤ Cp * (2 * ‖Y‖) := ((mixP hα hα1 j).le_opNorm _).trans
        (mul_le_mul (norm_mixP_le hα hα1 j) p2 (norm_nonneg _) hP0)
      exact (norm_add_le _ _).trans (by linarith)
    have hNn (j) : ‖N j‖ ≤ B * (R * Y0) * ‖Y‖ := (norm_le_pi_norm N j).trans hs.bound
    have key (j) := exists_radial_trace (δ := δ) (hd0 := hd0) hR hR1 hα1 hr hs.field hH j (P j + N j) (fun x => (hs.normal j x).trans (by
      rw [map_add, Pi.add_apply, hPr]))
    choose W' h1 h2 h3 using key
    refine ⟨u, fun j => W' j - P j, hs.field, hs.values, hs.differentiable, fun j x => ?_, fun j => ?_, ?_, hs.traces,
      hH.mono (mul_le_mul_of_nonneg_right hBY hY), huniq⟩
    · rw [h3 j x, ← hPr j x, map_sub, Pi.sub_apply]
      ring
    · exact (h1 j).sub (mixNeumann_principal hα hα1 _ j _)
    · have hRY : 0 ≤ R * Y0 := by positivity
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      have e : W' j - P j = (W' j - (P j + N j)) + N j := by abel
      have hb : E * R * ‖P j + N j‖ ≤ E * (R * Y0) * ((2 * B + 2 * Cp) * ‖Y‖) := by
        have b1 : ‖P j + N j‖ ≤ Y0 * ((2 * B + 2 * Cp) * ‖Y‖) := by
          refine (norm_add_le _ _).trans ?_
          have c1 : (B + 2 * Cp) * ‖Y‖ ≤ Y0 * ((B + 2 * Cp) * ‖Y‖) := le_mul_of_one_le_left (by positivity) hY1
          have c2 : B * (R * Y0) * ‖Y‖ ≤ Y0 * (B * ‖Y‖) := by
            have c3 : R * (Y0 * (B * ‖Y‖)) ≤ 1 * (Y0 * (B * ‖Y‖)) := mul_le_mul_of_nonneg_right hR1 (by positivity)
            linarith
          linarith [hPn j, hNn j]
        calc _ ≤ E * R * (Y0 * ((2 * B + 2 * Cp) * ‖Y‖)) := mul_le_mul_of_nonneg_left b1 (by positivity)
          _ = _ := by ring
      change ‖W' j - P j‖ ≤ _
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have := h2 j
      have := hNn j
      linarith
  · intro r1 K M hr1 hK hKK hM 𝔯 q hrs hq
    obtain ⟨u, h1, h2, h3, h4, h5, h6⟩ := hp hr1 hK hKK hM 𝔯 q hrs hq
    have hmono : B * Y0 * M ≤ (B + E * (2 * B + 2 * Cp)) * Y0 * M := mul_le_mul_of_nonneg_right hBY hM
    refine ⟨u, h1, h2, h3, h4, fun j => ?_, h6.mono hmono⟩
    obtain ⟨⟨F, hF, hFv⟩, W, hW, hWv⟩ := h5 j
    obtain ⟨W', k1, k2, k3⟩ := exists_radial_trace (δ := δ) (hd0 := hd0) hR hR1 hα1 hr h1 h6 j W (fun x => (hWv x).trans (zero_add _))
    refine ⟨⟨F, hF.trans hmono, fun x => (hFv x).trans (zero_add _)⟩, W', k1, ?_, k3⟩
    have e : W' = (W' - W) + W := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have b0 : 0 ≤ B * Y0 * M := by positivity
    have b1 : E * R * ‖W‖ ≤ E * (B * Y0 * M) := by
      have c1 : E * R ≤ E := mul_le_of_le_one_right hE0 hR1
      exact mul_le_mul c1 hW (norm_nonneg _) hE0
    have b2 : 0 ≤ E * Cp * Y0 * M := by positivity
    have b3 : 0 ≤ E * (B * Y0 * M) := by positivity
    linarith
end parts

/-- **lem:sheet for the doubling with `γ ≥ 1` full and `β ≥ 1` half holes**, with `𝒩 = -R ∂_r`. The theorem assumes the doubling data of the modules `Interface.ExactDoubling*`; they are constructed for the balanced data in `Analytic.DoublingInstance` and, for genus zero, in `Analytic.GenusZeroInstance`. -/
theorem doubling_sheet_lemma_radial {γ β : ℕ} (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (P : ExactDoublingFullPoleFieldFamily γ)
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : P.centres.coupling = doublingModelGamma γ β) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      0 < articleDoublingCutRadius P.centres d ∧ articleDoublingCutRadius P.centres d < 1 ∧
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = articleDoublingFullCentreHeight P.centres d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = P.angles.angle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        SheetLemmaRadial hα hα1 δ (FilledPole.of_pos hd0) hd (articleDoublingCutRadius P.centres d) tF θF θH
          (articleDoublingGreenMatrix P.centres (articleDoublingOmegaConjugatedPoleFieldRegularMatrix P Q) d) C K1 Λ0 c0 N0 B n := by
  have hP := mixPConstant_nonneg hα hα1
  obtain ⟨B, n, hB, h⟩ := doubling_sheet_lemma hγ hβ P Q hΓ hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
  refine ⟨B + 72 * Real.exp 2 * (2 * B + 2 * mixPConstant hα hα1), n, by positivity, h.mono fun d h => ?_⟩
  obtain ⟨hd0, hd, hR, hR1, h⟩ := h
  exact ⟨hd0, hd, hR, hR1, fun tF θF θH h1 h2 h3 => (h tF θF θH h1 h2 h3).radial hR hR1.le hB⟩

/-- **lem:sheet for the doubling with half holes only**, with `𝒩 = -R ∂_r`. The theorem assumes the data `offsets` and `Q`; they are constructed in `Analytic.GenusZeroInstance`. -/
theorem doubling_sheet_lemma_zero_radial {β : ℕ} (hβ : 1 ≤ β) (offsets : ExactDoublingCentreOffsets (Fin 0))
    (Q : ExactDoublingHalfBoundaryPoleRegularMatrix β) (hΓ : offsets.coupling = genusZeroModelGamma0 β) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      0 < articleDoublingCutRadius offsets d ∧ articleDoublingCutRadius offsets d < 1 ∧
      ∀ (tF : Fin 0 → Ici (filledDoublingA d)) (θF : Fin 0 → ℝ) (θH : Fin β → ℝ),
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = Q.angle d j) →
        SheetLemmaRadial hα hα1 δ (FilledPole.of_pos hd0) hd (articleDoublingCutRadius offsets d) tF θF θH
          (articleDoublingGreenMatrix offsets (halfPoleRegularMatrix Q) d) C K1 Λ0 c0 N0 B n := by
  have hP := mixPConstant_nonneg hα hα1
  obtain ⟨B, n, hB, h⟩ := doubling_sheet_lemma_zero hβ offsets Q hΓ hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
  refine ⟨B + 72 * Real.exp 2 * (2 * B + 2 * mixPConstant hα hα1), n, by positivity, h.mono fun d h => ?_⟩
  obtain ⟨hd0, hd, hR, hR1, h⟩ := h
  exact ⟨hd0, hd, hR, hR1, fun tF θF θH h3 => (h tF θF θH h3).radial hR hR1.le hB⟩

/-- **lem:sheet for the sheets of the stacking, with `𝒩 = -R ∂_r`.** No interface `ExactDoubling*` is used. -/
theorem stacking_sheet_lemma_radial {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ gap : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : 0 < gap) (β N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (B : ℝ) (n : ℕ) (R0 : ℝ), 0 ≤ B ∧ 0 < R0 ∧ R0 < 1 ∧
      ∀ θH : Fin β → ℝ, (∀ i j, i ≠ j → gap ≤ dist (θH i : AddCircle (2 * Real.pi)) (θH j : AddCircle (2 * Real.pi))) →
      ∀ {R : ℝ}, 0 < R → R ≤ R0 → ∀ (tF : Fin 0 → Ici (filledDoublingA (-(7 / 25)))) (θF : Fin 0 → ℝ),
        SheetLemmaRadial hα hα1 δ filledPole_stacking (by norm_num) R tF θF θH
          ((Matrix.of (halfSheetGreenEntry filledPole_stacking (by norm_num) hα hα1 hδ hδ1 θH R)).submatrix
            (Equiv.emptySum (Fin 0) (Fin β)) (Equiv.emptySum (Fin 0) (Fin β))) C K1 Λ0 c0 N0 B n := by
  have hP := mixPConstant_nonneg hα hα1
  obtain ⟨B, n, R0, hB, hR0, hR01, h⟩ := stacking_sheet_lemma hα hα1 hδ hδ1 hgap β N0 hC hK1 hΛ0 hc0
  exact ⟨B + 72 * Real.exp 2 * (2 * B + 2 * mixPConstant hα hα1), n, R0, by positivity, hR0, hR01, fun θH hang R hR hRR tF θF =>
    (h θH hang hR hRR tF θF).radial hR (hRR.trans hR01.le) hB⟩


end Steklov.Realization.Analytic
