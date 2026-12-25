module

public import SteklovLean.Realization.Analytic.FilledNativeCorrectionC2Jet
public import SteklovLean.Realization.Analytic.SheetTraceGreen

@[expose] public section

/-! Fields read off from a `C^{2,α}` jet on the filled sheet are regular up to the boundary and have traces on every cut. -/

noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck

/-- The point of the filled cylinder below `(t, θ)`. -/
def sheetJetPoint (a : ℝ) (p : ℝ × ℝ) : FilledCylinder a := (halfLineRetraction a p.1, (p.2 : AddCircle (2 * Real.pi)))

section
variable {a : ℝ} {α : ℝ≥0} {U : FilledC2HolderJet a α} {u : ℝ × ℝ → ℝ}

theorem jet_radialD (hu : ∀ p : ℝ × ℝ, a ≤ p.1 → u p = values (U.val 0) (sheetJetPoint a p)) {p : ℝ × ℝ} (hp : a ≤ p.1) :
    radialD a u p = values (U.val 1) (sheetJetPoint a p) := by
  have h := filledC2HolderJet_radial_derivative U 0 ⟨p.1, hp⟩ (p.2 : AddCircle (2 * Real.pi))
  have h' : HasDerivWithinAt (fun t => u (t, p.2)) (values (U.val 1) ((⟨p.1, hp⟩ : Ici a), (p.2 : AddCircle (2 * Real.pi))))
      (Ici a) p.1 := h.congr (fun t ht => hu (t, p.2) ht) (hu p hp)
  unfold radialD
  rw [h'.derivWithin (uniqueDiffOn_Ici a p.1 hp)]
  have he : halfLineRetraction a p.1 = ⟨p.1, hp⟩ := Subtype.ext (halfLineRetraction_eq hp)
  unfold sheetJetPoint
  rw [he]

theorem jet_angularD (hu : ∀ p : ℝ × ℝ, a ≤ p.1 → u p = values (U.val 0) (sheetJetPoint a p)) {p : ℝ × ℝ} (hp : a ≤ p.1) :
    angularD u p = values (U.val 2) (sheetJetPoint a p) := by
  have h := filledC2HolderJet_angular_derivative U 0 (halfLineRetraction a p.1) p.2
  have h' : HasDerivAt (fun θ => u (p.1, θ)) (values (U.val 2) (sheetJetPoint a p)) p.2 := by
    refine HasDerivAt.congr_of_eventuallyEq h (Eventually.of_forall fun θ => ?_)
    exact hu (p.1, θ) hp
  exact h'.deriv

theorem continuous_sheetJetPoint (a : ℝ) : Continuous (sheetJetPoint a) :=
  ((halfLineRetraction a).continuous.comp continuous_fst).prodMk ((AddCircle.continuous_mk' _).comp continuous_snd)

theorem jet_regularAt (hu : ∀ p : ℝ × ℝ, a ≤ p.1 → u p = values (U.val 0) (sheetJetPoint a p))
    (hint : ∀ p : ℝ × ℝ, a < p.1 → ContDiffAt ℝ 2 u p) {p : ℝ × ℝ} (hp : a ≤ p.1) : RegularAt a u p := by
  have hc (i : Fin 6) : Continuous fun q => values (U.val i) (sheetJetPoint a q) :=
    (values (U.val i)).continuous.comp (continuous_sheetJetPoint a)
  refine ⟨(hc 0).continuousWithinAt.congr (fun q hq => hu q hq) (hu p hp),
    (hc 1).continuousWithinAt.congr (fun q hq => jet_radialD hu hq) (jet_radialD hu hp),
    (hc 2).continuousWithinAt.congr (fun q hq => jet_angularD hu hq) (jet_angularD hu hp), hint p, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : a ≤ q.1 := hq
  exact ⟨((filledC2HolderJet_radial_derivative U 0 ⟨q.1, hq'⟩ (q.2 : AddCircle (2 * Real.pi))).congr
      (fun t ht => hu (t, q.2) ht) (hu q hq')).differentiableWithinAt,
    (HasDerivAt.congr_of_eventuallyEq (filledC2HolderJet_angular_derivative U 0 (halfLineRetraction a q.1) q.2)
      (Eventually.of_forall fun θ => hu (q.1, θ) hq')).differentiableAt⟩

/-- A field that is regular in a neighbourhood of the cut has its own values as traces. -/
theorem hasCutTraces_of_regular {a c Sh S0 : ℝ} (hSh : 0 < Sh) {u : ℝ × ℝ → ℝ}
    (h : ∀ z ∈ halfAnnulus Sh S0, RegularAt a u (a + z.1, c + z.2)) :
    HasCutTraces a c Sh S0 u (fun z => u (a + z.1, c + z.2)) (flatRadial a c u) := by
  have hr : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  have hm : Continuous fun z : ℝ × ℝ => (a + z.1, c + z.2) := by fun_prop
  have hmaps : MapsTo (fun z : ℝ × ℝ => (a + z.1, c + z.2)) (halfAnnulus Sh S0) {q | a ≤ q.1} := fun w hw => by
    have := hw.1
    change a ≤ a + w.1
    linarith
  have comp {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hf : ContinuousWithinAt f {q | a ≤ q.1} (a + z.1, c + z.2)) :
      ContinuousWithinAt (fun z : ℝ × ℝ => f (a + z.1, c + z.2)) (halfAnnulus Sh S0) z :=
    ContinuousWithinAt.comp (f := fun z : ℝ × ℝ => (a + z.1, c + z.2)) hf hm.continuousWithinAt hmaps
  refine ⟨fun z hz => comp (h z hz).value, fun z hz => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  exact ((continuous_fst.continuousWithinAt.mul (comp (h z hz).radial)).add
    (continuous_snd.continuousWithinAt.mul (comp (h z hz).angular))).div hr.continuousWithinAt (hSh.trans_le hz.2.1).ne'

end

/-- The corrections `Ω (C + e^{-δt} Ũ)` of the filled sheet are regular up to the boundary. -/
theorem filledCorrection_regularAt {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) {p : ℝ × ℝ}
    (hp : filledDoublingA d ≤ p.1) :
    RegularAt (filledDoublingA d) (filledNativeOmegaCorrection hd hα1 hδ hδ1 C U) p :=
  jet_regularAt (U := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U)
    (fun q hq => (filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U q hq).symm)
    (fun q hq => contDiffAt_filledNativeOmegaCorrection hd0 hd hα1 hδ hδ1 C U q hq) hp


end Steklov.Realization.Analytic
