module

public import SteklovLean.Realization.Analytic.CurvatureLimit
public import SteklovLean.Realization.Analytic.DoublingNeckLengths
public import SteklovLean.Realization.Analytic.DoublingNeckTransport

@[expose] public section

/-! **The limit of the curvature on the necks of the doublings.** For each force of the ball let a chart of the neck and a height `u_F` on it be given. If `u_F` is one height `w` after the identification of the lengths by `neckStretch`, then the normalized curvature of the graph of `u_F` at the
moved inner points is continuous at `F₀`, provided the graph for `F₀` is an immersion there. No continuity of the choice of the charts is assumed. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph Collar
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_5c7a31b4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The map of the neck has a positive Jacobian. -/
theorem stretch_planeJac {S₀ S : ℝ} (str : ∀ x y : ℝ, |neckStretch S₀ S x - neckStretch S₀ S y - (x - y)| ≤ 1 / 2 * |x - y|) (q : ℝ × ℝ) :
    ContDiff ℝ 3 (fun q : ℝ × ℝ => (neckStretch S₀ S q.1, q.2)) ∧ 0 < planeJac (fun q : ℝ × ℝ => (neckStretch S₀ S q.1, q.2)) q := by
  have cs : ContDiff ℝ ∞ (neckStretch S₀ S) := (neckStretch_contDiff S₀).comp (g := fun x : ℝ × ℝ => neckStretch S₀ x.1 x.2) (f := fun x : ℝ => (S, x)) (by fun_prop)
  have h : HasDerivAt (neckStretch S₀ S) (deriv (neckStretch S₀ S) q.1) q.1 := (cs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have mono : Monotone fun x => neckStretch S₀ S x - 1 / 2 * x := fun x y hxy => by
    have := str y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at this
    have := (abs_le.mp this).1
    change _ ≤ neckStretch S₀ S y - 1 / 2 * y
    linarith
  have d := h.sub ((hasDerivAt_id q.1).const_mul (1 / 2))
  have low : 0 ≤ deriv (neckStretch S₀ S) q.1 - 1 / 2 * 1 := by
    have e := d.deriv
    rw [← e]
    exact mono.deriv_nonneg
  refine ⟨((cs.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_fst).prodMk contDiff_snd, ?_⟩
  have D : HasFDerivAt (fun q : ℝ × ℝ => (neckStretch S₀ S q.1, q.2)) (((ContinuousLinearMap.toSpanSingleton ℝ (deriv (neckStretch S₀ S) q.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (h.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  unfold planeJac
  rw [D.fderiv]
  simp
  linarith

/-- A local chart along a map of the parameters. -/
theorem IsLocalChart.comp_param {P Q V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {S : Set (ℝ × ℝ)} {Y : P → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    {g : Q → P} {l' : Filter Q} {p₀ : Q} (h : IsLocalChart l L (g p₀) S Y q₀ 𝒳) (hg : Tendsto g l' l) : IsLocalChart l' (fun p => L (g p)) p₀ S (fun p => Y (g p)) q₀ 𝒳 :=
  ⟨h.1, h.2.1, h.2.2.1, (hg.prodMap tendsto_id).eventually h.2.2.2⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The limit on a neck, for one local chart. -/
theorem IsLocalChart.neck_curvature_tendsto {P : Type*} {l : Filter P} {L : P → V} {p₀ : P} {S : Set (ℝ × ℝ)} {X : P → ℝ × ℝ → ExteriorAmbient} {S₀ : ℝ} {len a : P → ℝ} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient}
    (h : IsLocalChart l L p₀ S (fun p q => X p (neckStretch S₀ (len p) q.1, q.2)) q₀ 𝒳) (hS : S ∈ 𝓝 q₀) (hp : pure p₀ ≤ l) (hL : Tendsto L l (𝓝 (L p₀))) (hlen : Tendsto len l (𝓝 (len p₀))) (ha : Tendsto a l (𝓝 (a p₀)))
    (str : ∀ᶠ p in l, ∀ x y : ℝ, |neckStretch S₀ (len p) x - neckStretch S₀ (len p) y - (x - y)| ≤ 1 / 2 * |x - y|) {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η U β)
    (hβ : ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (ext : ∀ᶠ p in l, 1 ≤ ‖X p (neckStretch S₀ (len p) q₀.1, q₀.2)‖)
    {u : P → ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hw : ContDiffAt ℝ 2 w q₀) (hu : ∀ᶠ p in l, (fun q : ℝ × ℝ => u p (neckStretch S₀ (len p) q.1, q.2)) =ᶠ[𝓝 q₀] w) (hs : |w q₀| < η)
    (inj : Injective (fderiv ℝ (auxiliaryChartGraph β (X p₀) (chartNormal (X p₀)) (u p₀)) (neckStretch S₀ (len p₀) q₀.1, q₀.2))) :
    Tendsto (fun p => chartCurvature β (X p) (a p * Real.cosh (neckStretch S₀ (len p) q₀.1)) (u p) (neckStretch S₀ (len p) q₀.1, q₀.2)) l
      (𝓝 (chartCurvature β (X p₀) (a p₀ * Real.cosh (neckStretch S₀ (len p₀) q₀.1)) (u p₀) (neckStretch S₀ (len p₀) q₀.1, q₀.2))) := by
  have c : Continuous fun s : ℝ => neckStretch S₀ s q₀.1 := (neckStretch_contDiff S₀).continuous.comp (g := fun x : ℝ × ℝ => neckStretch S₀ x.1 x.2) (f := fun s : ℝ => (s, q₀.1)) (by fun_prop)
  exact h.height_curvature_tendsto (ψ := fun p q => (neckStretch S₀ (len p) q.1, q.2)) (r := fun p => a p * Real.cosh (neckStretch S₀ (len p) q₀.1)) hS hp hL fl hβ hV ext
    (str.mono fun p hs => ⟨(stretch_planeJac hs q₀).1.contDiffAt, (stretch_planeJac hs q₀).2⟩) hw hu hs inj (ha.mul ((Real.continuous_cosh.tendsto _).comp ((c.tendsto _).comp hlen)))

/-- **The curvature on the necks of the doublings is continuous in the force**, for one height on the necks of the force `0`. -/
theorem doubling_neck_curvature_tendsto (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (cψ : ContDiff ℝ ∞ ψ) (ψ0 : ∀ x ≤ -1, ψ x = 0) (ψ1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (K K' : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ {η : ℝ} {U : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η U β → ContDiffOn ℝ ∞ β (U ×ˢ ball (0 : ℝ) η) → (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) →
    (∀ (i : Fin γ) (S₀ : ℝ) (_ : S₀ = fullLength γ b d (residue γ i) 0) (len a : ForceBall γ b d → ℝ) (_ : ∀ F, len F = fullLength γ b d (residue γ i) F) (_ : ∀ F, a F = fullWaist γ b d (residue γ i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsFullNeckChart (γ := γ) (b := b) χ ψ α K d (residue γ i) F (X F)) (F₀ : ForceBall γ b d) (q₀ : ℝ × ℝ), |q₀.1| < S₀ → |q₀.2| ≤ 6 →
      (∀ F, 1 ≤ ‖X F (neckStretch S₀ (len F) q₀.1, q₀.2)‖) → ∀ (u : ForceBall γ b d → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ), ContDiffAt ℝ 2 w q₀ → (∀ F, ∀ q : ℝ × ℝ, |q.1| < S₀ → u F (neckStretch S₀ (len F) q.1, q.2) = w q) → |w q₀| < η →
      Injective (fderiv ℝ (auxiliaryChartGraph β (X F₀) (chartNormal (X F₀)) (u F₀)) (neckStretch S₀ (len F₀) q₀.1, q₀.2)) →
      Tendsto (fun F => chartCurvature β (X F) (a F * Real.cosh (neckStretch S₀ (len F) q₀.1)) (u F) (neckStretch S₀ (len F) q₀.1, q₀.2)) (𝓝 F₀)
        (𝓝 (chartCurvature β (X F₀) (a F₀ * Real.cosh (neckStretch S₀ (len F₀) q₀.1)) (u F₀) (neckStretch S₀ (len F₀) q₀.1, q₀.2)))) ∧
    ∀ (i : Fin b) (S₀ : ℝ) (_ : S₀ = halfLength γ b d (residue b i) 0) (len a : ForceBall γ b d → ℝ) (_ : ∀ F, len F = halfLength γ b d (residue b i) F) (_ : ∀ F, a F = halfWaist γ b d (residue b i) F)
      (X : ForceBall γ b d → ℝ × ℝ → ExteriorAmbient) (_ : ∀ F : ForceBall γ b d, IsHalfNeckChart (γ := γ) (b := b) χ ψ α K' d (residue b i) F (X F)) (F₀ : ForceBall γ b d) (q₀ : ℝ × ℝ), |q₀.1| < S₀ → |q₀.2| < Real.pi / 2 →
      (∀ F, 1 ≤ ‖X F (neckStretch S₀ (len F) q₀.1, q₀.2)‖) → ∀ (u : ForceBall γ b d → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ), ContDiffAt ℝ 2 w q₀ → (∀ F, ∀ q : ℝ × ℝ, |q.1| < S₀ → |q.2| < Real.pi / 2 → u F (neckStretch S₀ (len F) q.1, q.2) = w q) → |w q₀| < η →
      Injective (fderiv ℝ (auxiliaryChartGraph β (X F₀) (chartNormal (X F₀)) (u F₀)) (neckStretch S₀ (len F₀) q₀.1, q₀.2)) →
      Tendsto (fun F => chartCurvature β (X F) (a F * Real.cosh (neckStretch S₀ (len F) q₀.1)) (u F) (neckStretch S₀ (len F) q₀.1, q₀.2)) (𝓝 F₀)
        (𝓝 (chartCurvature β (X F₀) (a F₀ * Real.cosh (neckStretch S₀ (len F₀) q₀.1)) (u F₀) (neckStretch S₀ (len F₀) q₀.1, q₀.2))) := by
  obtain ⟨δ, r, -, -, loc⟩ := doubling_neck_local_charts γ b hc he hs hn hm cψ ψ0 ψ1 hM ha ha1 K K'
  filter_upwards [loc, doubling_stretch_bounds γ b, referenceLift_continuousOn γ b] with d loc str cl
  obtain ⟨cF, cH, lF, lH⟩ := loc
  intro η U β fl hβ hV
  have tv (F₀ : ForceBall γ b d) : Tendsto (Subtype.val : ForceBall γ b d → IndependentDoublingForces γ b) (𝓝 F₀) (𝓝[closedBall 0 (d ^ 2)] F₀.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun F => F.2⟩
  have near {S₀ : ℝ} {q₀ : ℝ × ℝ} (h : |q₀.1| < S₀) : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.1| < S₀ := (isOpen_lt (f := fun q : ℝ × ℝ => |q.1|) (by fun_prop) continuous_const).mem_nhds h
  classical
  constructor
  · intro i S₀ hS₀ len a hlen hwa X hX F₀ q₀ hq hφ ext u w hw hu hs inj
    obtain rfl : len = fun F : ForceBall γ b d => fullLength γ b d (residue γ i) F := funext hlen
    obtain rfl : a = fun F : ForceBall γ b d => fullWaist γ b d (residue γ i) F := funext hwa
    obtain ⟨h2, str⟩ := str.1 i
    rw [← hS₀] at h2 str
    let X' : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient := fun F => if h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then X ⟨F, h⟩ else 0
    have eX (F : ForceBall γ b d) : X' F = X F := dif_pos F.2
    obtain ⟨𝒳, h⟩ := lF (residue γ i) S₀ h2 F₀.1 F₀.2 (str F₀.1 F₀.2) X' (fun F hF => (eX ⟨F, hF⟩).symm ▸ hX ⟨F, hF⟩) q₀ hq.le hφ
    have h' := h.comp_param (g := Subtype.val) (p₀ := F₀) (tv F₀)
    simp only [eX] at h'
    have cL := (cF (residue γ i) F₀.1 F₀.2).tendsto.comp (tv F₀)
    have ca : Tendsto (fun F : ForceBall γ b d => fullWaist γ b d (residue γ i) F) (𝓝 F₀) (𝓝 (fullWaist γ b d (residue γ i) F₀)) := by
      have c : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => referenceWaist γ b d * P.2.2.1 (residue γ i) := by fun_prop
      exact (c.tendsto _).comp ((cl F₀.1 F₀.2).tendsto.comp (tv F₀))
    exact h'.neck_curvature_tendsto univ_mem (pure_le_nhds F₀) cL ((continuous_snd.tendsto _).comp cL) ca (Eventually.of_forall fun F => str F.1 F.2) fl hβ hV (Eventually.of_forall ext) hw
      (Eventually.of_forall fun F => (near hq).mono fun q hq => hu F q hq) hs inj
  · intro i S₀ hS₀ len a hlen hwa X hX F₀ q₀ hq hφ ext u w hw hu hs inj
    obtain rfl : len = fun F : ForceBall γ b d => halfLength γ b d (residue b i) F := funext hlen
    obtain rfl : a = fun F : ForceBall γ b d => halfWaist γ b d (residue b i) F := funext hwa
    obtain ⟨h2, str⟩ := str.2 i
    rw [← hS₀] at h2 str
    let X' : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient := fun F => if h : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) then X ⟨F, h⟩ else 0
    have eX (F : ForceBall γ b d) : X' F = X F := dif_pos F.2
    obtain ⟨𝒳, h⟩ := lH (residue b i) S₀ h2 F₀.1 F₀.2 (str F₀.1 F₀.2) X' (fun F hF => (eX ⟨F, hF⟩).symm ▸ hX ⟨F, hF⟩) q₀ hq.le (abs_le.mp hφ.le)
    have h' := h.comp_param (g := Subtype.val) (p₀ := F₀) (tv F₀)
    simp only [eX] at h'
    have cL := (cH (residue b i) F₀.1 F₀.2).tendsto.comp (tv F₀)
    have ca : Tendsto (fun F : ForceBall γ b d => halfWaist γ b d (residue b i) F) (𝓝 F₀) (𝓝 (halfWaist γ b d (residue b i) F₀)) := by
      have c : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => referenceWaist γ b d * P.2.2.2.1 (residue b i) := by fun_prop
      exact (c.tendsto _).comp ((cl F₀.1 F₀.2).tendsto.comp (tv F₀))
    have nφ : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.2| < Real.pi / 2 := (isOpen_lt (f := fun q : ℝ × ℝ => |q.2|) (by fun_prop) continuous_const).mem_nhds hφ
    exact h'.neck_curvature_tendsto (nφ.mono fun q hq => abs_le.mp hq.le) (pure_le_nhds F₀) cL ((continuous_snd.tendsto _).comp cL) ca (Eventually.of_forall fun F => str F.1 F.2) fl hβ hV (Eventually.of_forall ext) hw
      (Eventually.of_forall fun F => ((near hq).and nφ).mono fun q hq => hu F q hq.1 hq.2) hs inj


end Steklov.Realization.Analytic
