module

public import SteklovLean.Realization.Nonlinear.AuxiliaryDerivative

@[expose] public section

/-! **The curvature of the auxiliary normal graphs on one patch as a smooth function of jets**, for lem:nonlinear. On a patch of scale `r` about `P` the chart is `X = P + r Y` and the height `u = r w`.
The graph is `P + r G` with `G = E((r, P), (Y, m), w)`, `m = Ω⁻¹ ν`, so `r H` is the mean curvature of `G`. It is a function `patchCurvature` of the scale, the base point, the jets of `Y` and `m`,
and the jet of `w`, smooth up to `r = 0`. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.FreeBoundary Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

section Jets
variable {C K : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The jet of a map of the plane, in the order of `jetOf`. -/
def vjet (f : ℝ × ℝ → C) (p : ℝ × ℝ) : Fin 6 → C :=
  ![f p, fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1), fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0), fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0), fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1)]

theorem jetOf_eq_vjet (f : ℝ × ℝ → ExteriorAmbient) (k : Fin 3) (m : Fin 6) (p : ℝ × ℝ) : jetOf f k m p = vjet f p m k := by fin_cases m <;> rfl

theorem second_hasFDerivAt {f : ℝ × ℝ → C} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
theorem eventually_hasFDerivAt {f : ℝ × ℝ → C} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) : ∀ᶠ q in 𝓝 p, HasFDerivAt f (fderiv ℝ f q) q :=
  (hf.eventually (by simp)).mono fun _ hq => (hq.differentiableAt (by norm_num)).hasFDerivAt

/-- The jet of a pair. -/
theorem vjet_prodMk {f : ℝ × ℝ → C} {g : ℝ × ℝ → K} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (m : Fin 6) :
    vjet (fun q => (f q, g q)) p m = (vjet f p m, vjet g p m) := by
  have e : fderiv ℝ (fun q => (f q, g q)) =ᶠ[𝓝 p] fun q => (fderiv ℝ f q).prod (fderiv ℝ g q) := by
    filter_upwards [eventually_hasFDerivAt hf, eventually_hasFDerivAt hg] with q h1 h2 using (h1.prodMk h2).fderiv
  have e2 (v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q => (f q, g q)) p v w = (fderiv ℝ (fderiv ℝ f) p v w, fderiv ℝ (fderiv ℝ g) p v w) := by
    have h := ((second_hasFDerivAt hf).clm_apply (hasFDerivAt_const w p)).prodMk ((second_hasFDerivAt hg).clm_apply (hasFDerivAt_const w p))
    have h' := (second_hasFDerivAt (hf.prodMk hg)).clm_apply (hasFDerivAt_const w p)
    have := (h.congr_of_eventuallyEq (e.mono fun q hq => by rw [hq]; rfl)).unique h'
    simpa using (congrArg (fun L : ℝ × ℝ →L[ℝ] C × K => L v) this).symm
  fin_cases m <;> simp [vjet, e.self_of_nhds, e2]

/-- The jet of `q ↦ E (κ, c q)` in terms of the jet of `c`. -/
def compJet (E : K × C → ExteriorAmbient) (κ : K) (c : Fin 6 → C) : Fin 6 → ExteriorAmbient :=
  let L (v : C) := fderiv ℝ E (κ, c 0) (0, v)
  let Q (v w : C) := fderiv ℝ (fderiv ℝ E) (κ, c 0) (0, v) (0, w)
  ![E (κ, c 0), L (c 1), L (c 2), Q (c 1) (c 1) + L (c 3), Q (c 2) (c 1) + L (c 4), Q (c 2) (c 2) + L (c 5)]

/-- **The chain rule to second order.** -/
theorem vjet_comp {E : K × C → ExteriorAmbient} {κ : K} {c : ℝ × ℝ → C} {p : ℝ × ℝ} (hE : ContDiffAt ℝ 2 E (κ, c p)) (hc : ContDiffAt ℝ 2 c p) :
    vjet (fun q => E (κ, c q)) p = compJet E κ (vjet c p) := by
  have l : ContDiffAt ℝ 2 (fun q => (κ, c q)) p := contDiffAt_const.prodMk hc
  have near : ∀ᶠ q in 𝓝 p, HasFDerivAt E (fderiv ℝ E (κ, c q)) (κ, c q) :=
    l.continuousAt.eventually ((hE.eventually (by simp)).mono fun y hy => (hy.differentiableAt (by norm_num)).hasFDerivAt)
  have e (w : ℝ × ℝ) : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun q => E (κ, c q)) q w = fderiv ℝ E (κ, c q) (0, fderiv ℝ c q w) := by
    filter_upwards [near, eventually_hasFDerivAt hc] with q h1 h2
    have h3 : HasFDerivAt (fun q => (κ, c q)) ((0 : ℝ × ℝ →L[ℝ] K).prod (fderiv ℝ c q)) q := (hasFDerivAt_const κ q).prodMk h2
    have h4 : fderiv ℝ (fun q => E (κ, c q)) q = _ := (h1.comp q h3).fderiv
    rw [h4]
    rfl
  have e2 (v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q => E (κ, c q)) p v w =
      fderiv ℝ (fderiv ℝ E) (κ, c p) (0, fderiv ℝ c p v) (0, fderiv ℝ c p w) + fderiv ℝ E (κ, c p) (0, fderiv ℝ (fderiv ℝ c) p v w) := by
    have h1 : HasFDerivAt (fun q => (κ, c q)) ((0 : ℝ × ℝ →L[ℝ] K).prod (fderiv ℝ c p)) p := (hasFDerivAt_const κ p).prodMk (eventually_hasFDerivAt hc).self_of_nhds
    have h2 : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) (κ, c p)) (κ, c p) := ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h3 := (hasFDerivAt_const (0 : K) p).prodMk ((second_hasFDerivAt hc).clm_apply (hasFDerivAt_const w p))
    have h4 := (h2.comp p h1).clm_apply h3
    have h5 := (second_hasFDerivAt (hE.comp p l)).clm_apply (hasFDerivAt_const w p)
    have := (h4.congr_of_eventuallyEq (e w)).unique h5
    have h6 := congrArg (fun L : ℝ × ℝ →L[ℝ] ExteriorAmbient => L v) this
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, zero_apply, map_zero, zero_add, Function.comp_apply] at h6
    rw [add_comm]
    exact h6.symm
  funext m
  fin_cases m
  exacts [rfl, (e (1, 0)).self_of_nhds, (e (0, 1)).self_of_nhds, e2 _ _, e2 _ _, e2 _ _]

/-- The jet of the composition is a smooth function of the jet of `c` and of the parameters. -/
theorem compJet_contDiffOn {E : K × C → ExteriorAmbient} {S : Set (K × C)} (hS : IsOpen S) (hE : ContDiffOn ℝ ∞ E S) (m : Fin 6) :
    ContDiffOn ℝ ∞ (fun a : K × (Fin 6 → C) => compJet E a.1 a.2 m) {a | (a.1, a.2 0) ∈ S} := by
  have ev (i : Fin 6) : ContDiff ℝ ∞ fun a : K × (Fin 6 → C) => a.2 i := by fun_prop
  have b : ContDiff ℝ ∞ fun a : K × (Fin 6 → C) => (a.1, a.2 0) := contDiff_fst.prodMk (ev 0)
  have v (i : Fin 6) : ContDiff ℝ ∞ fun a : K × (Fin 6 → C) => ((0 : K), a.2 i) := contDiff_const.prodMk (ev i)
  have d1 := hE.fderiv_of_isOpen (m := ∞) hS (by simp)
  have d2 := d1.fderiv_of_isOpen (m := ∞) hS (by simp)
  have l (i : Fin 6) := (d1.comp b.contDiffOn fun a ha => ha).clm_apply (v i).contDiffOn
  have q (i j : Fin 6) := ((d2.comp b.contDiffOn fun a ha => ha).clm_apply (v i).contDiffOn).clm_apply (v j).contDiffOn
  fin_cases m
  exacts [hE.comp b.contDiffOn fun a ha => ha, l 1, l 2, (q 1 1).add (l 3), (q 2 1).add (l 4), (q 2 2).add (l 5)]
end Jets

/-- The entries of a family of six vectors; the conformal factor does not enter `mean`. -/
def vecEntries (c : Fin 6 → ExteriorAmbient) : Entry → ℝ := Sum.elim (fun kj => c kj.2.succ kj.1) fun _ => 1

/-- The parameters of a patch: scale and base point, jets of `Y` and of `m`. -/
abbrev PatchParam := (ℝ × ExteriorAmbient) × (Fin 6 → Phase)

/-- **The normalized curvature on a patch** as a function of the parameters and of the jet of `w = u/r`. -/
def patchCurvature (E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient) (a : PatchParam × (Fin 6 → ℝ)) : ℝ := mean (vecEntries (compJet E a.1.1 fun m => (a.1.2 m, a.2 m)))

/-- Its domain. -/
def patchDomain (E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient) (S : Set ((ℝ × ExteriorAmbient) × Phase × ℝ)) : Set (PatchParam × (Fin 6 → ℝ)) :=
  {a | (a.1.1, a.1.2 0, a.2 0) ∈ S ∧ 0 < gdet (vecEntries (compJet E a.1.1 fun m => (a.1.2 m, a.2 m)))}

theorem patchCurvature_smooth {E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient} {S : Set ((ℝ × ExteriorAmbient) × Phase × ℝ)} (hS : IsOpen S) (hE : ContDiffOn ℝ ∞ E S) :
    IsOpen (patchDomain E S) ∧ ContDiffOn ℝ ∞ (patchCurvature E) (patchDomain E S) := by
  let ι : PatchParam × (Fin 6 → ℝ) → (ℝ × ExteriorAmbient) × (Fin 6 → Phase × ℝ) := fun a => (a.1.1, fun m => (a.1.2 m, a.2 m))
  have hι : ContDiff ℝ ∞ ι := by
    refine (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr fun m => ?_)
    exact ContDiff.prodMk (by fun_prop) (by fun_prop)
  let S' : Set (PatchParam × (Fin 6 → ℝ)) := {a | (a.1.1, a.1.2 0, a.2 0) ∈ S}
  have hS' : IsOpen S' := hS.preimage (f := fun a => ((ι a).1, (ι a).2 0)) (hι.continuous.fst.prodMk ((continuous_apply 0).comp hι.continuous.snd))
  have en (i : Entry) : ContDiffOn ℝ ∞ (fun a => vecEntries (compJet E a.1.1 fun m => (a.1.2 m, a.2 m)) i) S' := by
    rcases i with ⟨k, j⟩ | j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn ((compJet_contDiffOn hS hE j.succ).comp hι.contDiffOn fun a ha => ha)
    · exact contDiffOn_const
  have hdot (i j : Fin 5) : ContDiffOn ℝ ∞ (fun a => dot (vecEntries (compJet E a.1.1 fun m => (a.1.2 m, a.2 m))) i j) S' :=
    (((en _).mul (en _)).add ((en _).mul (en _))).add ((en _).mul (en _))
  have htrip (i : Fin 5) : ContDiffOn ℝ ∞ (fun a => trip (vecEntries (compJet E a.1.1 fun m => (a.1.2 m, a.2 m))) i) S' :=
    (((en _).mul (((en _).mul (en _)).sub ((en _).mul (en _)))).add ((en _).mul (((en _).mul (en _)).sub ((en _).mul (en _))))).add
      ((en _).mul (((en _).mul (en _)).sub ((en _).mul (en _))))
  have hg : ContDiffOn ℝ ∞ (fun a => gdet (vecEntries (compJet E a.1.1 fun m => (a.1.2 m, a.2 m)))) S' := ((hdot 0 0).mul (hdot 1 1)).sub ((hdot 0 1).mul (hdot 0 1))
  have sub : patchDomain E S ⊆ S' := fun a ha => ha.1
  have hgi := (hg.mono sub).inv fun a ha => ha.2.ne'
  have hsi := ((hg.mono sub).sqrt fun a ha => ha.2.ne').inv fun a ha => (Real.sqrt_pos.mpr ha.2).ne'
  have hsff (i : Fin 5) := ((htrip i).mono sub).mul hsi
  have dm (i j : Fin 5) := (hdot i j).mono sub
  exact ⟨hg.continuousOn.isOpen_inter_preimage hS' isOpen_Ioi,
    ((((dm 1 1).mul hgi).mul (hsff 2)).add (contDiffOn_const.mul ((((dm 0 1).mul hgi).neg).mul (hsff 3)))).add (((dm 0 0).mul hgi).mul (hsff 4))⟩

/-- The mean curvature of `P + r G`. -/
theorem mean_scale {a b : Entry → ℝ} {r : ℝ} (hr : 0 < r) (h : ∀ i, b (.inl i) = r * a (.inl i)) : r * mean b = mean a := by
  have d (i j) : dot b i j = r ^ 2 * dot a i j := by simp only [dot, h]; ring
  have t (i) : trip b i = r ^ 3 * trip a i := by simp only [trip, h]; ring
  have g : gdet b = r ^ 4 * gdet a := by simp only [gdet, d]; ring
  have s : Real.sqrt (gdet b) = r ^ 2 * Real.sqrt (gdet a) := by
    rw [g, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have r0 := hr.ne'
  simp only [mean, i11, i12, i22, sff, d, t, s]
  simp only [g, mul_inv]
  field_simp

/-- **The curvature of the auxiliary normal graph on a patch.** For the chart `X = P + r Y` with the vector field `N` and the height `u = r w`, `r H` is `patchCurvature`. -/
theorem patchCurvature_eq {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {E : (ℝ × ExteriorAmbient) × Phase × ℝ → ExteriorAmbient}
    (hE : ContDiffOn ℝ ∞ E {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η}) (hV : IsOpen V)
    (e : ∀ r P y v t, (P + r • y, v) ∈ V → r * t ∈ ball (0 : ℝ) η → (β ((P + r • y, v), r * t)).1 = P + r • E ((r, P), (y, v), t))
    {r : ℝ} (hr : 0 < r) {P : ExteriorAmbient} {Y N : ℝ × ℝ → ExteriorAmbient} {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hY : ContDiffAt ℝ 2 Y p)
    (hN : ContDiffAt ℝ 2 (fun q => (Ω (P + r • Y q))⁻¹ • N q) p) (hw : ContDiffAt ℝ 2 w p) (h1 : (P + r • Y p, (Ω (P + r • Y p))⁻¹ • N p) ∈ V) (h2 : r * w p ∈ ball (0 : ℝ) η) :
    r * mean (surfaceEntries (auxiliaryChartGraph β (fun q => P + r • Y q) N fun q => r * w q) p) =
      patchCurvature E (((r, P), fun m => (vjet Y p m, vjet (fun q => (Ω (P + r • Y q))⁻¹ • N q) p m)), vjet w p) := by
  let c : ℝ × ℝ → Phase × ℝ := fun q => ((Y q, (Ω (P + r • Y q))⁻¹ • N q), w q)
  have hc : ContDiffAt ℝ 2 c p := (hY.prodMk hN).prodMk hw
  let S : Set ((ℝ × ExteriorAmbient) × Phase × ℝ) := {q | (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2) ∈ V ∧ q.1.1 * q.2.2 ∈ ball (0 : ℝ) η}
  have hS : IsOpen S := (hV.preimage (by fun_prop : Continuous fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => (q.1.2 + q.1.1 • q.2.1.1, q.2.1.2))).inter
    (isOpen_ball.preimage (by fun_prop : Continuous fun q : (ℝ × ExteriorAmbient) × Phase × ℝ => q.1.1 * q.2.2))
  have mem : ((r, P), c p) ∈ S := ⟨h1, h2⟩
  have near : ∀ᶠ q in 𝓝 p, ((r, P), c q) ∈ S := (continuousAt_const.prodMk hc.continuousAt).eventually (hS.mem_nhds mem)
  have hG : ContDiffAt ℝ 2 (fun q => E ((r, P), c q)) p :=
    ContDiffAt.comp p (g := E) ((hE.contDiffAt (hS.mem_nhds mem)).of_le (by simp)) (contDiffAt_const.prodMk hc)
  have g : auxiliaryChartGraph β (fun q => P + r • Y q) N (fun q => r * w q) =ᶠ[𝓝 p] fun q => P + r • E ((r, P), c q) := near.mono fun q hq => e r P _ _ _ hq.1 hq.2
  have jc : vjet c p = fun m => ((vjet Y p m, vjet (fun q => (Ω (P + r • Y q))⁻¹ • N q) p m), vjet w p m) := by
    funext m
    rw [vjet_prodMk (hY.prodMk hN) hw m, vjet_prodMk hY hN m]
  refine mean_scale hr fun i => ?_
  obtain ⟨k, j⟩ := i
  have h3 := jetOf_combination (contDiffAt_const (c := P)) hG hG r 0 k j.succ
  have h4 : jetOf (fun _ : ℝ × ℝ => P) k j.succ p = 0 := by fin_cases j <;> simp [jetOf]
  simp only [zero_smul, add_zero, zero_mul, h4, zero_add] at h3
  refine (jetOf_congr g k j.succ).trans (h3.trans ?_)
  rw [jetOf_eq_vjet, vjet_comp ((hE.contDiffAt (hS.mem_nhds mem)).of_le (by simp)) hc, jc]
  rfl


end Steklov.Realization.Nonlinear
