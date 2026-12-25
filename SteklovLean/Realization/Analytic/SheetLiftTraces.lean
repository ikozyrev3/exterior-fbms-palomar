module

public import SteklovLean.Realization.Analytic.HalfLiftHeightNorm
public import SteklovLean.Realization.Analytic.SheetJetRegular

@[expose] public section

/-! Consequences of the height norm of a lift: the continuous traces on its own cut, and `v_t → 0` at the end. -/

noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck

/-- Log-polar coordinates of a point of the closed right half plane. -/
def logPolar (z : ℝ × ℝ) : ℝ × ℝ := (-Real.log (√(z.1 ^ 2 + z.2 ^ 2)), Complex.arg (⟨z.1, z.2⟩ : ℂ))

theorem flat_norm (z : ℝ × ℝ) : ‖(⟨z.1, z.2⟩ : ℂ)‖ = √(z.1 ^ 2 + z.2 ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]

theorem exp_logPolar {z : ℝ × ℝ} (hz : 0 < √(z.1 ^ 2 + z.2 ^ 2)) : Real.exp (-(logPolar z).1) = √(z.1 ^ 2 + z.2 ^ 2) := by
  simp only [logPolar, neg_neg]
  exact Real.exp_log hz

theorem centrePolar_logPolar (a θ0 : ℝ) {z : ℝ × ℝ} (hz : 0 < √(z.1 ^ 2 + z.2 ^ 2)) :
    centrePolar a θ0 (logPolar z) = (a + z.1, θ0 + z.2) := by
  have h1 := Complex.norm_mul_cos_arg (⟨z.1, z.2⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨z.1, z.2⟩ : ℂ)
  rw [flat_norm] at h1 h2
  unfold centrePolar
  rw [exp_logPolar hz]
  exact Prod.ext (congrArg (a + ·) h1) (congrArg (θ0 + ·) h2)

theorem logPolar_continuousOn {Sh S0 : ℝ} (hSh : 0 < Sh) : ContinuousOn logPolar (halfAnnulus Sh S0) := by
  intro z hz
  have hr : 0 < √(z.1 ^ 2 + z.2 ^ 2) := hSh.trans_le hz.2.1
  have hc : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  have hs : (⟨z.1, z.2⟩ : ℂ) ∈ Complex.slitPlane := by
    rcases lt_or_eq_of_le hz.1 with h | h
    · exact Or.inl h
    · refine Or.inr fun h2 => ?_
      have h2' : z.2 = 0 := h2
      rw [← h, h2'] at hr
      simp at hr
  have hm : Continuous fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous
  exact ((hc.continuousAt.log hr.ne').neg.prodMk
    (ContinuousAt.comp (f := fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ)) (Complex.continuousAt_arg hs) hm.continuousAt)).continuousWithinAt

theorem logPolar_mem {k R κ : ℝ} (hk : 0 < k) (hR : 0 < R) {z : ℝ × ℝ} (hz : z ∈ halfAnnulus (R / k) (κ / k)) :
    logPolar z ∈ liftAnnulus k R κ := by
  have hr : 0 < √(z.1 ^ 2 + z.2 ^ 2) := (div_pos hR hk).trans_le hz.2.1
  have h1 := Complex.norm_mul_cos_arg (⟨z.1, z.2⟩ : ℂ)
  rw [flat_norm] at h1
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ Real.cos (Complex.arg (⟨z.1, z.2⟩ : ℂ))
    by_contra hn
    have h2 : 0 ≤ z.1 := hz.1
    have h3 : √(z.1 ^ 2 + z.2 ^ 2) * Real.cos (Complex.arg (⟨z.1, z.2⟩ : ℂ)) = z.1 := h1
    nlinarith [not_le.mp hn]
  · rw [exp_logPolar hr]
    have := (div_le_iff₀ hk).mp hz.2.1
    linarith
  · rw [exp_logPolar hr]
    have := (le_div_iff₀ hk).mp hz.2.2
    linarith

/-- **Traces of a lift on its own cut.** The value trace is the restriction of `u` itself. -/
theorem hasCutTraces_of_polar {α : ℝ≥0} {a θ0 k R κ S0 M : ℝ} (hk : 0 < k) (hR : 0 < R) (hS : S0 < κ / k) {u : ℝ × ℝ → ℝ}
    (h : PatchC2Bound α (liftAnnulus k R κ) (fun z => u (centrePolar a θ0 z)) M)
    (hreg : ∀ z ∈ halfAnnulus (R / k) (κ / k), R / k < √(z.1 ^ 2 + z.2 ^ 2) → RegularAt a u (a + z.1, θ0 + z.2)) :
    ∃ D, HasCutTraces a θ0 (R / k) S0 u (fun z => u (a + z.1, θ0 + z.2)) D := by
  obtain ⟨G, ⟨g0, g1, g2, -⟩, -, -⟩ := h
  have hSh : 0 < R / k := div_pos hR hk
  have hmaps : MapsTo logPolar (halfAnnulus (R / k) (κ / k)) (liftAnnulus k R κ) := fun z hz => logPolar_mem hk hR hz
  have hrc : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  let D : ℝ × ℝ → ℝ := fun z => -(G 1 (logPolar z)) / √(z.1 ^ 2 + z.2 ^ 2)
  have hG0 : ContinuousOn (fun z : ℝ × ℝ => u (a + z.1, θ0 + z.2)) (halfAnnulus (R / k) (κ / k)) := by
    have hc : ContinuousOn (fun z => u (centrePolar a θ0 z)) (liftAnnulus k R κ) := fun z hz =>
      (g1 z hz).continuousWithinAt.congr (fun y hy => (g0 y hy).symm) (g0 z hz).symm
    refine (hc.comp (logPolar_continuousOn hSh) hmaps).congr fun z hz => ?_
    exact congrArg u (centrePolar_logPolar a θ0 (hSh.trans_le hz.2.1)).symm
  have hD : ContinuousOn D (halfAnnulus (R / k) (κ / k)) := by
    have hc : ContinuousOn (G 1) (liftAnnulus k R κ) := fun z hz => (g2 z hz).continuousWithinAt
    exact (hc.comp (logPolar_continuousOn hSh) hmaps).neg.div hrc.continuousOn fun z hz => (hSh.trans_le hz.2.1).ne'
  -- interior points
  have hint (z : ℝ × ℝ) (h1 : 0 < z.1) (h2 : R / k < √(z.1 ^ 2 + z.2 ^ 2)) (h3 : √(z.1 ^ 2 + z.2 ^ 2) < κ / k) :
      D z = flatRadial a θ0 u z := by
    have hz : z ∈ halfAnnulus (R / k) (κ / k) := ⟨h1.le, h2.le, h3.le⟩
    have hr : 0 < √(z.1 ^ 2 + z.2 ^ 2) := hSh.trans h2
    have hu2 := (hreg z hz h2).interior (by change a < a + z.1; linarith)
    have hu1 : HasFDerivAt u (fderiv ℝ u (a + z.1, θ0 + z.2)) (centrePolar a θ0 (logPolar z)) := by
      rw [centrePolar_logPolar a θ0 hr]
      exact (hu2.differentiableAt (by norm_num)).hasFDerivAt
    set x := (logPolar z).1 with hx
    set φ := (logPolar z).2 with hφ
    have hex : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
      simpa using ((hasDerivAt_id x).neg).exp
    have hcurve : HasDerivAt (fun s : ℝ => centrePolar a θ0 (s, φ))
        (-Real.exp (-x) * Real.cos φ, -Real.exp (-x) * Real.sin φ) x :=
      ((hex.mul_const (Real.cos φ)).const_add a).prodMk ((hex.mul_const (Real.sin φ)).const_add θ0)
    have d1 : HasDerivAt (fun s : ℝ => u (centrePolar a θ0 (s, φ)))
        (fderiv ℝ u (a + z.1, θ0 + z.2) (-Real.exp (-x) * Real.cos φ, -Real.exp (-x) * Real.sin φ)) x :=
      HasFDerivAt.comp_hasDerivAt x hu1 hcurve
    have hline : HasDerivAt (fun s : ℝ => (s, φ)) ((1 : ℝ), (0 : ℝ)) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x φ)
    have hnear : ∀ᶠ s in 𝓝 x, (s, φ) ∈ liftAnnulus k R κ := by
      have hc : Continuous fun s : ℝ => k * Real.exp (-s) := by fun_prop
      have he : k * Real.exp (-x) = k * √(z.1 ^ 2 + z.2 ^ 2) := by rw [hx, exp_logPolar hr]
      have h4 : R < k * Real.exp (-x) := by
        rw [he]
        have := (div_lt_iff₀ hk).mp h2
        linarith
      have h5 : k * Real.exp (-x) < κ := by
        rw [he]
        have := (lt_div_iff₀ hk).mp h3
        linarith
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h4), hc.continuousAt.eventually (gt_mem_nhds h5)] with s h6 h7
      exact ⟨(logPolar_mem hk hR hz).1, le_of_lt h6, le_of_lt h7⟩
    have d2 : HasDerivAt (fun s : ℝ => u (centrePolar a θ0 (s, φ))) (G 1 (logPolar z)) x := by
      have h := (g1 (logPolar z) (logPolar_mem hk hR hz)).comp_hasDerivWithinAt x (hline.hasDerivWithinAt (s := {s | (s, φ) ∈ liftAnnulus k R κ}))
        fun s hs => hs
      have h' : HasDerivAt (fun s : ℝ => G 0 (s, φ)) (G 1 (logPolar z)) x :=
        (h.hasDerivAt hnear).congr_deriv (by simp [realCoordinateDifferential])
      exact h'.congr_of_eventuallyEq (hnear.mono fun s hs => (g0 (s, φ) hs).symm)
    have heq := d2.unique d1
    have e1 : -Real.exp (-x) * Real.cos φ = -z.1 := by
      have h := congrArg Prod.fst (centrePolar_logPolar a θ0 hr)
      simp only [centrePolar] at h
      linarith
    have e2 : -Real.exp (-x) * Real.sin φ = -z.2 := by
      have h := congrArg Prod.snd (centrePolar_logPolar a θ0 hr)
      simp only [centrePolar] at h
      linarith
    rw [e1, e2] at heq
    have hsplit : fderiv ℝ u (a + z.1, θ0 + z.2) (-z.1, -z.2) =
        -(z.1 * fderiv ℝ u (a + z.1, θ0 + z.2) (1, 0) + z.2 * fderiv ℝ u (a + z.1, θ0 + z.2) (0, 1)) := by
      have : ((-z.1, -z.2) : ℝ × ℝ) = (-z.1) • ((1 : ℝ), (0 : ℝ)) + (-z.2) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have r1 := (radialD_eventually (a := a) (by change a < a + z.1; linarith) hu2).self_of_nhds
    have r2 := (angularD_eventually hu2).self_of_nhds
    simp only [D, flatRadial]
    rw [heq, hsplit, r1, r2, neg_neg]
  have hsub : halfAnnulus (R / k) S0 ⊆ halfAnnulus (R / k) (κ / k) := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hS.le⟩
  refine ⟨D, hG0.mono hsub, hD.mono hsub, fun _ _ _ => rfl, fun z hz hzr => ?_⟩
  have hzκ : √(z.1 ^ 2 + z.2 ^ 2) < κ / k := hz.2.2.trans_lt hS
  rcases lt_or_eq_of_le hz.1 with h0 | h0
  · exact hint z h0 hzr hzκ
  -- boundary points, by continuity
  obtain ⟨S', hS', hS'z⟩ := exists_between hzr
  have hreg' := hasCutTraces_of_regular (a := a) (c := θ0) (S0 := κ / k) (hSh.trans hS') (u := u) fun w hw =>
    hreg w ⟨hw.1, hS'.le.trans hw.2.1, hw.2.2⟩ (hS'.trans_le hw.2.1)
  have hc : Tendsto (fun s : ℝ => (s, z.2)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => (s, z.2) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [show ((0 : ℝ), z.2) = z from Prod.ext h0 rfl] at h
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ S' < √(s ^ 2 + z.2 ^ 2) ∧ √(s ^ 2 + z.2 ^ 2) < κ / k := by
    refine Eventually.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) ?_
    exact (hc.eventually (hrc.continuousAt.eventually (lt_mem_nhds hS'z))).and
      (hc.eventually (hrc.continuousAt.eventually (gt_mem_nhds hzκ)))
  have hzbig : z ∈ halfAnnulus S' (κ / k) := ⟨hz.1, hS'z.le, hzκ.le⟩
  have t1 : Tendsto (fun s : ℝ => D (s, z.2)) (𝓝[>] 0) (𝓝 (D z)) :=
    (hD z (hsub hz)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc, hev.mono fun s hs =>
      ⟨le_of_lt hs.1, hS'.le.trans hs.2.1.le, hs.2.2.le⟩⟩)
  have t2 : Tendsto (fun s : ℝ => flatRadial a θ0 u (s, z.2)) (𝓝[>] 0) (𝓝 (flatRadial a θ0 u z)) :=
    (hreg'.radial_cont z hzbig).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc, hev.mono fun s hs =>
      ⟨le_of_lt hs.1, hs.2.1.le, hs.2.2.le⟩⟩)
  exact tendsto_nhds_unique (t1.congr' (hev.mono fun s hs => hint (s, z.2) hs.1 (hS'.trans hs.2.1) hs.2.2)) t2

/-- Exponential convergence at the end implies `u_t → 0`. -/
theorem end_radialD_tendsto {α : ℝ≥0} {δ a S c M : ℝ} {u w : ℝ × ℝ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hu : ∀ p : ℝ × ℝ, S ≤ p.1 → u p = c + Real.exp (-δ * p.1) * w p) (h : PatchC2Bound α {p | S ≤ p.1} w M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD a u p| ≤ ε := by
  obtain ⟨G, ⟨g0, g1, -, -⟩, hb, -⟩ := h
  have hlim : Tendsto (fun t : ℝ => Real.exp (-δ * t) * (2 * M)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => -δ * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
    simpa using (Real.tendsto_exp_atBot.comp h).mul_const (2 * M)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max T (max S a + 1), fun p hp => ?_⟩
  have hp1 : T ≤ p.1 := (le_max_left _ _).trans hp
  have hp2 : max S a + 1 ≤ p.1 := (le_max_right _ _).trans hp
  have hS := le_max_left S a
  have ha := le_max_right S a
  have hmem : p ∈ {p : ℝ × ℝ | S ≤ p.1} := by
    change S ≤ p.1
    linarith
  have hnear : ∀ᶠ t in 𝓝 p.1, (t, p.2) ∈ {p : ℝ × ℝ | S ≤ p.1} :=
    (lt_mem_nhds (show S < p.1 by linarith)).mono fun t ht => le_of_lt ht
  have hw : HasDerivAt (fun t => w (t, p.2)) (G 1 p) p.1 := by
    have h := (g1 p hmem).comp_hasDerivWithinAt p.1 ((line_t p).hasDerivWithinAt (s := {t | (t, p.2) ∈ {p : ℝ × ℝ | S ≤ p.1}}))
      fun s hs => hs
    have h' : HasDerivAt (fun t : ℝ => G 0 (t, p.2)) (G 1 p) p.1 :=
      (h.hasDerivAt hnear).congr_deriv (by simp [realCoordinateDifferential])
    exact h'.congr_of_eventuallyEq (hnear.mono fun s hs => (g0 (s, p.2) hs).symm)
  have hex : HasDerivAt (fun t : ℝ => Real.exp (-δ * t)) (Real.exp (-δ * p.1) * (-δ)) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul (-δ)).exp
  have hd : HasDerivAt (fun t => u (t, p.2)) (Real.exp (-δ * p.1) * (-δ) * w p + Real.exp (-δ * p.1) * G 1 p) p.1 :=
    ((hex.mul hw).const_add c).congr_of_eventuallyEq (hnear.mono fun t ht => hu (t, p.2) ht)
  rw [radialD_eq (by linarith), hd.deriv]
  have b1 : |G 1 p| ≤ M := hb p hmem 1
  have b0 : |w p| ≤ M := by
    rw [← g0 p hmem]
    exact hb p hmem 0
  have e : Real.exp (-δ * p.1) * (-δ) * w p + Real.exp (-δ * p.1) * G 1 p = Real.exp (-δ * p.1) * (G 1 p - δ * w p) := by ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (hT p.1 hp1).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hδ]
  have := mul_le_mul hδ1 b0 (abs_nonneg _) zero_le_one
  linarith


end Steklov.Realization.Analytic
