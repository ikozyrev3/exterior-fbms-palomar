module

public import SteklovLean.Realization.Analytic.FilledFieldSum
public import SteklovLean.Realization.Analytic.FullPoleRadial
public import SteklovLean.Realization.Analytic.SheetMembers

@[expose] public section

/-! For lem:sheet and (eq:monopole): the monopole at a full centre `(t₀, c)`. It is
`Ω(t₀)⁻¹ (Ω ψ log ρ (1 - V(t₀) ρ²/4) - u)`, where `ρ` is the distance in the coordinates `(t, θ)` and `u` is the solution of
lem:filled for the residual of the first term. It does not depend on a cut radius. -/

noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_cc10887d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `u` solves the equation with source `g` on the filled sheet without the closed disks of radii `Sh j` (in `(t, θ)`) around
the centres `(τ j, c j)`, up to the boundary with the Neumann condition, is bounded at the end and has `u_t → 0` there. The
centres may be half (`τ j = a`) or full. -/
structure IsPuncturedField {ι : Type*} {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (τ c Sh : ι → ℝ) (u g : ℝ × ℝ → ℝ) :
    Prop where
  regular : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, Sh j < holeDist (τ j) (c j) p) → RegularAt (filledDoublingA d) u p
  source : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, Sh j < holeDist (τ j) (c j) p) →
    ContinuousWithinAt g {q | filledDoublingA d ≤ q.1} p
  equation : ∀ p : ℝ × ℝ, filledDoublingA d < p.1 → (∀ j, Sh j < holeDist (τ j) (c j) p) →
    (filledDoublingScale d p.1) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p = g p
  neumann : ∀ θ, (∀ j, Sh j < holeDist (τ j) (c j) (filledDoublingA d, θ)) →
    radialD (filledDoublingA d) u (filledDoublingA d, θ) = 0
  periodic : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)
  bounded : ∃ T M : ℝ, ∀ p : ℝ × ℝ, T ≤ p.1 → |u p| ≤ M
  decay : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD (filledDoublingA d) u p| ≤ ε

/-- The seed as a function of `q = ρ²`. -/
def poleProfile (r0 κ q : ℝ) : ℝ := poleCut r0 0 q * (Real.log q / 2 * (1 - κ * q))

def poleProfile1 (r0 κ q : ℝ) : ℝ :=
  poleCut r0 1 q * (Real.log q / 2 * (1 - κ * q)) + poleCut r0 0 q * ((1 - κ * q) / (2 * q) - κ / 2 * Real.log q)

def poleProfile2 (r0 κ q : ℝ) : ℝ :=
  poleCut r0 2 q * (Real.log q / 2 * (1 - κ * q)) + 2 * poleCut r0 1 q * ((1 - κ * q) / (2 * q) - κ / 2 * Real.log q) +
    poleCut r0 0 q * (-1 / (2 * q ^ 2) - κ / (2 * q))

section
variable {r0 κ q : ℝ}

theorem poleProfile_hasDerivAt (hq : 0 < q) : HasDerivAt (poleProfile r0 κ) (poleProfile1 r0 κ q) q := by
  have h1 : HasDerivAt (fun q => 1 - κ * q) (-κ) q := by
    simpa using ((hasDerivAt_id q).const_mul κ).const_sub 1
  refine ((poleCut_hasDerivAt 0 q).mul (((Real.hasDerivAt_log hq.ne').div_const 2).mul h1)).congr_deriv ?_
  unfold poleProfile1
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem poleProfile1_hasDerivAt (hq : 0 < q) : HasDerivAt (poleProfile1 r0 κ) (poleProfile2 r0 κ q) q := by
  have h1 : HasDerivAt (fun q => 1 - κ * q) (-κ) q := by
    simpa using ((hasDerivAt_id q).const_mul κ).const_sub 1
  have h2 : HasDerivAt (fun q : ℝ => 2 * q) 2 q := by simpa using (hasDerivAt_id q).const_mul 2
  have h3 := (h1.div h2 (by positivity)).sub ((Real.hasDerivAt_log hq.ne').const_mul (κ / 2))
  refine (((poleCut_hasDerivAt 1 q).mul (((Real.hasDerivAt_log hq.ne').div_const 2).mul h1)).add
    ((poleCut_hasDerivAt 0 q).mul h3)).congr_deriv ?_
  unfold poleProfile2
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

theorem poleProfile_contDiffAt (hq : 0 < q) : ContDiffAt ℝ 2 (poleProfile r0 κ) q := by
  have h1 : ContDiffAt ℝ 2 (poleCut r0 0) q := ((poleCut_contDiff 0).of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ 2 Real.log q := Real.contDiffAt_log.mpr hq.ne'
  unfold poleProfile
  fun_prop

/-- The residual in terms of the profile. -/
theorem poleProfile_residual (t0 t : ℝ) (hq : 0 < q) :
    4 * poleProfile1 r0 (polePotential t0 / 4) q + 4 * q * poleProfile2 r0 (polePotential t0 / 4) q +
      polePotential t * poleProfile r0 (polePotential t0 / 4) q = poleResidual r0 t0 t (√q) := by
  unfold poleResidual poleProfile poleProfile1 poleProfile2 poleAnnular0 poleAnnular1 poleLog
  rw [Real.sq_sqrt hq.le, Real.log_sqrt hq.le]
  field_simp
  ring

/-- The Laplacian of a radial function, along the coordinate lines. -/
theorem radial_second_derivatives {Φ Φ1 : ℝ → ℝ} {Φ2 x y : ℝ} (hq : 0 < x ^ 2 + y ^ 2)
    (h1 : ∀ q, 0 < q → HasDerivAt Φ (Φ1 q) q) (h2 : HasDerivAt Φ1 Φ2 (x ^ 2 + y ^ 2)) :
    deriv (fun s => deriv (fun r => Φ (r ^ 2 + y ^ 2)) s) x = 2 * Φ1 (x ^ 2 + y ^ 2) + 4 * x ^ 2 * Φ2 := by
  have hl (s : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2 + y ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (y ^ 2)
  have hev : ∀ᶠ s in 𝓝 x, 0 < s ^ 2 + y ^ 2 :=
    (by fun_prop : ContinuousAt (fun s : ℝ => s ^ 2 + y ^ 2) x).eventually (lt_mem_nhds hq)
  have he : (fun s => deriv (fun r => Φ (r ^ 2 + y ^ 2)) s) =ᶠ[𝓝 x] fun s => Φ1 (s ^ 2 + y ^ 2) * (2 * s) := by
    filter_upwards [hev] with s hs
    exact ((h1 _ hs).comp s (hl s)).deriv
  rw [he.deriv_eq]
  have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  refine ((h2.comp x (hl x)).mul h3).deriv.trans ?_
  simp only [Function.comp_apply]
  ring

end

theorem centreDist_sheetJetPoint {a : ℝ} (t0 c : ℝ) {y : ℝ × ℝ} (hy : a ≤ y.1) :
    centreDist t0 c (sheetJetPoint a y) = holeDist t0 c y := by
  unfold centreDist holeDist sheetJetPoint
  simp only
  rw [halfLineRetraction_eq hy, ← AddCircle.coe_sub, ← abs_wrap_eq_norm, sq_abs]

/-- The seed of the monopole at `(t₀, c)`, in the unconjugated equation. -/
def poleSeed (r0 t0 c : ℝ) (p : ℝ × ℝ) : ℝ := poleProfile r0 (polePotential t0 / 4) (holeDist t0 c p ^ 2)

section
variable {r0 t0 c : ℝ} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2)
include hr0

theorem poleSeed_zero {p : ℝ × ℝ} (hp : 2 * r0 < holeDist t0 c p) : poleSeed r0 t0 c =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(continuous_holeDist t0 c).continuousAt.eventually (lt_mem_nhds hp)] with q hq
  unfold poleSeed poleProfile
  rw [poleCut_outer hr0 0 (two_mul_sq_lt hr0 (hq.trans_le (le_abs_self _))), zero_mul]

omit hr0 in
theorem poleSeed_eventually {p : ℝ × ℝ} (hw : |wrap (p.2 - c)| < Real.pi) : ∃ c' : ℝ,
    holeDist t0 c p ^ 2 = (p.1 - t0) ^ 2 + (p.2 - c') ^ 2 ∧
    poleSeed r0 t0 c =ᶠ[𝓝 p] fun q => poleProfile r0 (polePotential t0 / 4) ((q.1 - t0) ^ 2 + (q.2 - c') ^ 2) := by
  have h := (by fun_prop : ContinuousAt (fun q : ℝ × ℝ => q.2 - c) p).eventually (wrap_eventually hw)
  have he : ∀ᶠ q in 𝓝 p, holeDist t0 c q ^ 2 = (q.1 - t0) ^ 2 +
      (q.2 - (c + 2 * Real.pi * round ((p.2 - c) / (2 * Real.pi)))) ^ 2 := by
    filter_upwards [h] with q hq
    unfold holeDist
    rw [Real.sq_sqrt (by positivity), hq]
    ring
  exact ⟨_, he.self_of_nhds, he.mono fun q hq => by unfold poleSeed; rw [hq]⟩

include hr1

theorem poleSeed_contDiffAt {p : ℝ × ℝ} (hp : 0 < holeDist t0 c p) : ContDiffAt ℝ 2 (poleSeed r0 t0 c) p := by
  rcases lt_or_ge (2 * r0) (holeDist t0 c p) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (poleSeed_zero hr0 h)
  · obtain ⟨c', h1, h2⟩ := poleSeed_eventually (r0 := r0) (t0 := t0) (c := c) (p := p)
      ((abs_wrap_le_holeDist t0 c p).trans_lt (by linarith [Real.pi_gt_three]))
    refine ContDiffAt.congr_of_eventuallyEq ?_ h2
    have h3 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (q.1 - t0) ^ 2 + (q.2 - c') ^ 2) p := by fun_prop
    exact (poleProfile_contDiffAt (by rw [← h1]; positivity)).comp p h3

/-- The equation for the seed. -/
theorem poleSeed_jacobi {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {p : ℝ × ℝ} (hp : 0 < holeDist t0 c p) :
    (filledDoublingScale d p.1) ^ 2 * filledDoublingNativeScalarJacobi hd0 hd (poleSeed r0 t0 c) p =
      poleResidual r0 t0 p.1 (holeDist t0 c p) := by
  have hs := poleSeed_contDiffAt hr0 hr1 hp
  rcases lt_or_ge (2 * r0) (holeDist t0 c p) with h | h
  · rw [filledDoublingNativeScalarJacobi_congr_nhds hd0 hd p (poleSeed_zero hr0 h) hs contDiffAt_const,
      filledDoublingNativeScalarJacobi_eq_cylinder hd0 hd p contDiffAt_const, poleResidual_outer hr0 _ _ h]
    simp [rotationalCylinderJacobi]
  · obtain ⟨c', h1, h2⟩ := poleSeed_eventually (r0 := r0) (t0 := t0) (c := c) (p := p)
      ((abs_wrap_le_holeDist t0 c p).trans_lt (by linarith [Real.pi_gt_three]))
    have hv := hs.congr_of_eventuallyEq h2.symm
    have hq : 0 < (p.1 - t0) ^ 2 + (p.2 - c') ^ 2 := by rw [← h1]; positivity
    rw [filledDoublingNativeScalarJacobi_congr_nhds hd0 hd p h2 hs hv,
      filledDoublingNativeScalarJacobi_eq_cylinder hd0 hd p hv, ← Real.sqrt_sq hp.le, h1, ← poleProfile_residual t0 p.1 hq]
    set Φ := poleProfile r0 (polePotential t0 / 4) with hΦ
    have e1 : deriv (fun s => deriv (fun r => Φ ((r - t0) ^ 2 + (p.2 - c') ^ 2)) s) p.1 =
        2 * poleProfile1 r0 (polePotential t0 / 4) ((p.1 - t0) ^ 2 + (p.2 - c') ^ 2) +
          4 * (p.1 - t0) ^ 2 * poleProfile2 r0 (polePotential t0 / 4) ((p.1 - t0) ^ 2 + (p.2 - c') ^ 2) := by
      have e0 : (fun s => deriv (fun r => Φ ((r - t0) ^ 2 + (p.2 - c') ^ 2)) s) =
          fun s => (fun x => deriv (fun r => Φ (r ^ 2 + (p.2 - c') ^ 2)) x) (s - t0) :=
        funext fun s => deriv_comp_sub_const (f := fun r => Φ (r ^ 2 + (p.2 - c') ^ 2)) t0 s
      rw [e0, deriv_comp_sub_const (f := fun x => deriv (fun r => Φ (r ^ 2 + (p.2 - c') ^ 2)) x)]
      exact radial_second_derivatives hq (fun q hq => poleProfile_hasDerivAt hq) (poleProfile1_hasDerivAt hq)
    have hq' : 0 < (p.2 - c') ^ 2 + (p.1 - t0) ^ 2 := by rwa [add_comm]
    have e2 : deriv (fun s => deriv (fun r => Φ ((p.1 - t0) ^ 2 + (r - c') ^ 2)) s) p.2 =
        2 * poleProfile1 r0 (polePotential t0 / 4) ((p.1 - t0) ^ 2 + (p.2 - c') ^ 2) +
          4 * (p.2 - c') ^ 2 * poleProfile2 r0 (polePotential t0 / 4) ((p.1 - t0) ^ 2 + (p.2 - c') ^ 2) := by
      have e0 : (fun s => deriv (fun r => Φ ((p.1 - t0) ^ 2 + (r - c') ^ 2)) s) =
          fun s => (fun x => deriv (fun r => Φ (r ^ 2 + (p.1 - t0) ^ 2)) x) (s - c') := by
        funext s
        simp only [add_comm ((p.1 - t0) ^ 2)]
        exact deriv_comp_sub_const (f := fun r => Φ (r ^ 2 + (p.1 - t0) ^ 2)) c' s
      rw [e0, deriv_comp_sub_const (f := fun x => deriv (fun r => Φ (r ^ 2 + (p.1 - t0) ^ 2)) x),
        add_comm ((p.1 - t0) ^ 2)]
      exact radial_second_derivatives hq' (fun q hq => poleProfile_hasDerivAt hq) (poleProfile1_hasDerivAt hq')
    unfold rotationalCylinderJacobi
    simp only
    rw [e1, e2]
    unfold polePotential
    ring

end

section
variable {d δ : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ)
  (hδ1 : δ < 1) (r0 t0 c : ℝ) (G : FilledCylinderSource (filledDoublingA d) α)

/-- The monopole at the full centre `(t₀, c)`, for a source `G` equal to the weighted residual of the seed. -/
def fullPoleField (p : ℝ × ℝ) : ℝ :=
  (filledDoublingArticleOmega d (t0, 0))⁻¹ *
    (filledDoublingArticleOmega d p * poleSeed r0 t0 c p - farSourceField hd0 hd hα hα1 hδ hδ1 G p) + 0

variable {r0 t0 c G} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2) (ht0 : 2 * r0 < t0 - filledDoublingA d)
  (hG : ∀ p, values G p = Real.exp (δ * p.1.val) * poleResidual r0 t0 p.1.val (centreDist t0 c p))
include hr0 hr1 ht0 hG

/-- **The monopole at a full centre** solves the homogeneous equation away from the centre, with the Neumann condition. -/
theorem fullPoleField_isPuncturedField :
    IsPuncturedField hd0.le hd (fun _ : Unit => t0) (fun _ => c) (fun _ => 0)
      (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G) (fun _ => 0) := by
  set b := (filledDoublingArticleOmega d (t0, 0))⁻¹ with hb
  set far := farSourceField hd0 hd hα hα1 hδ hδ1 G with hfar
  have hfs := farSourceField_isSheetField hd0 hd hα hα1 hδ hδ1 G (fun e : Empty => (e.elim : ℝ)) 0
    (le_refl (filledDoublingA d))
  have hff : IsFilledField hd0.le hd far _ := correction_isFilledField hd0.le hd hα hα1.le hδ hδ1.le _ _
    (filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 G).2.2.1 hfs
  have hΩ (p : ℝ × ℝ) : ContDiffAt ℝ 2 (filledDoublingArticleOmega d) p :=
    ((contDiff_filledDoublingArticleOmega hd0.le hd).of_le (by simp)).contDiffAt
  have hmain {p : ℝ × ℝ} (hp : 0 < holeDist t0 c p) :
      ContDiffAt ℝ 2 (fun q => filledDoublingArticleOmega d q * poleSeed r0 t0 c q) p :=
    (hΩ p).mul (poleSeed_contDiffAt hr0 hr1 hp)
  have hz {p : ℝ × ℝ} : RegularAt (filledDoublingA d) (fun _ => (0 : ℝ)) p := by
    have hc : ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) p := contDiffAt_const
    exact ⟨continuousWithinAt_const, by unfold radialD; simpa using continuousWithinAt_const,
      by unfold angularD; simpa using continuousWithinAt_const, fun _ => hc,
      Eventually.of_forall fun q => ⟨differentiableWithinAt_const _, differentiableAt_const _⟩⟩
  have hreg {p : ℝ × ℝ} (hpa : filledDoublingA d ≤ p.1) (hp : 0 < holeDist t0 c p) :
      RegularAt (filledDoublingA d) (fun q => filledDoublingArticleOmega d q * poleSeed r0 t0 c q - far q) p :=
    regularAt_sub_correction hd0.le hd hα1.le hδ.le hδ1.le _ _ hpa (hmain hp)
  have hrad {p : ℝ × ℝ} (hpa : filledDoublingA d ≤ p.1) (hp : 2 * r0 < holeDist t0 c p) :
      radialD (filledDoublingA d) (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G) p =
        -b * radialD (filledDoublingA d) far p := by
    have hl : (fun t => fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G (t, p.2)) =ᶠ[𝓝[Ici (filledDoublingA d)] p.1]
        fun t => -b * far (t, p.2) := by
      have h1 := (by fun_prop : ContinuousAt (fun t : ℝ => (t, p.2)) p.1).eventually (poleSeed_zero hr0 hp)
      filter_upwards [nhdsWithin_le_nhds h1] with t ht
      unfold fullPoleField
      rw [ht]
      ring
    unfold radialD
    rw [hl.derivWithin_eq (hl.self_of_nhdsWithin hpa)]
    exact (((hff.regular hpa).lines.self_of_nhdsWithin hpa).1.hasDerivWithinAt.const_mul (-b)).derivWithin
      (uniqueDiffOn_Ici _ p.1 hpa)
  have hfarhole {p : ℝ × ℝ} (hp : 2 * r0 < |p.1 - t0|) : 2 * r0 < holeDist t0 c p := hp.trans_le (abs_height_le_holeDist t0 c p)
  refine ⟨fun p hpa hp => (hreg hpa (hp ())).combination hpa b hz, fun p _ _ => continuousWithinAt_const, fun p hpa hp => ?_,
    fun θ _ => ?_, fun t θ => ?_, ⟨t0 + 1, ?_⟩, fun ε hε => ?_⟩
  · have hp0 := hp ()
    have hs := poleSeed_contDiffAt (t0 := t0) (c := c) hr0 hr1 hp0
    have hcf := (hff.regular hpa.le).interior hpa
    have hk := (filledDoublingScale_pos_all hd0.le hd p.1).ne'
    have h1 : filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
        (fun q => filledDoublingArticleOmega d q * poleSeed r0 t0 c q) p =
        filledDoublingNativeGlobalConjugatedJacobi hd0.le hd far p := by
      have e1 := filledDoublingNativeGlobalConjugatedJacobi_omega_mul hd0.le hd (poleSeed r0 t0 c) p
      have e2 := poleSeed_jacobi (t0 := t0) (c := c) hr0 hr1 hd0.le hd hp0
      have e3 := hff.field.equation p hpa fun j => j.elim
      have ht : (sheetJetPoint (filledDoublingA d) p).1.val = p.1 := halfLineRetraction_eq hpa.le
      rw [hG, centreDist_sheetJetPoint t0 c hpa.le, ht, filledNativeToCylinderFactor_eq hd0.le hd p.1 p.2] at e3
      have hexp : Real.exp (-δ * p.1) * Real.exp (δ * p.1) = 1 := by
        rw [← Real.exp_add]; simp
      have hO := (filledDoublingArticleOmega_pos hd0.le hd p).ne'
      have hk2 := pow_ne_zero 2 hk
      refine mul_left_cancel₀ hk2 ?_
      rw [e1, e3, ← e2]
      have e4 (R : ℝ) : Real.exp (-δ * p.1) * (Real.exp (δ * p.1) * R) = R := by rw [← mul_assoc, hexp, one_mul]
      rw [e4]
      field_simp
    have h2 := nativeGlobalJacobi_sub_homogeneous hd0.le hd p (hmain hp0) hcf h1
    have hu := (hreg hpa.le hp0).interior hpa
    have h3 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0.le hd p hu
    have h4 : filledDoublingNativeGlobalConjugatedJacobi hd0.le hd (fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G) p =
        b * filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
          (fun q => filledDoublingArticleOmega d q * poleSeed r0 t0 c q - far q) p := by
      have h5 := filledDoublingNativeGlobalConjugatedJacobi_formula hd0.le hd p (contDiffAt_const (c := b) |>.mul hu)
      have e : fullPoleField hd0 hd hα hα1 hδ hδ1 r0 t0 c G = fun q => b *
          (filledDoublingArticleOmega d q * poleSeed r0 t0 c q - far q) := funext fun q => add_zero _
      rw [e]
      refine mul_left_cancel₀ (pow_ne_zero 2 hk) ?_
      rw [h5, mul_left_comm (filledDoublingScale d p.1 ^ 2), show (filledDoublingScale d p.1) ^ 2 *
        filledDoublingNativeGlobalConjugatedJacobi hd0.le hd
          (fun q => filledDoublingArticleOmega d q * poleSeed r0 t0 c q - far q) p = _ from h3]
      simp only [deriv_const_mul_field]
      ring
    rw [h4, h2, mul_zero, mul_zero]
  · have h1 : 2 * r0 < holeDist t0 c (filledDoublingA d, θ) := hfarhole (by
      rw [abs_sub_comm]; exact ht0.trans_le (le_abs_self _))
    rw [hrad (p := (filledDoublingA d, θ)) le_rfl h1, hff.field.neumann θ fun j => j.elim, mul_zero]
  · have h1 := hff.field.periodic t θ
    have h2 : holeDist t0 c (t, θ + 2 * Real.pi) = holeDist t0 c (t, θ) := by
      simpa using holeDist_shift t0 c t θ 1
    have h3 : filledDoublingArticleOmega d (t, θ + 2 * Real.pi) = filledDoublingArticleOmega d (t, θ) := by
      rw [filledDoublingArticleOmega_eq_exp_globalLogWeight hd0.le hd,
        filledDoublingArticleOmega_eq_exp_globalLogWeight hd0.le hd (t, θ)]
    change b * (filledDoublingArticleOmega d (t, θ + 2 * Real.pi) * poleSeed r0 t0 c (t, θ + 2 * Real.pi) -
      far (t, θ + 2 * Real.pi)) + 0 = b * (filledDoublingArticleOmega d (t, θ) * poleSeed r0 t0 c (t, θ) - far (t, θ)) + 0
    unfold poleSeed
    rw [h1, h2, h3]
  · obtain ⟨M, hM⟩ := hff.field.bounded
    refine ⟨|b| * M, fun p hp => ?_⟩
    have h1 := (poleSeed_zero (t0 := t0) (c := c) hr0 (hfarhole (p := p)
      (by rw [abs_of_nonneg (by linarith)]; linarith))).self_of_nhds
    unfold fullPoleField
    rw [h1, mul_zero, zero_sub, add_zero, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hM p (by linarith)) (abs_nonneg _)
  · obtain ⟨T, hT⟩ := hff.decay (ε / (|b| + 1)) (by positivity)
    refine ⟨max T (t0 + 1), fun p hp => ?_⟩
    have h1 : t0 + 1 ≤ p.1 := (le_max_right _ _).trans hp
    rw [hrad (by linarith) (hfarhole (by rw [abs_of_nonneg (by linarith)]; linarith)), abs_mul, abs_neg]
    have h2 := hT p ((le_max_left _ _).trans hp)
    calc |b| * |radialD (filledDoublingA d) far p| ≤ (|b| + 1) * (ε / (|b| + 1)) :=
          mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
      _ = ε := by field_simp

end


end Steklov.Realization.Analytic
