module

public import SteklovLean.Realization.Analytic.SheetDisplacement

@[expose] public section

/-! **lem:uniformgeometry (1), through order three.** On the patches of unit size around `(t₀, θ₀)` the critical catenoid divided by `λ(t₀)` and its unit normal are bounded
in `C³`, uniformly in `0 < c < 1` and in all `t₀`, `θ₀`. The rescaled patches form a smooth family over the compact set of the parameters
`(tanh t₀, 1 / cosh t₀, cos θ₀, sin θ₀)`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false

/-- The slices of a smooth family over a compact set of parameters are uniformly bounded. -/
theorem family_bound {P X H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Φ : P × X → H} {W : Set (P × X)} (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) {K : Set (P × X)} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p x, (p, x) ∈ K → ContDiffAt ℝ 3 (fun y => Φ (p, y)) x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y => Φ (p, y)) x‖ ≤ C := by
  obtain ⟨C, hC, main⟩ := vanishing_family (Ψ := fun z : ℝ × (P × X) => z.1 • Φ z.2) (W := Prod.snd ⁻¹' W) (hW.preimage continuous_snd)
    (contDiff_fst.contDiffOn.smul (hΦ.comp contDiff_snd.contDiffOn fun _ h => h)) (fun _ => zero_smul _ _) hK (fun z hz => hKW hz.2) 3
  refine ⟨6 * C * 1 ^ 3, by positivity, fun p x hx => ?_⟩
  obtain ⟨s1, s2⟩ := main 1 ⟨zero_le_one, le_rfl⟩ (p, x) hx
  simp only [one_smul, mul_one] at s1 s2
  refine comp_jet (g := Φ) (f := fun y => (p, y)) (s1.of_le (by simp)) (contDiffAt_const.prodMk contDiffAt_id) le_rfl s2 fun j h1 hj => ?_
  have e : iteratedFDeriv ℝ j (fun y : X => (p, y)) x = _ := iteratedFDeriv_prodMk (contDiffAt_const (c := p)) (contDiffAt_id (𝕜 := ℝ) (n := j)) le_rfl
  rw [e, ContinuousMultilinearMap.opNorm_prod, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
  refine max_le zero_le_one ?_
  have h := (LinearIsometry.id (R := ℝ) (E := X)).norm_iteratedFDeriv_comp_left (f := fun y : X => y) (x := x) (n := j) contDiffAt_id (i := j) le_rfl
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · obtain rfl : j = 1 := by omega
    rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ id x‖ ≤ 1
    rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (id : X → X) = fun _ => ContinuousLinearMap.id ℝ X := funext fun _ => fderiv_id
    rw [e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one

/-- The rescaled patch, `p = (tanh t₀, 1 / cosh t₀, cos θ₀, sin θ₀)`. -/
def patchPos (z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ExteriorAmbient :=
  let g := Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1
  WithLp.toLp 2 ![g * (z.1.2.2.1 * Real.cos z.2.2 - z.1.2.2.2 * Real.sin z.2.2), g * (z.1.2.2.2 * Real.cos z.2.2 + z.1.2.2.1 * Real.sin z.2.2), z.1.2.1 * z.2.1]

def patchNor (z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ExteriorAmbient :=
  let g := (Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1)⁻¹
  WithLp.toLp 2 ![-(z.1.2.1 * g) * (z.1.2.2.1 * Real.cos z.2.2 - z.1.2.2.2 * Real.sin z.2.2), -(z.1.2.1 * g) * (z.1.2.2.2 * Real.cos z.2.2 + z.1.2.2.1 * Real.sin z.2.2),
    (Real.sinh z.2.1 + z.1.1 * Real.cosh z.2.1) * g]

def patchPar (t θ : ℝ) : ℝ × ℝ × ℝ × ℝ := (Real.tanh t, (Real.cosh t)⁻¹, Real.cos θ, Real.sin θ)

theorem cosh_split (t s : ℝ) : Real.cosh (t + s) = Real.cosh t * (Real.cosh s + Real.tanh t * Real.sinh s) := by
  have := (Real.cosh_pos t).ne'
  rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh]; field_simp

theorem annulus_patch {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) (x : ℝ × ℝ) :
    annulusPosition c (t + x.1) (θ + x.2) = annulusRadius c t • patchPos (patchPar t θ, x) + WithLp.toLp 2 ![0, 0, annulusHeight c t] := by
  have h := (Real.cosh_pos t).ne'
  ext i
  fin_cases i
  · simp [annulusPosition, annulusCoordinates, patchPos, patchPar, annulusRadius, cosh_split, Real.cos_add]; ring
  · simp [annulusPosition, annulusCoordinates, patchPos, patchPar, annulusRadius, cosh_split, Real.sin_add]; ring
  · simp [annulusPosition, annulusCoordinates, patchPos, patchPar, annulusRadius, annulusHeight]; field_simp; ring

theorem normal_patch (t θ : ℝ) (x : ℝ × ℝ) : annulusNormal (t + x.1) (θ + x.2) = patchNor (patchPar t θ, x) := by
  have h := (Real.cosh_pos t).ne'
  have h2 : Real.cosh x.1 + Real.tanh t * Real.sinh x.1 ≠ 0 := fun e => by
    have := (Real.cosh_pos (t + x.1)).ne'
    rw [cosh_split, e, mul_zero] at this; exact this rfl
  have hs : Real.sinh (t + x.1) = Real.cosh t * (Real.sinh x.1 + Real.tanh t * Real.cosh x.1) := by
    rw [Real.sinh_add, Real.tanh_eq_sinh_div_cosh]; field_simp; ring
  ext i
  fin_cases i
  · simp [annulusNormal, patchNor, patchPar, cosh_split, Real.cos_add]; exact Or.inl (mul_comm _ _)
  · simp [annulusNormal, patchNor, patchPar, cosh_split, Real.sin_add]; exact Or.inl (mul_comm _ _)
  · simp only [annulusNormal, patchNor, patchPar]
    change Real.tanh (t + x.1) = _ * _
    rw [Real.tanh_eq_sinh_div_cosh (t + x.1), hs, cosh_split]; field_simp

/-- **Uniform bounds for the critical catenoid and its normal** on patches of unit size. -/
theorem annulus_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c t θ : ℝ), 0 < c → c < 1 → ∀ x ∈ closedBall (0 : ℝ × ℝ) 1,
    (ContDiffAt ℝ 3 (fun y : ℝ × ℝ => annulusPosition c (t + y.1) (θ + y.2)) x ∧
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y : ℝ × ℝ => (annulusRadius c t)⁻¹ • (annulusPosition c (t + y.1) (θ + y.2) - WithLp.toLp 2 ![0, 0, annulusHeight c t])) x‖ ≤ K) ∧
    ContDiffAt ℝ 3 (fun y : ℝ × ℝ => annulusNormal (t + y.1) (θ + y.2)) x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y : ℝ × ℝ => annulusNormal (t + y.1) (θ + y.2)) x‖ ≤ K := by
  let S : Set ((ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)) := closedBall 0 1 ×ˢ closedBall 0 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let W : Set ((ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)) := {z | Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1 ≠ 0}
  have cg : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1 := by fun_prop
  have oW : IsOpen W := isOpen_ne_fun cg.continuous continuous_const
  have SW : S ⊆ W := fun z hz => by
    have h1 : |z.1.1| ≤ 1 := (norm_fst_le z.1).trans (mem_closedBall_zero_iff.mp hz.1)
    have h2 : |z.1.1 * Real.sinh z.2.1| ≤ |Real.sinh z.2.1| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    have h3 : |Real.sinh z.2.1| < Real.cosh z.2.1 := by
      rw [Real.abs_sinh, ← Real.cosh_abs]; exact Real.sinh_lt_cosh _
    exact (by linarith [neg_abs_le (z.1.1 * Real.sinh z.2.1)] : 0 < Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1).ne'
  have sP : ContDiff ℝ ∞ patchPos := by
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have sN : ContDiffOn ℝ ∞ patchNor W := by
    refine (PiLp.contDiff_toLp (p := 2)).comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    have ci : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => (Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1)⁻¹) W := cg.contDiffOn.inv fun z hz => hz
    fin_cases i
    · exact (((by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.1).contDiffOn.mul ci).neg).mul (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.2.1 * Real.cos z.2.2 - z.1.2.2.2 * Real.sin z.2.2).contDiffOn
    · exact (((by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.1).contDiffOn.mul ci).neg).mul (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.2.2 * Real.cos z.2.2 + z.1.2.2.1 * Real.sin z.2.2).contDiffOn
    · exact (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => Real.sinh z.2.1 + z.1.1 * Real.cosh z.2.1).contDiffOn.mul ci
  obtain ⟨C₁, h1, b1⟩ := family_bound isOpen_univ sP.contDiffOn hS (subset_univ _)
  obtain ⟨C₂, h2, b2⟩ := family_bound oW sN hS SW
  refine ⟨1 + C₁ + C₂, by linarith, fun c t θ hc hc1 x hx => ?_⟩
  have mem : (patchPar t θ, x) ∈ S := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hx⟩
    refine max_le (Real.abs_tanh_lt_one t).le (max_le ?_ (max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)))
    change ‖(Real.cosh t)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg (inv_pos.mpr (Real.cosh_pos t)).le]; exact inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  have l0 := annulusRadius_pos hc hc1 t
  obtain ⟨a1, a2⟩ := b1 _ x mem
  obtain ⟨a3, a4⟩ := b2 _ x mem
  have e1 : (fun y : ℝ × ℝ => (annulusRadius c t)⁻¹ • (annulusPosition c (t + y.1) (θ + y.2) - WithLp.toLp 2 ![0, 0, annulusHeight c t])) = fun y => patchPos (patchPar t θ, y) :=
    funext fun y => by rw [annulus_patch hc hc1, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]
  have e2 : (fun y : ℝ × ℝ => annulusNormal (t + y.1) (θ + y.2)) = fun y => patchNor (patchPar t θ, y) := funext fun y => normal_patch t θ y
  have e3 : (fun y : ℝ × ℝ => annulusPosition c (t + y.1) (θ + y.2)) = fun y => annulusRadius c t • patchPos (patchPar t θ, y) + WithLp.toLp 2 ![0, 0, annulusHeight c t] :=
    funext fun y => annulus_patch hc hc1 t θ y
  rw [e1, e2, e3]
  exact ⟨⟨(a1.const_smul _).add contDiffAt_const, fun j hj => (a2 j hj).trans (by linarith)⟩, a3, fun j hj => (a4 j hj).trans (by linarith)⟩


end Steklov.Realization.Analytic.Jets
