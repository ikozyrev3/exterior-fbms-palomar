module

public import SteklovLean.Realization.Analytic.GraphNeck
public import SteklovLean.Realization.Finite.BridgeCurvatureLemma
public import SteklovLean.Realization.Finite.NearTailCurvature

@[expose] public section

/-! **prop:operator, the matching region.** On the ring `R < r < 4 R` about a centre every graph that is `O(R²)`-close, in the scaled `C^{4,α}` norm, to the
model tail `B ± (a arcosh (r/a) + 𝔥₁ + β·x)` is `O(𝔯)`-close to the catenoid in the neck coordinates `r = a cosh σ`. Hence the operator comparison holds for
the bridge tails, for the plateau graphs and for the interpolations between them. -/
noncomputable section
open Set Metric
open scoped ContDiff ENNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail

/-- The ring point as a complex number. -/
def ringC (a : ℝ) (x : ℝ × ℝ) : ℂ := ⟨a * (Real.cosh x.1 * Real.cos x.2), a * (Real.cosh x.1 * Real.sin x.2)⟩

theorem ringC_eq (a : ℝ) (x : ℝ × ℝ) : ringC a x = ((a * Real.cosh x.1 : ℝ) : ℂ) * (Real.cos x.2 + Real.sin x.2 * Complex.I) := by
  apply Complex.ext <;> simp [ringC, mul_assoc, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem norm_ringC {a : ℝ} (ha : 0 < a) (x : ℝ × ℝ) : ‖ringC a x‖ = a * Real.cosh x.1 := by
  have h := mul_pos ha (Real.cosh_pos x.1)
  rw [ringC_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le, Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I, mul_one]

theorem arg_ringC {a : ℝ} (ha : 0 < a) {x : ℝ × ℝ} (hx : |x.2| < Real.pi / 2) : (ringC a x).arg = x.2 := by
  have h := mul_pos ha (Real.cosh_pos x.1)
  have h2 := abs_lt.mp hx
  rw [ringC_eq, Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_mul_cos_add_sin_mul_I h ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Derivative bounds in the open ring from the scaled norm on the closed ring. -/
theorem ring_derivatives {half : Bool} {R α e : ℝ} (hR : 0 < R) {g : ℂ → ℝ} (m : MemScaledHolder (matchingRing half R) 4 α R g)
    (n : scaledHolderNorm (matchingRing half R) 4 α R g ≤ e) : ContDiffOn ℝ 3 g (ringP half R) ∧ IsOpen (ringP half R) ∧
      ∀ j ≤ 3, ∀ y ∈ ringP half R, R ^ j * ‖iteratedFDeriv ℝ j g y‖ ≤ e := by
  have op : IsOpen (ringP half R) := by
    cases half
    · have : ringP false R = {x : ℂ | R < ‖x‖} ∩ {x | ‖x‖ < 4 * R} := by ext; simp [ringP]
      rw [this]
      exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    · have : ringP true R = ({x : ℂ | R < ‖x‖} ∩ {x | ‖x‖ < 4 * R}) ∩ {x | 0 < x.re} := by ext; simp [ringP, and_assoc]
      rw [this]
      exact ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter (isOpen_lt continuous_const Complex.continuous_re)
  have sub : ringP half R ⊆ matchingRing half R := by
    intro y hy
    have h1 : y ∈ closedAnnulus R (4 * R) := ⟨hy.1.le, hy.2.1.le⟩
    cases half
    · exact h1
    · exact ⟨h1, (hy.2.2 rfl).le⟩
  refine ⟨(m.2.2.2.1.mono sub).of_le (by norm_num), op, fun j hj y hy => ?_⟩
  have nh : matchingRing half R ∈ nhds y := Filter.mem_of_superset (op.mem_nhds hy) sub
  have e1 : iteratedFDerivWithin ℝ j g (matchingRing half R) y = iteratedFDeriv ℝ j g y :=
    iteratedFDerivWithin_eq_iteratedFDeriv (matching_unique half hR) ((m.2.2.2.1.contDiffAt nh).of_le (by exact_mod_cast (by omega : j ≤ 4))) (sub hy)
  have h1 : ENNReal.ofReal (R ^ j) * ENNReal.ofReal ‖iteratedFDerivWithin ℝ j g (matchingRing half R) y‖ ≤ eScaledHolderNorm (matchingRing half R) 4 α R g := by
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (R ^ j) * eSupNormOn (matchingRing half R)
      (iteratedFDerivWithin ℝ j g (matchingRing half R))) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega : j < 4 + 1)))
    exact mul_le_mul_right (le_iSup (fun x : matchingRing half R => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j g (matchingRing half R) x‖) ⟨y, sub hy⟩) _
  rw [← ENNReal.ofReal_mul (by positivity), e1] at h1
  exact ((ENNReal.ofReal_le_iff_le_toReal m.2.2.2.2.ne).mp h1).trans n

/-- The graph of `X` over the ring, in the neck coordinates, composed with `Ξ` at a half centre. -/
def ringSurface (half : Bool) (a : ℝ) (X : ℂ → ℝ) (x : ℝ × ℝ) : ExteriorAmbient :=
  let Z := vec (ringC a x).re (ringC a x).im (X (ringC a x))
  if half then sphereChart Z else Z

theorem ringSurface_eq (half : Bool) (a : ℝ) (X : ℂ → ℝ) : ringSurface half a X = neckGraph half a fun x => X (ringC a x) - a * x.1 := by
  funext x
  have e : vec (ringC a x).re (ringC a x).im (X (ringC a x)) = a • cat x.1 x.2 + (X (ringC a x) - a * x.1) • vec 0 0 1 := by
    simp only [vec, cat, ringC]
    module
  simp only [ringSurface, neckGraph, e]

/-- **The height over the catenoid.** The vertical distance from the catenoid of a graph that is `U R²`-close to the model tail is at most `C 𝔯²`, with three
derivatives in the neck coordinates. -/
theorem ring_height (half : Bool) {K r₀ U : ℝ} (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (α k t η a b c sign R : ℝ) (B : ℝ × ℝ → ℝ) (X : ℂ → ℝ), MiddleGraph half α K r₀ k t η B → 0 < R → 0 < a → a ≤ U * R ^ 2 →
      |b| + |c| ≤ U * R → |sign| = 1 → MemScaledHolder (matchingRing half R) 4 α R (fun x => X x - forcedTail half a b c sign B x) →
      scaledHolderNorm (matchingRing half R) 4 α R (fun x => X x - forcedTail half a b c sign B x) ≤ U * R ^ 2 →
      ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → D ⊆ ball x₀ 1 → a * Real.cosh x₀.1 ≤ ε →
      (∀ x ∈ D, R < a * Real.cosh x.1 ∧ a * Real.cosh x.1 < 4 * R ∧ 0 < sign * x.1 ∧ (half = true → |x.2| < Real.pi / 2)) →
      C3Bound D (C * (a * Real.cosh x₀.1) ^ 2) fun x => X (ringC a x) - a * x.1 := by
  obtain ⟨M₁, hM₁, hf⟩ := foot_jets
  have ha (z : Param × (ℝ × ℝ)) : ContDiffAt ℝ ∞ BridgeCurvature.angle z := by unfold BridgeCurvature.angle; fun_prop
  have hg (z : Param × (ℝ × ℝ)) : ContDiffAt ℝ ∞ growth z := by unfold growth; fun_prop
  have hc (z : Param × (ℝ × ℝ)) := Real.contDiff_cos.contDiffAt.comp z (ha z)
  have hs (z : Param × (ℝ × ℝ)) := Real.contDiff_sin.contDiffAt.comp z (ha z)
  obtain ⟨M₂, hM₂, h₂⟩ := family_jets (f := fun z => growth z * articleBridgeHalfA (BridgeCurvature.angle z)) fun z _ =>
    (hg z).mul (((hc z).neg).sub ((ha z).mul (hs z)))
  obtain ⟨M₃, hM₃, h₃⟩ := family_jets (f := fun z => growth z * Real.cos (BridgeCurvature.angle z)) fun z _ => (hg z).mul (hc z)
  obtain ⟨M₄, hM₄, h₄⟩ := family_jets (f := fun z => growth z * Real.sin (BridgeCurvature.angle z)) fun z _ => (hg z).mul (hs z)
  obtain ⟨M₅, hM₅, h₅⟩ := family_jets (f := fun z => (⟨growth z * Real.cos (BridgeCurvature.angle z), growth z * Real.sin (BridgeCurvature.angle z)⟩ : ℂ))
    fun z _ => Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z (((hg z).mul (hc z)).prodMk ((hg z).mul (hs z)))
  refine ⟨min 1 (r₀ / (2 * M₁)), 6 * (K * M₁ ^ 2) * M₁ ^ 3 + 9 * U * M₂ + 3 * U * (M₃ + M₄) + 6 * (1728 * (9 * U)) * M₅ ^ 3, by positivity, by positivity, ?_⟩
  intro α k t η a b c sign R B X hB hR ha0 haR hbc hsg mX nX x₀ D hx₀ hD hDb hρ hDR
  rcases D.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨contDiffOn_empty, fun _ _ p hp => absurd hp (notMem_empty p)⟩
  set ρ := a * Real.cosh x₀.1 with hρd
  have hch := Real.cosh_pos x₀.1
  have ρ0 : 0 < ρ := mul_pos ha0 hch
  obtain ⟨r1, r2⟩ := le_min_iff.mp hρ
  rw [le_div_iff₀ (by positivity)] at r2
  -- `ρ` and `R` are comparable
  have d0 : |y₀.1 - x₀.1| ≤ 1 := ((le_max_left _ _).trans_lt (mem_ball.mp (hDb hy₀))).le
  have R3 : R ≤ 3 * ρ := by
    have := mul_le_mul_of_nonneg_left (cosh_le_three d0) ha0.le
    linarith [(hDR y₀ hy₀).1]
  have ρR : ρ ≤ 12 * R := by
    have := mul_le_mul_of_nonneg_left (cosh_le_three (by rwa [abs_sub_comm] : |x₀.1 - y₀.1| ≤ 1)) ha0.le
    linarith [(hDR y₀ hy₀).2.1]
  have R2 : R ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith
  let q := (Real.cosh x₀.1)⁻¹
  have hq : ρ * q = a := by simp only [hρd, q]; field_simp
  have res {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G} {M : ℝ} (h : JetBound (ball x₀ 1) M f) : C3Bound D M f :=
    C3Bound.of_jet hD fun x hx => h x (hDb hx)
  -- the middle graph
  have pB : C3Bound D (6 * (K * M₁ ^ 2 * ρ ^ 2) * M₁ ^ 3) fun x => B (ρ • foot q x) :=
    C3Bound.quadratic hD ρ0 r1 (hB.smooth.of_le (by simp)) (fun j hj x hx => (hB.jets (by omega) hx)) hB.value hB.slope (res (hf x₀ hx₀)) hM₁ (by linarith)
  let i : ℝ := if half then 1 else 0
  have hi : |i| ≤ 1 := by cases half <;> simp [i]
  -- the spherical correction and the linear terms
  have j₂ := res ((h₂ x₀ hx₀ (fun x => q * Real.cosh x.1 * articleBridgeHalfA x.2) fun y => by rw [growth_eq]; rfl).smul (i * (sign * a * ρ)))
  have j₃ := res ((h₃ x₀ hx₀ (fun x => q * Real.cosh x.1 * Real.cos x.2) fun y => by rw [growth_eq]; rfl).smul (sign * b * ρ))
  have j₄ := res ((h₄ x₀ hx₀ (fun x => q * Real.cosh x.1 * Real.sin x.2) fun y => by rw [growth_eq]; rfl).smul (sign * c * ρ))
  -- the remainder
  obtain ⟨cE, oE, bE⟩ := ring_derivatives hR mX nX
  let z := fun x : ℝ × ℝ => (⟨q * Real.cosh x.1 * Real.cos x.2, q * Real.cosh x.1 * Real.sin x.2⟩ : ℂ)
  have hz : C3Bound D M₅ z := res (h₅ x₀ hx₀ z fun y => by rw [growth_eq]; rfl)
  have ez (x : ℝ × ℝ) : ρ • z x = ringC a x := by
    apply Complex.ext <;> simp only [z, ringC, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> rw [← hq] <;> ring
  have mz (x) (hx : x ∈ D) : ringC a x ∈ ringP half R := by
    obtain ⟨g1, g2, _, g4⟩ := hDR x hx
    refine ⟨by rwa [norm_ringC ha0], by rwa [norm_ringC ha0], fun hh => ?_⟩
    have := abs_lt.mp (g4 hh)
    exact mul_pos ha0 (mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo ⟨this.1, this.2⟩))
  have pE := C3Bound.dilation (B := 1728 * (9 * U) * ρ ^ 2) hD oE ρ0 cE (by positivity) hz hM₅ (fun x hx => by rw [ez]; exact mz x hx) fun j hj x hx => by
    rw [ez]
    have h1 := bE j hj _ (mz x hx)
    have h2 : ρ ^ j ≤ 1728 * R ^ j := by
      refine (pow_le_pow_left₀ ρ0.le ρR j).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    calc 1728 * (U * R ^ 2) ≤ 1728 * (U * (9 * ρ ^ 2)) := by gcongr
      _ = _ := by ring
  have total := ((pB.add hD j₂).add hD (j₃.add hD j₄)).add hD pE
  refine (total.mono ?_).congr hD fun x hx => ?_
  · have s1 : |i * (sign * a * ρ)| ≤ 9 * U * ρ ^ 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hi).trans ?_
      rw [abs_mul, abs_mul, hsg, one_mul, abs_of_pos ha0, abs_of_pos ρ0]
      calc a * ρ ≤ U * R ^ 2 * 1 := mul_le_mul haR r1 ρ0.le (by positivity)
        _ ≤ U * (9 * ρ ^ 2) := by rw [mul_one]; gcongr
        _ = _ := by ring
    have bcR : (|b| + |c|) * ρ ≤ 3 * U * ρ ^ 2 := by
      calc (|b| + |c|) * ρ ≤ U * (3 * ρ) * ρ := mul_le_mul_of_nonneg_right (hbc.trans (by gcongr)) ρ0.le
        _ = _ := by ring
    have s2 : |sign * b * ρ| ≤ 3 * U * ρ ^ 2 := by
      rw [abs_mul, abs_mul, hsg, one_mul, abs_of_pos ρ0]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg c)) ρ0.le).trans bcR
    have s3 : |sign * c * ρ| ≤ 3 * U * ρ ^ 2 := by
      rw [abs_mul, abs_mul, hsg, one_mul, abs_of_pos ρ0]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg b)) ρ0.le).trans bcR
    have t1 := mul_le_mul_of_nonneg_right s1 (by linarith : 0 ≤ M₂)
    have t2 := mul_le_mul_of_nonneg_right s2 (by linarith : 0 ≤ M₃)
    have t3 := mul_le_mul_of_nonneg_right s3 (by linarith : 0 ≤ M₄)
    refine (add_le_add (add_le_add (add_le_add le_rfl t1) (add_le_add t2 t3)) le_rfl).trans (le_of_eq (by ring))
  · obtain ⟨_, _, g3, g4⟩ := hDR x hx
    have eB : ρ • foot q x = ((ringC a x).re, (ringC a x).im) := by
      simp only [foot, ringC, Prod.smul_mk, smul_eq_mul, ← hq]
      congr 1 <;> ring
    have arc : a * Real.arcosh (‖ringC a x‖ / a) = sign * (a * x.1) := by
      rw [norm_ringC ha0, mul_div_cancel_left₀ _ ha0.ne']
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsg with rfl | rfl
      · rw [Real.arcosh_cosh (by linarith)]; ring
      · rw [← Real.cosh_neg, Real.arcosh_cosh (by linarith)]; ring
    have sg2 : sign * sign = 1 := by rw [← abs_mul_abs_self, hsg, one_mul]
    have sp : sphericalTail half a (ringC a x) = i * (a * (a * Real.cosh x.1) * articleBridgeHalfA x.2) := by
      cases half
      · simp [sphericalTail, i]
      · simp only [sphericalTail, ite_true, norm_ringC ha0, arg_ringC ha0 (g4 rfl), i, one_mul]
    rw [eB, ez]
    simp only [forcedTail, arc, sp, smul_eq_mul]
    simp only [ringC]
    linear_combination (a * x.1) * sg2 - sign * (i * a * Real.cosh x.1 * articleBridgeHalfA x.2 + b * (Real.cosh x.1 * Real.cos x.2) +
      c * (Real.cosh x.1 * Real.sin x.2)) * hq


end Steklov.Realization.Analytic.Jets
