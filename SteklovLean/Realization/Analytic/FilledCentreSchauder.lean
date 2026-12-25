module

public import SteklovLean.Realization.Analytic.FilledReflectedDriftBound

@[expose] public section

/-! For lem:lift: the Schauder estimate around a centre, stated for the height itself. Let `J` satisfy
the Neumann condition on `t = b` and `J_tt + J_θθ + β J_t + V J = g`, where `‖β‖, ‖V‖ ≤ M`. If `T` bounds
`|J|`, `|∇J|` on `t ≤ s + 1` and the strip norms of `r² g`, then the unit `C^{2,α}` size of `J` in log-polar coordinates
around any centre `(s, θ)` is at most `Λ T`, apart from the first `5k` units of `-log r`, where
`α^k log (K/T) ≤ 1` and `K` is any bound for `129600 ‖J‖`. The constant depends only on `α` and `M`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3b2d9bf9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {b a : ℝ} {α : ℝ≥0}

theorem abs_filledOddReflectedValue_eq (f : FilledCylinderSource b α) (p : FilledDoubledCylinder) :
    |filledOddReflectedValue f p| = |values f (filledCylinderFold b p)| := by
  unfold filledOddReflectedValue
  split_ifs <;> simp

section
variable (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (J : FilledC2HolderJet b α)
  (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (s θ : ℝ) (ha : 0 ≤ a)

/-- Bounds for `J` and its gradient on `t ≤ s + 1` pass to the log-polar jet around `(s, θ)`. -/
theorem reflectedDisk_first_bounds (hs : b ≤ s) {T : ℝ}
    (h0 : ∀ p : FilledCylinder b, p.1.val ≤ s + 1 → |values (J.val 0) p| ≤ T)
    (h1 : ∀ p : FilledCylinder b, p.1.val ≤ s + 1 → |values (J.val 1) p| ≤ T)
    (h2 : ∀ p : FilledCylinder b, p.1.val ≤ s + 1 → |values (J.val 2) p| ≤ T) :
    let U := (reflectedDiskJet hα J hB s θ a).jet ha hα1
    (∀ p, |values (U.val 0) p| ≤ T) ∧ (∀ p, |values (U.val 1) p| ≤ 2 * T) ∧
      (∀ p, |values (U.val 2) p| ≤ 2 * T) := by
  intro U
  let w := reflectedDiskJet hα J hB s θ a
  have hf (z : ℝ × ℝ) (hz : |z.1| ≤ 1) : b + |s + z.1 - b| ≤ s + 1 := by
    have h3 := abs_add_le (s - b) z.1
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h3
    rw [show s + z.1 - b = s - b + z.1 by ring]
    linarith
  have w0 (z : ℝ × ℝ) (hz : |z.1| ≤ 1) : |w.f 0 z| ≤ T := h0 _ (hf z hz)
  have w1 (z : ℝ × ℝ) (hz : |z.1| ≤ 1) : |w.f 1 z| ≤ T := by
    change |filledOddReflectedValue (J.val 1) _| ≤ T
    rw [abs_filledOddReflectedValue_eq]
    exact h1 _ (hf z hz)
  have w2 (z : ℝ × ℝ) (hz : |z.1| ≤ 1) : |w.f 2 z| ≤ T := h2 _ (hf z hz)
  have hr (x : Ici a) : 0 < Real.exp (-x.val) ∧ Real.exp (-x.val) ≤ 1 := by
    have hx : a ≤ x.val := x.property
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hc (x : Ici a) (φ : ℝ) : |Real.exp (-x.val) * Real.cos φ| ≤ 1 ∧
      |Real.exp (-x.val) * Real.sin φ| ≤ 1 := by
    obtain ⟨hp, hl⟩ := hr x
    constructor
    · rw [abs_mul, abs_of_pos hp]
      exact mul_le_one₀ hl (abs_nonneg _) (Real.abs_cos_le_one φ)
    · rw [abs_mul, abs_of_pos hp]
      exact mul_le_one₀ hl (abs_nonneg _) (Real.abs_sin_le_one φ)
  have hprod {c y : ℝ} (hc : |c| ≤ 1) (hy : |y| ≤ T) : |c * y| ≤ T := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hy
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, ψ⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have h := (w.coordinates_real ha hα1 x φ).1
    change |values (w.coordinates ha hα1 0) (x, (φ : AddCircle (2 * Real.pi)))| ≤ T
    rw [h]
    exact w0 _ (hc x φ).1
  · rintro ⟨x, ψ⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have h := (w.coordinates_real ha hα1 x φ).2.1
    change |values (w.coordinates ha hα1 1) (x, (φ : AddCircle (2 * Real.pi)))| ≤ 2 * T
    rw [h, abs_neg]
    refine (abs_add_le _ _).trans ?_
    linarith [hprod (hc x φ).1 (w1 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) (hc x φ).1),
      hprod (hc x φ).2 (w2 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) (hc x φ).1)]
  · rintro ⟨x, ψ⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have h := (w.coordinates_real ha hα1 x φ).2.2.1
    change |values (w.coordinates ha hα1 2) (x, (φ : AddCircle (2 * Real.pi)))| ≤ 2 * T
    rw [h]
    refine (abs_sub _ _).trans ?_
    linarith [hprod (hc x φ).1 (w2 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) (hc x φ).1),
      hprod (hc x φ).2 (w1 (Real.exp (-x.val) * Real.cos φ, Real.exp (-x.val) * Real.sin φ) (hc x φ).1)]

/-- The crude bound for the log-polar jet. -/
theorem norm_reflectedDisk_jet_le :
    ‖(reflectedDiskJet hα J hB s θ a).jet ha hα1‖ ≤ 7200 * ‖J‖ := by
  let w := reflectedDiskJet hα J hB s θ a
  set N := ‖J‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hG (i : Fin 6) : ‖w.pull ha i‖ ≤ 12 * N := by
    have h1 : ‖w.source i‖ ≤ 2 * N := (norm_nonexpandingSourcePullback_le _ (diskShift_lipschitz a s) _).trans
      (norm_filledReflectedPlaneCoordinateSource_le hα J hB θ i)
    have h2 : ‖w.pull ha i‖ ≤ 6 * ‖w.source i‖ := by
      refine (norm_lipschitzSourcePullback_le _ _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine max_le (by norm_num) ?_
      calc ((6 : ℝ≥0) : ℝ) ^ (α : ℝ) ≤ ((6 : ℝ≥0) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 6 := by norm_num
    linarith
  obtain ⟨hX, hY⟩ := norm_logPolarX_le (a := a) ha hα1
  have hp {f g : FilledCylinderSource a α} {A D : ℝ} (hf : ‖f‖ ≤ A) (hg : ‖g‖ ≤ D) :
      ‖sourceProduct f g‖ ≤ 2 * A * D := by
    have hA : 0 ≤ A := (norm_nonneg _).trans hf
    refine (norm_sourceProduct_le _ _).trans ?_
    gcongr
  have h1 {f : FilledCylinderSource a α} (hf : ‖f‖ ≤ 6) (i : Fin 6) :
      ‖sourceProduct f (w.pull ha i)‖ ≤ 144 * N := (hp hf (hG i)).trans_eq (by ring)
  have h2 {f g : FilledCylinderSource a α} (hf : ‖f‖ ≤ 6) (hg : ‖g‖ ≤ 6) (i : Fin 6) :
      ‖sourceProduct (sourceProduct f g) (w.pull ha i)‖ ≤ 1728 * N :=
    (hp (hp hf hg) (hG i)).trans_eq (by ring)
  have h3 {f g : FilledCylinderSource a α} (hf : ‖f‖ ≤ 6) (hg : ‖g‖ ≤ 6) (i : Fin 6) :
      ‖(2 : ℝ) • sourceProduct (sourceProduct f g) (w.pull ha i)‖ ≤ 3456 * N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [h2 hf hg i]
  change ‖w.coordinates ha hα1‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i
  · exact (hG 0).trans (by linarith)
  · change ‖-(sourceProduct (logPolarX ha hα1) (w.pull ha 1) +
      sourceProduct (logPolarY ha hα1) (w.pull ha 2))‖ ≤ _
    rw [norm_neg]
    linarith [norm_add_le (sourceProduct (logPolarX ha hα1) (w.pull ha 1))
      (sourceProduct (logPolarY ha hα1) (w.pull ha 2)), h1 hX 1, h1 hY 2]
  · exact (norm_sub_le _ _).trans (by linarith [h1 hX 2, h1 hY 1])
  · refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (h2 hX hX 3) (h3 hX hY 4))) (h2 hY hY 5)))
      ((norm_add_le _ _).trans (add_le_add (h1 hX 1) (h1 hY 2)))).trans (by linarith))
  · refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (h1 hY 1) (h1 hX 2))) (h2 hX hY 3))) (h2 hX hX 4)))
      (h2 hY hY 4))) (h2 hX hY 5)).trans (by linarith))
  · refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (h2 hY hY 3) (h3 hX hY 4))) (h2 hX hX 5)))
      ((norm_add_le _ _).trans (add_le_add (h1 hX 1) (h1 hY 2)))).trans (by linarith))

end

/-- **Schauder estimate around a centre for a Neumann height with drift and potential.** -/
theorem filledCentre_schauder (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {b : ℝ} (J : FilledC2HolderJet b α)
      (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (β V g : FilledCylinderSource b α),
      ‖β‖ ≤ M → ‖V‖ ≤ M →
      (∀ p, values (J.val 3) p + values (J.val 5) p + values β p * values (J.val 1) p +
        values V p * values (J.val 0) p = values g p) →
      ∀ (s θ : ℝ), b ≤ s → ∀ {a : ℝ} (ha : 0 ≤ a) {T K : ℝ}, 0 < T → T ≤ K → 129600 * ‖J‖ ≤ K →
      (∀ p : FilledCylinder b, p.1.val ≤ s + 1 → |values (J.val 0) p| ≤ T) →
      (∀ p : FilledCylinder b, p.1.val ≤ s + 1 → |values (J.val 1) p| ≤ T) →
      (∀ p : FilledCylinder b, p.1.val ≤ s + 1 → |values (J.val 2) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6))
          (sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha g))‖ ≤ T) →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 → ∀ x : Ici a, a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB s θ a).jet ha hα1.le) x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := reflectedDisk_schauder hα hα1 (B := 288 * M) (by positivity)
  set c : ℝ := 2 + 20736 * M with hc
  have hc2 : 2 ≤ c := by rw [hc]; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 20736) hM]
  refine ⟨Λ * c, by nlinarith, ?_⟩
  intro b J hB β V g hβ hV he s θ hs a ha T K hT hTK hK h0 h1 h2 hg k hk x hx φ
  set U := (reflectedDiskJet hα J hB s θ a).jet ha hα1.le with hU
  obtain ⟨u0, u1, u2⟩ := reflectedDisk_first_bounds hα hα1.le J hB s θ ha hs h0 h1 h2
  have hTc : 2 * T ≤ c * T := by nlinarith
  have hcrude : ∀ (y : Ici a) (φ : ℝ), filledUnitC2Size U y φ ≤ c * K := fun y φ => by
    have e1 := filledUnitC2Size_le U y φ
    have e2 : ‖U‖ ≤ 7200 * ‖J‖ := norm_reflectedDisk_jet_le hα hα1.le J hB s θ ha
    have e3 : K ≤ c * K := by nlinarith
    linarith
  have hflat : ∀ y : Ici a, a + 2 ≤ y.val →
      ‖sourceRestriction (filledRadialStrip a (y.val - 5) (y.val + 6)) (filledJetFlatSource U)‖ ≤
        c * T + 288 * M *
          (‖sourceRestriction (filledRadialStrip a (y.val - 5) (y.val + 6)) (U.val 1)‖ +
            ‖sourceRestriction (filledRadialStrip a (y.val - 5) (y.val + 6)) (U.val 2)‖) := by
    intro y hy
    set S := filledRadialStrip a (y.val - 5) (y.val + 6) with hS
    set Q := sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha (J.val 1)) with hQ
    set W := sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha V) with hW
    have e : sourceRestriction S (filledJetFlatSource U) =
        sourceRestriction S (sourceProduct (logPolarSquare ha hα1.le) (centrePull b s θ ha g)) -
          sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q) -
          sourceRestriction S (sourceProduct W (U.val 0)) := by
      rw [reflectedDisk_flatSource hα hα1.le J hB s θ ha β V g he]
      exact source_ext fun _ => rfl
    have n0 : ‖sourceRestriction S (U.val 0)‖ ≤ 6 * T := by
      have hi := norm_source_le_interpolation hα1.le (sourceRestriction S (U.val 0))
        (P := 2 * T) (H := 2 * T) (by positivity) (by positivity)
        (fun p => (u0 p.val).trans (by linarith))
        (fun p q => filledStrip_lipschitz U 0 (by positivity) (fun p _ => u1 p) (fun p _ => u2 p)
          rfl p.property q.property)
      rw [← Real.rpow_add (by positivity : 0 < 2 * T), sub_add_cancel, Real.rpow_one] at hi
      linarith
    have nβ : ‖sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q)‖ ≤
        288 * M * (‖sourceRestriction S (U.val 1)‖ + ‖sourceRestriction S (U.val 2)‖) := by
      have d := norm_centrePull_drift_le hα hα1.le J hB s θ ha (y.val - 5) (y.val + 6)
      have p1 := norm_sourceRestriction_product_le S (centrePull b s θ ha β) Q
      have p2 : ‖centrePull b s θ ha β‖ ≤ 6 * M :=
        (norm_centrePull_le hα1.le s θ ha β).trans (by linarith)
      calc _ ≤ 2 * ‖centrePull b s θ ha β‖ * ‖sourceRestriction S Q‖ := p1
        _ ≤ 2 * (6 * M) *
            (24 * (‖sourceRestriction S (U.val 1)‖ + ‖sourceRestriction S (U.val 2)‖)) := by
          gcongr
        _ = _ := by ring
    have nW : ‖sourceRestriction S (sourceProduct W (U.val 0))‖ ≤ 20736 * M * T := by
      have p1 := norm_sourceRestriction_product_le S W (U.val 0)
      have p2 : ‖W‖ ≤ 1728 * M := by
        have q1 := norm_logPolarSquare_le (a := a) ha hα1.le
        have q2 : ‖centrePull b s θ ha V‖ ≤ 6 * M :=
          (norm_centrePull_le hα1.le s θ ha V).trans (by linarith)
        calc ‖W‖ ≤ 2 * ‖logPolarSquare ha hα1.le‖ * ‖centrePull b s θ ha V‖ :=
              norm_sourceProduct_le _ _
          _ ≤ 2 * 144 * (6 * M) := by gcongr
          _ = _ := by ring
      calc _ ≤ 2 * ‖W‖ * ‖sourceRestriction S (U.val 0)‖ := p1
        _ ≤ 2 * (1728 * M) * (6 * T) := by gcongr
        _ = _ := by ring
    rw [e]
    have t1 := norm_sub_le (sourceRestriction S (sourceProduct (logPolarSquare ha hα1.le)
      (centrePull b s θ ha g)) - sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q))
      (sourceRestriction S (sourceProduct W (U.val 0)))
    have t2 := norm_sub_le (sourceRestriction S (sourceProduct (logPolarSquare ha hα1.le)
      (centrePull b s θ ha g))) (sourceRestriction S (sourceProduct (centrePull b s θ ha β) Q))
    have t3 := hg y hy
    have t4 : c * T = 2 * T + 20736 * M * T := by rw [hc]; ring
    linarith
  have hk' : (α : ℝ) ^ k * Real.log (c * K / (c * T)) ≤ 1 := by
    rwa [mul_div_mul_left _ _ (by linarith : c ≠ 0)]
  have hfin := h J hB s θ ha (T := c * T) (K := c * K) (by positivity)
    (mul_le_mul_of_nonneg_left hTK (by linarith)) (fun p => (u0 p).trans (by linarith))
    (fun p => (u1 p).trans hTc) (fun p => (u2 p).trans hTc) hflat hcrude k hk' x hx φ
  exact hfin.trans_eq (by ring)


end Steklov.Realization.Analytic
