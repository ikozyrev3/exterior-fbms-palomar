module

public import SteklovLean.Realization.Analytic.DoublingPieces
public import SteklovLean.Realization.Finite.FullSheetSection
public import SteklovLean.Realization.Finite.StackCollarChart

@[expose] public section

/-! **lem:nonlinear, first assertion: flat distance and horizontal radius at the centres.** The chord of the critical catenoid is at least `100/101` of the flat distance `λ |w|` at small distances (`chord_flat_lower`), and the horizontal radius of a point of the
catenoid in the chart of a centre is at least `98/100` of it (`centreRadius_flat_lower`), for full and half centres and uniformly in `d`. So points with the flat distance `(35/8) √τ` lie outside the cuts at the radius `4 √τ`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FieldChord
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem annulus_chord_sq (c t θ t₀ θ₀ : ℝ) : ‖annulusPosition c t θ - annulusPosition c t₀ θ₀‖ ^ 2 =
    neckScale c ^ 2 * ((Real.cosh t - Real.cosh t₀) ^ 2 + 4 * Real.cosh t * Real.cosh t₀ * Real.sin ((θ - θ₀) / 2) ^ 2 + (t - t₀) ^ 2) := by
  have e : Real.sin ((θ - θ₀) / 2) ^ 2 = (1 - (Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀)) / 2 := by
    rw [← Real.cos_sub, Real.sin_sq_eq_half_sub]
    rw [show 2 * ((θ - θ₀) / 2) = θ - θ₀ by ring]; ring
  rw [e, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, annulusPosition, annulusCoordinates, annulusRadius, annulusHeight, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (neckScale c ^ 2 * Real.cosh t ^ 2) * Real.sin_sq_add_cos_sq θ + (neckScale c ^ 2 * Real.cosh t₀ ^ 2) * Real.sin_sq_add_cos_sq θ₀

/-- The elementary estimate behind `chord_flat_lower`. -/
theorem chord_real_lower {n t t₀ w D : ℝ} (hn : 1 / 4 ≤ n) (hw : |w| ≤ Real.pi) (hD : 0 ≤ D) (hD1 : D ≤ 1 / 2000)
    (h : n ^ 2 * ((Real.cosh t - Real.cosh t₀) ^ 2 + 4 * Real.cosh t * Real.cosh t₀ * Real.sin (w / 2) ^ 2 + (t - t₀) ^ 2) = D ^ 2) :
    (n * Real.cosh t₀) ^ 2 * ((t - t₀) ^ 2 + w ^ 2) ≤ (101 / 100 * D) ^ 2 := by
  have n0 : 0 < n := by linarith
  have C0 := Real.one_le_cosh t₀
  have C1 := Real.cosh_pos t
  have n2 : 1 / 16 ≤ n ^ 2 := by nlinarith
  obtain ⟨s, rfl⟩ : ∃ s, t = t₀ + s := ⟨t - t₀, by ring⟩
  rw [add_sub_cancel_left] at h ⊢
  have p1 : 0 ≤ n ^ 2 * (Real.cosh (t₀ + s) - Real.cosh t₀) ^ 2 := by positivity
  have p2 : 0 ≤ n ^ 2 * (4 * Real.cosh (t₀ + s) * Real.cosh t₀ * Real.sin (w / 2) ^ 2) := by positivity
  have p3 : 0 ≤ n ^ 2 * s ^ 2 := by positivity
  have hs : |s| ≤ 1 / 500 := by
    have h1 : s ^ 2 ≤ (4 * D) ^ 2 := by nlinarith [sq_nonneg s]
    have h2 := abs_le_of_sq_le_sq h1 (by linarith)
    linarith
  have low (x : ℝ) : Real.cosh t₀ * (1 - |x|) ≤ Real.cosh (t₀ + x) := by
    have e1 : Real.exp (-|x|) = Real.cosh |x| - Real.sinh |x| := by rw [Real.cosh_sub_sinh]
    have e2 := Real.add_one_le_exp (-|x|)
    rw [Real.cosh_add]
    have e3 : |Real.sinh t₀ * Real.sinh x| ≤ Real.cosh t₀ * Real.sinh |x| := by
      rw [abs_mul, Real.abs_sinh x]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sinh_nonneg_iff.mpr (abs_nonneg x))
      rw [Real.abs_sinh, ← Real.cosh_abs t₀]; exact (Real.sinh_lt_cosh _).le
    have e4 := (abs_le.mp e3).1
    rw [← Real.cosh_abs x]
    nlinarith
  -- the direction of `t`
  have first : (999 / 1000 * Real.cosh t₀) ^ 2 * s ^ 2 ≤ (Real.cosh (t₀ + s) - Real.cosh t₀) ^ 2 + s ^ 2 := by
    have m := low (s / 2)
    have m1 : 999 / 1000 * Real.cosh t₀ ≤ Real.cosh (t₀ + s / 2) := by
      have : |s / 2| ≤ 1 / 1000 := by rw [abs_div, abs_two]; linarith
      nlinarith
    have m2 := pow_le_pow_left₀ (by positivity) m1 2
    have e : Real.cosh (t₀ + s) - Real.cosh t₀ = 2 * Real.sinh (t₀ + s / 2) * Real.sinh (s / 2) := by
      have a := Real.cosh_add (t₀ + s / 2) (s / 2)
      have b := Real.cosh_sub (t₀ + s / 2) (s / 2)
      rw [show t₀ + s / 2 + s / 2 = t₀ + s by ring] at a
      rw [show t₀ + s / 2 - s / 2 = t₀ by ring] at b
      rw [a, b]; ring
    have q : (s / 2) ^ 2 ≤ Real.sinh (s / 2) ^ 2 := by
      rw [← sq_abs (s / 2), ← sq_abs (Real.sinh (s / 2)), Real.abs_sinh]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
    have id := Real.cosh_sq (t₀ + s / 2)
    rw [e]
    have q' := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 4 * Real.sinh (t₀ + s / 2) ^ 2)
    have m3 := mul_le_mul_of_nonneg_right m2 (sq_nonneg s)
    rw [id] at m3
    nlinarith
  -- the direction of the angle
  have m0 : 499 / 500 * Real.cosh t₀ ≤ Real.cosh (t₀ + s) := by have := low s; nlinarith
  have sinlow : |w| / Real.pi ≤ |Real.sin (w / 2)| := by
    have h1 := Real.mul_abs_le_abs_sin (x := w / 2) (by rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two] at h1
    calc |w| / Real.pi = 2 / Real.pi * (|w| / 2) := by ring
      _ ≤ _ := h1
  have w1 : |w| ≤ 1 / 100 := by
    have h1 : 4 * (499 / 500) * (n * Real.cosh t₀) ^ 2 * Real.sin (w / 2) ^ 2 ≤ D ^ 2 := by
      have := mul_le_mul_of_nonneg_right m0 (by positivity : 0 ≤ n ^ 2 * (4 * Real.cosh t₀ * Real.sin (w / 2) ^ 2))
      nlinarith
    have h2 : 1 / 16 ≤ (n * Real.cosh t₀) ^ 2 := by
      have : 1 / 4 ≤ n * Real.cosh t₀ := by nlinarith
      nlinarith
    have h3 : Real.sin (w / 2) ^ 2 ≤ (21 / 10 * D) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sin (w / 2))), sq_nonneg D]
    have h4 := abs_le_of_sq_le_sq h3 (by linarith)
    have h5 := sinlow.trans h4
    rw [div_le_iff₀ Real.pi_pos] at h5
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have second : (999 / 1000) ^ 2 * w ^ 2 ≤ 4 * Real.sin (w / 2) ^ 2 := by
    have h1 : 999 / 1000 * (|w| / 2) ≤ |Real.sin (w / 2)| := by
      rcases (abs_nonneg w).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have a := Real.sin_gt_sub_cube (x := |w| / 2) (by linarith)
        have b : Real.sin (|w| / 2) ≤ |Real.sin (w / 2)| := by
          rcases abs_cases w with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · exact le_abs_self _
          · rw [neg_div, Real.sin_neg]; exact neg_le_abs _
        have c : (|w| / 2) ^ 3 / 6 ≤ 1 / 1000 * (|w| / 2) := by nlinarith [mul_pos h0 h0]
        linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs, mul_pow, div_pow |w|, sq_abs] at h2
    linarith
  have k1 := mul_le_mul_of_nonneg_left first (sq_nonneg n)
  have k2 : n ^ 2 * ((999 / 1000) ^ 2 * (499 / 500) * Real.cosh t₀ ^ 2 * w ^ 2) ≤ n ^ 2 * (4 * Real.cosh (t₀ + s) * Real.cosh t₀ * Real.sin (w / 2) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg n)
    have a := mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ 499 / 500 * Real.cosh t₀ ^ 2)
    have b := mul_le_mul_of_nonneg_right m0 (by positivity : 0 ≤ 4 * Real.cosh t₀ * Real.sin (w / 2) ^ 2)
    nlinarith
  have k3 : 0 ≤ n ^ 2 * Real.cosh t₀ ^ 2 * s ^ 2 := by positivity
  have k4 : 0 ≤ n ^ 2 * Real.cosh t₀ ^ 2 * w ^ 2 := by positivity
  nlinarith

/-- **The chord of the catenoid and the flat distance.** -/
theorem chord_flat_lower {c : ℝ} (hn : 1 / 4 ≤ neckScale c) (p : HalfCylinder (Real.artanh c)) {t θ : ℝ} (ht : t = p.1) (hθ : (θ : Real.Angle) = p.2) {q : ℝ × ℝ} (hq : Real.artanh c ≤ q.1)
    (h : centreDistance p (StackOuter.cylinderPoint (Real.artanh c) q) ≤ 1 / 2000) : annulusRadius c t * holeDist t θ q ≤ 101 / 100 * centreDistance p (StackOuter.cylinderPoint (Real.artanh c) q) := by
  have ep : annulusCylinderPosition c p = annulusPosition c t θ := by
    rw [show p = (⟨t, ht ▸ p.1.2⟩, (θ : AddCircle (2 * Real.pi))) from Prod.ext (Subtype.ext ht.symm) hθ.symm]
    exact annulusCylinderPosition_coe _ _ _
  have eq : annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q) = annulusPosition c q.1 q.2 := by
    rw [StackOuter.cylinderPoint_eq hq]; exact annulusCylinderPosition_coe _ _ _
  have ew : annulusPosition c q.1 q.2 = annulusPosition c q.1 (θ + wrap (q.2 - θ)) := by
    have e : ((θ + wrap (q.2 - θ) : ℝ) : AddCircle (2 * Real.pi)) = (q.2 : AddCircle (2 * Real.pi)) := by
      change ((θ + wrap (q.2 - θ) : ℝ) : Real.Angle) = (q.2 : Real.Angle)
      rw [Real.Angle.coe_add, coe_wrap, ← Real.Angle.coe_add, add_sub_cancel]
    rw [← annulusCylinderPosition_coe c ⟨q.1, hq⟩ q.2, ← annulusCylinderPosition_coe c ⟨q.1, hq⟩, e]
  have eD : centreDistance p (StackOuter.cylinderPoint (Real.artanh c) q) = ‖annulusPosition c q.1 (θ + wrap (q.2 - θ)) - annulusPosition c t θ‖ := by
    rw [centreDistance, dist_comm, dist_eq_norm, ep, eq, ← ew]
  have key := chord_real_lower (n := neckScale c) (t := q.1) (t₀ := t) (w := wrap (q.2 - θ)) (D := centreDistance p (StackOuter.cylinderPoint (Real.artanh c) q)) hn (abs_wrap_le_pi _) dist_nonneg h
    (by rw [eD, annulus_chord_sq, add_sub_cancel_left])
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) dist_nonneg)
  rw [mul_pow, holeDist, Real.sq_sqrt (by positivity)]
  exact key

/-- The position of a point in coordinates about a centre. -/
theorem position_wrap (c : ℝ) {q : ℝ × ℝ} (hq : Real.artanh c ≤ q.1) (θ : ℝ) : annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q) = annulusPosition c q.1 (θ + wrap (q.2 - θ)) := by
  have e : ((θ + wrap (q.2 - θ) : ℝ) : AddCircle (2 * Real.pi)) = (q.2 : AddCircle (2 * Real.pi)) := by
    change ((θ + wrap (q.2 - θ) : ℝ) : Real.Angle) = (q.2 : Real.Angle)
    rw [Real.Angle.coe_add, coe_wrap, ← Real.Angle.coe_add, add_sub_cancel]
  rw [StackOuter.cylinderPoint_eq hq, ← annulusCylinderPosition_coe c ⟨q.1, hq⟩, e]

/-- **The horizontal radius at a half centre and the flat distance.** -/
theorem half_radius_flat : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → ∀ (φ : Real.Angle) (q : ℝ × ℝ), let c := realizationCriticalParameter d
    Real.artanh c ≤ q.1 → holeDist (Real.artanh c) φ.toReal q ≤ δ →
      98 / 100 * (c * holeDist (Real.artanh c) φ.toReal q) ≤ flatRadius (chartPlane ((halfFrame c φ).symm (annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q)))) := by
  obtain ⟨ε, K, hε, hK, main⟩ := criticalBranch_horizontalRadiusDefect_quartic
  refine ⟨min (ε / 2) (1 / (20 * (K + 1))), by positivity, ?_⟩
  intro d hd hd1 φ q c hq hs
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1
  let w : ℝ × ℝ := (q.1 - Real.artanh c, wrap (q.2 - φ.toReal))
  let H := holeDist (Real.artanh c) φ.toReal q
  have H0 : 0 ≤ H := Real.sqrt_nonneg _
  have eH : H ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  have nw : ‖w‖ ≤ H := by
    rw [Prod.norm_def]
    refine max_le (abs_le_of_sq_le_sq ?_ H0 |>.trans le_rfl) (abs_le_of_sq_le_sq ?_ H0) <;> rw [eH] <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  have hw : w ∈ ball (0 : ℝ × ℝ) ε := mem_ball_zero_iff.mpr (nw.trans_lt ((hs.trans (min_le_left _ _)).trans_lt (by linarith)))
  have q4 := (abs_le.mp (main d hd hd1 φ w hw)).1
  have n4 : ‖w‖ ^ 4 ≤ H ^ 4 := pow_le_pow_left₀ (norm_nonneg _) nw 4
  have hK1 : K * H ^ 2 ≤ 1 / 400 := by
    have h1 : H * (20 * (K + 1)) ≤ 1 := by have := hs.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
    have h2 : (H * (20 * (K + 1))) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
    nlinarith [sq_nonneg H, mul_nonneg (sq_nonneg H) (sq_nonneg K), mul_nonneg (sq_nonneg H) hK.le]
  have e : chartPlane ((halfFrame c φ).symm (annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q))) = nativeBoundaryHorizontal c φ.toReal w := by
    rw [position_wrap c hq φ.toReal]
    have : q.1 = Real.artanh c + w.1 := by simp only [w]; ring
    rw [this]
    rfl
  have sqr : flatRadius (nativeBoundaryHorizontal c φ.toReal w) ^ 2 = (nativeBoundaryHorizontal c φ.toReal w).1 ^ 2 + (nativeBoundaryHorizontal c φ.toReal w).2 ^ 2 := flatRadius_sq _
  rw [e]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [sqr]
  change -(K * ‖w‖ ^ 4) ≤ (nativeBoundaryHorizontal c φ.toReal w).1 ^ 2 + (nativeBoundaryHorizontal c φ.toReal w).2 ^ 2 - c ^ 2 * (w.1 ^ 2 + w.2 ^ 2) at q4
  rw [← eH] at q4
  have k4 := mul_le_mul_of_nonneg_left n4 hK.le
  have k5 : K * H ^ 4 ≤ 1 / 400 * H ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK1 (sq_nonneg H)]
  have k6 : 1 / 4 * H ^ 2 ≤ c ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg H)
  change (98 / 100 * (c * H)) ^ 2 ≤ _
  nlinarith

/-- **The horizontal radius at a centre and the flat distance**, for full and half centres. -/
theorem centreRadius_flat_lower {U V : Type} [Fintype U] [Fintype V] : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d < 1 / 2 → ∀ (A : FiniteDoublingData (realizationCriticalParameter d) U V) (e : U ⊕ V) (t θ : ℝ),
    t = (seamPole A e).1 → (θ : Real.Angle) = (seamPole A e).2 → ∀ q : ℝ × ℝ, let c := realizationCriticalParameter d
    Real.artanh c ≤ q.1 → centreDistance (seamPole A e) (StackOuter.cylinderPoint (Real.artanh c) q) ≤ δ →
      annulusRadius c t * holeDist t θ q ≤ 101 / 100 * centreDistance (seamPole A e) (StackOuter.cylinderPoint (Real.artanh c) q) ∧
      98 / 100 * (annulusRadius c t * holeDist t θ q) ≤ centreRadius A e (annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q)) := by
  obtain ⟨δ, hδ, half⟩ := half_radius_flat
  refine ⟨min (1 / 8192) (δ / 4), by positivity, ?_⟩
  intro d hd hd1 A e t θ ht hθ q c hq h
  have hc : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hn : 1 / 4 ≤ neckScale c := critical_neck_lower hd (by linarith)
  have h1 := h.trans (min_le_left _ _)
  have flat := chord_flat_lower hn (seamPole A e) ht hθ hq (h1.trans (by norm_num))
  refine ⟨flat, ?_⟩
  cases e with
  | inl k =>
    have s := short_chord_radius hc.1 hc.2 hn (seamPole A (.inl k)) (StackOuter.cylinderPoint (Real.artanh c) q) h1
    change _ ≤ fullHorizontalRadius (A.fullPole k).val _
    change _ ≤ 101 / 100 * fullHorizontalRadius (A.fullPole k).val _ at s
    have F0 : 0 ≤ fullHorizontalRadius (A.fullPole k).val (annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) q)) := norm_nonneg _
    linarith
  | inr j =>
    have t1 : t = Real.artanh c := ht
    subst t1
    rw [annulusRadius_boundary hc.1 hc.2] at flat ⊢
    have eh : holeDist (Real.artanh c) θ q = holeDist (Real.artanh c) (Real.Angle.toReal (A.boundaryAngle j)) q := by
      have e : ((q.2 - θ : ℝ) : AddCircle (2 * Real.pi)) = ((q.2 - (Real.Angle.toReal (A.boundaryAngle j)) : ℝ) : AddCircle (2 * Real.pi)) := by
        change ((q.2 - θ : ℝ) : Real.Angle) = ((q.2 - (Real.Angle.toReal (A.boundaryAngle j)) : ℝ) : Real.Angle)
        rw [Real.Angle.coe_sub, Real.Angle.coe_sub, Real.Angle.coe_toReal, hθ]
        rfl
      unfold holeDist
      rw [← sq_abs (wrap (q.2 - θ)), ← sq_abs (wrap (q.2 - (Real.Angle.toReal (A.boundaryAngle j)))), abs_wrap_eq_norm, abs_wrap_eq_norm, e]
    rw [eh] at flat ⊢
    refine half d hd hd1.le (A.boundaryAngle j) q hq ?_
    have h2 := h.trans (min_le_right _ _)
    nlinarith [show 0 ≤ holeDist (Real.artanh c) (Real.Angle.toReal (A.boundaryAngle j)) q from Real.sqrt_nonneg _]


end Steklov.Realization.Nonlinear
