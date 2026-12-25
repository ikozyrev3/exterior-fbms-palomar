module

public import SteklovLean.Realization.Analytic.ChartOperator
public import SteklovLean.Realization.Analytic.DoublingEndOperator

@[expose] public section

/-! **The comparison of two charts under a dilation of the patch.** The collars of the cuts are compared on patches in the ball of radius `1/2`, the sheets on patches in the unit ball. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic.Jets
open Set Metric Filter SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The normalized conormal derivative does not depend on the size of the patch. -/
theorem conormal_dilate {a b : Entry → ℝ} {r : ℝ} (hr : 0 < r) (hb : ∀ k j, b (.inl (k, j)) = r ^ jetOrder j.succ * a (.inl (k, j)))
    (hw : ∀ j, b (.inr j) = r ^ jetOrder j * a (.inr j)) (u : Fin 6 → ℝ) : conormal b (fun m => r ^ jetOrder m * u m) = conormal a u := by
  have o0 : jetOrder (0 : Fin 5).succ = 1 := rfl
  have o1 : jetOrder (1 : Fin 5).succ = 1 := rfl
  have q0 : jetOrder 0 = 0 := rfl
  have q1 : jetOrder 1 = 1 := rfl
  have q2 : jetOrder 2 = 1 := rfl
  have hr0 := hr.ne'
  have d (i j : Fin 5) : dot b i j = r ^ jetOrder i.succ * r ^ jetOrder j.succ * dot a i j := by simp only [dot, hb]; ring
  have d00 : dot b 0 0 = r ^ 2 * dot a 0 0 := by rw [d, o0]; ring
  have d01 : dot b 0 1 = r ^ 2 * dot a 0 1 := by rw [d, o0, o1]; ring
  have d11 : dot b 1 1 = r ^ 2 * dot a 1 1 := by rw [d, o1]; ring
  have g : gdet b = (r ^ 2) ^ 2 * gdet a := by simp only [gdet, d00, d01, d11]; ring
  have i1 : i11 b = r⁻¹ ^ 2 * i11 a := by simp only [i11, d11, g]; field_simp
  have i2 : i12 b = r⁻¹ ^ 2 * i12 a := by simp only [i12, d01, g]; field_simp
  have sr : √(i11 b) = r⁻¹ * √(i11 a) := by rw [i1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have c1 : con1 b = r⁻¹ * con1 a := sr
  have c2 : con2 b = r⁻¹ * con2 a := by simp only [con2, sr, i2]; field_simp
  simp only [conormal, c1, c2, q1, q2, pow_one]
  field_simp

theorem hasDerivWithinAt_dilate {f : ℝ → ℝ} {f' r x : ℝ} {S T : Set ℝ} (h : HasDerivWithinAt f f' S (r * x)) (hT : ∀ t ∈ T, r * t ∈ S) :
    HasDerivWithinAt (fun t => f (r * t)) (r * f') T x := by
  have h1 : HasDerivWithinAt (fun t => r * t) r T x := by simpa using ((hasDerivAt_id x).const_mul r).hasDerivWithinAt
  exact (h.comp x h1 hT).congr_deriv (mul_comm _ _)

theorem IsJet.dilate {D E : Set (ℝ × ℝ)} {u : Fin 6 → ℝ × ℝ → ℝ} {r : ℝ} (hu : IsJet D u) (hE : ∀ w ∈ E, r • w ∈ D) :
    IsJet E fun m w => r ^ jetOrder m * u m (r • w) := by
  have q0 : jetOrder 0 = 0 := rfl
  have q1 : jetOrder 1 = 1 := rfl
  have q2 : jetOrder 2 = 1 := rfl
  have q3 : jetOrder 3 = 2 := rfl
  have q4 : jetOrder 4 = 2 := rfl
  have q5 : jetOrder 5 = 2 := rfl
  constructor <;> intro p hp
  · exact ((hasDerivWithinAt_dilate (T := {t | (t, p.2) ∈ E}) (hu.d1 _ (hE p hp)) fun t ht => hE _ ht).const_mul (r ^ jetOrder 0)).congr_deriv (by simp only [q0, q1]; ring)
  · exact ((hasDerivWithinAt_dilate (T := {t | (p.1, t) ∈ E}) (hu.d2 _ (hE p hp)) fun t ht => hE _ ht).const_mul (r ^ jetOrder 0)).congr_deriv (by simp only [q0, q2]; ring)
  · exact ((hasDerivWithinAt_dilate (T := {t | (t, p.2) ∈ E}) (hu.d11 _ (hE p hp)) fun t ht => hE _ ht).const_mul (r ^ jetOrder 1)).congr_deriv (by simp only [q1, q3]; ring)
  · exact ((hasDerivWithinAt_dilate (T := {t | (p.1, t) ∈ E}) (hu.d12 _ (hE p hp)) fun t ht => hE _ ht).const_mul (r ^ jetOrder 1)).congr_deriv (by simp only [q1, q4]; ring)
  · exact ((hasDerivWithinAt_dilate (T := {t | (t, p.2) ∈ E}) (hu.d21 _ (hE p hp)) fun t ht => hE _ ht).const_mul (r ^ jetOrder 2)).congr_deriv (by simp only [q2, q4]; ring)
  · exact ((hasDerivWithinAt_dilate (T := {t | (p.1, t) ∈ E}) (hu.d22 _ (hE p hp)) fun t ht => hE _ ht).const_mul (r ^ jetOrder 2)).congr_deriv (by simp only [q2, q5]; ring)

/-- Hölder bounds under a map that expands distances at most by `a`. -/
theorem HB.dilate {X X' : Type} [PseudoMetricSpace X] [PseudoMetricSpace X'] {D : Set X} {E : Set X'} {α B a : ℝ} {f : X → ℝ} {φ : X' → X} (hf : HB D (hd α) B f)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (ha : 0 ≤ a) (hφ : ∀ x ∈ E, φ x ∈ D) (hd' : ∀ x y, dist (φ x) (φ y) ≤ a * dist x y) (ha1 : 1 ≤ max 1 (a ^ α)) :
    HB E (hd α) (max 1 (a ^ α) * B) fun x => f (φ x) := by
  refine ⟨fun x hx => (hf.bound _ (hφ x hx)).trans (le_mul_of_one_le_left hB ha1), fun x hx y hy => (hf.incr _ (hφ x hx) _ (hφ y hy)).trans ?_⟩
  have h1 : hd α (φ x) (φ y) ≤ a ^ α * hd α x y := by
    unfold hd
    rw [← Real.mul_rpow ha dist_nonneg]
    exact Real.rpow_le_rpow dist_nonneg (hd' x y) hα
  calc _ ≤ B * (a ^ α * hd α x y) := mul_le_mul_of_nonneg_left h1 hB
    _ ≤ B * (max 1 (a ^ α) * hd α x y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (hd_nonneg α x y)) hB
    _ = _ := by ring

/-- **The comparison on the dilated patch.** -/
theorem ChartComparison.dilate {α R e r : ℝ} {D E : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : ChartComparison α R e D Y Y') (hα : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e)
    (hr : 0 < r) (hr1 : r ≤ 1) (hE : ∀ w, w ∈ E ↔ r • w ∈ D) : ChartComparison α (R * r) (e * r⁻¹ ^ 2) E (fun w => Y (r • w)) fun w => Y' (r • w) := by
  have hr0 := hr.ne'
  have ri : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
  have eP (w : ℝ × ℝ) : r • w = patchPoint 0 0 r w := by simp [patchPoint, Prod.ext_iff]
  have jY (Z : ℝ × ℝ → ExteriorAmbient) (k) (m) (w) : jetOf (fun w => Z (r • w)) k m w = r ^ jetOrder m * jetOf Z k m (r • w) := by
    simp only [eP]; exact jetOf_patch Z 0 0 r k m w
  have jW (Z : ℝ × ℝ → ExteriorAmbient) (m) (w) : scalarJet (fun w => articleAuxiliaryRadialOmegaAmbient (Z (r • w))) m w =
      r ^ jetOrder m * scalarJet (fun w => articleAuxiliaryRadialOmegaAmbient (Z w)) m (r • w) := by
    simp only [eP]; exact jetOf_patch (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Z v))) 0 0 r 0 m w
  have dl (x y : ℝ × ℝ) : dist (r • x) (r • y) ≤ 1 * dist x y := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]; exact mul_le_mul_of_nonneg_right hr1 dist_nonneg
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨fun k => ((a1 k).dilate fun w hw => (hE w).mp hw).congr fun p _ j => jY Y' k j p, (a2.dilate fun w hw => (hE w).mp hw).congr fun p _ j => jW Y' j p, fun p hp => ?_, fun p hp => ?_,
    fun M u hM hu => ?_⟩
  · have o0 : jetOrder (0 : Fin 5).succ = 1 := rfl
    have o1 : jetOrder (1 : Fin 5).succ = 1 := rfl
    have g : gdet (entries (jetOf fun w => Y' (r • w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y' (r • w))) p) =
        (r ^ 2) ^ 2 * gdet (entries (jetOf Y') (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y' w)) (r • p)) := by
      simp only [gdet, dot, entries, Sum.elim_inl, jY, o0, o1]; ring
    rw [g]
    exact mul_pos (by positivity) (a3 _ ((hE p).mp hp))
  · rw [jW]; exact mul_pos (pow_pos hr _) (a4 _ ((hE p).mp hp))
  · set U : Fin 6 → ℝ × ℝ → ℝ := fun m v => r⁻¹ ^ jetOrder m * u m (r⁻¹ • v) with hU
    have back (v : ℝ × ℝ) (hv : v ∈ D) : r⁻¹ • v ∈ E := (hE _).mpr (by rwa [smul_inv_smul₀ hr0])
    have eU (m : Fin 6) (w : ℝ × ℝ) : r ^ jetOrder m * U m (r • w) = u m w := by
      simp only [hU, inv_smul_smul₀ hr0, inv_pow]
      field_simp
    have hM' : 0 ≤ r⁻¹ ^ 3 * M := by positivity
    have hUb (m) : HB D (hd α) (r⁻¹ ^ 3 * M) (U m) := by
      have hm : max 1 (r⁻¹ ^ α) ≤ r⁻¹ := max_le ri ((Real.rpow_le_rpow_of_exponent_le ri hα1).trans_eq (Real.rpow_one _))
      have b := ((hu m).dilate (E := D) (a := r⁻¹) (φ := fun v => r⁻¹ • v) hα hM (by positivity) back (fun x y => by rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]) (le_max_left _ _)).const_mul
        (a := r⁻¹ ^ jetOrder m) (by positivity)
      refine b.mono (hd_nonneg α) ?_
      have o : jetOrder m ≤ 2 := by fin_cases m <;> simp [jetOrder]
      calc _ ≤ r⁻¹ ^ 2 * (r⁻¹ * M) := mul_le_mul (pow_le_pow_right₀ ri o) (mul_le_mul_of_nonneg_right hm hM) (by positivity) (by positivity)
        _ = _ := by ring
    obtain ⟨b1, b2⟩ := a5 _ U hM' hUb
    have t (Z : ℝ × ℝ → ExteriorAmbient) (w) : conjJacobi (entries (jetOf fun w => Z (r • w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Z (r • w))) w) (fun m => u m w) =
        conjJacobi (entries (jetOf Z) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Z w)) (r • w)) fun m => U m (r • w) := by
      simp only [← eU]
      exact conjJacobi_dilate hr (fun k j => jY Z k j.succ w) (fun j => jW Z j w) _
    have t' (Z : ℝ × ℝ → ExteriorAmbient) (w) : conormal (entries (jetOf fun w => Z (r • w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Z (r • w))) w) (fun m => u m w) =
        conormal (entries (jetOf Z) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Z w)) (r • w)) fun m => U m (r • w) := by
      simp only [← eU]
      exact conormal_dilate hr (fun k j => jY Z k j.succ w) (fun j => jW Z j w) _
    have one : max 1 ((1 : ℝ) ^ α) = 1 := by simp
    have e1 : r ^ 2 * (e * (r⁻¹ ^ 3 * M)) ≤ e * r⁻¹ ^ 2 * M := by
      have : r ^ 2 * (e * (r⁻¹ ^ 3 * M)) = e * r⁻¹ * M := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) he) hM
    have e2 : r * (e * (r⁻¹ ^ 3 * M)) = e * r⁻¹ ^ 2 * M := by field_simp
    have e0 : 0 ≤ e * (r⁻¹ ^ 3 * M) := mul_nonneg he hM'
    refine ⟨?_, fun hj v₀ => ?_⟩
    · have c := (b1.dilate (E := E) (φ := fun w => r • w) hα e0 zero_le_one (fun w hw => (hE w).mp hw) dl (le_max_left _ _)).const_mul (a := r ^ 2) (by positivity)
      rw [one, one_mul] at c
      refine (c.mono (hd_nonneg α) e1).congr fun w _ => ?_
      rw [t Y, t Y']
      ring
    · have jU : IsJet D U := by
        have := hj.dilate (r := r⁻¹) back
        exact this
      obtain ⟨c1, f', c2, c3⟩ := b2 jU (r * v₀)
      have mem (s : ℝ) (hs : s ∈ {s | (v₀, s) ∈ E}) : r * s ∈ {s | (r * v₀, s) ∈ D} := (hE _).mp hs
      have dl' (x y : ℝ) : dist (r * x) (r * y) ≤ 1 * dist x y := by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      have g1 := (c1.dilate (E := {s | (v₀, s) ∈ E}) (φ := fun s => r * s) hα e0 zero_le_one mem dl' (le_max_left _ _))
      have g2 := (c3.dilate (E := {s | (v₀, s) ∈ E}) (φ := fun s => r * s) hα e0 zero_le_one mem dl' (le_max_left _ _))
      rw [one, one_mul] at g1 g2
      have w1 (s : ℝ) := t' Y (v₀, s)
      have w2 (s : ℝ) := t' Y' (v₀, s)
      have eq (s : ℝ) : R * r * conormal (entries (jetOf fun w => Y (r • w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y (r • w))) (v₀, s)) (fun m => u m (v₀, s)) -
          R * r * conormal (entries (jetOf fun w => Y' (r • w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y' (r • w))) (v₀, s)) (fun m => u m (v₀, s)) =
          r * (R * conormal (entries (jetOf Y) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y w)) (r * v₀, r * s)) (fun m => U m (r * v₀, r * s)) -
            R * conormal (entries (jetOf Y') (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y' w)) (r * v₀, r * s)) fun m => U m (r * v₀, r * s)) := by
        rw [w1, w2]
        change R * r * conormal (entries _ _ (r * v₀, r * s)) (fun m => U m (r * v₀, r * s)) - R * r * conormal (entries _ _ (r * v₀, r * s)) (fun m => U m (r * v₀, r * s)) = _
        ring
      refine ⟨⟨fun s hs => ?_, fun s hs s' hs' => ?_⟩, fun s => r * (r * f' (r * s)), fun s hs => ?_, ?_⟩
      · dsimp only
        rw [eq s, abs_mul, abs_of_pos hr]
        exact (mul_le_mul_of_nonneg_left (g1.bound s hs) hr.le).trans_eq e2
      · dsimp only
        rw [eq s, eq s', ← mul_sub, abs_mul, abs_of_pos hr]
        refine (mul_le_mul_of_nonneg_left (g1.incr s hs s' hs') hr.le).trans_eq ?_
        rw [← mul_assoc, e2]
      · exact ((hasDerivWithinAt_dilate (c2 _ (mem s hs)) mem).const_mul r).congr (fun s _ => eq s) (eq _)
      · have g3 := HB.mono (hd_nonneg α) g2 (B := r⁻¹ ^ 2 * (e * r⁻¹ ^ 2 * M)) (by
          refine le_of_eq_of_le (b := r⁻¹ * (e * r⁻¹ ^ 2 * M)) (by field_simp) ?_
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
        have k : r * r * (r⁻¹ ^ 2 * (e * r⁻¹ ^ 2 * M)) = e * r⁻¹ ^ 2 * M := by field_simp
        refine ⟨fun s hs => ?_, fun s hs s' hs' => ?_⟩
        · rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hr hr)]
          exact (mul_le_mul_of_nonneg_left (g3.bound s hs) (by positivity)).trans_eq k
        · rw [← mul_assoc, ← mul_assoc, ← mul_sub, abs_mul, abs_of_pos (mul_pos hr hr)]
          refine (mul_le_mul_of_nonneg_left (g3.incr s hs s' hs') (by positivity)).trans_eq ?_
          rw [← mul_assoc, k]


end Steklov.Realization.Analytic.Jets
